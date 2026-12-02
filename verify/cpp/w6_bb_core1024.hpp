#pragma once

#include "bitvec1024.hpp"
#include "gf2_rref1024.hpp"
#include "thread_pool.hpp"
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <mutex>
#include <string_view>
#include <vector>

namespace qldpc_w6 {

inline constexpr std::string_view kW6BbCore1024Description =
    "1024-bit sym=0 exact connected-circuit B&B CSS distance certifier with O(1) active-unsat tracking, rem=1 shortcut, and NEON packing.";

inline std::vector<foundry::BitVec1024> extract_logical_basis1024(
    int n, const std::vector<foundry::BitVec1024>& stabilizer_rows,
    const std::vector<foundry::BitVec1024>& commuting_rows) {
  auto combined = foundry::compute_gf2_rref1024(stabilizer_rows, n);
  const auto kernel = foundry::compute_gf2_kernel_basis1024(commuting_rows, n);
  std::vector<foundry::BitVec1024> logicals;
  for (const auto& candidate : kernel) {
    foundry::BitVec1024 reduced = candidate;
    for (int i = 0; i < combined.rank; ++i)
      if (reduced.test_bit(combined.pivot_cols[static_cast<std::size_t>(i)]))
        reduced.xor_in_place(combined.reduced_rows[static_cast<std::size_t>(i)]);
    if (reduced.is_zero()) continue;
    const int lead_col = reduced.ctz();
    if (lead_col >= n) continue;
    logicals.push_back(candidate);
    for (int i = 0; i < combined.rank; ++i)
      if (combined.reduced_rows[static_cast<std::size_t>(i)].test_bit(lead_col))
        combined.reduced_rows[static_cast<std::size_t>(i)].xor_in_place(reduced);
    combined.reduced_rows.push_back(reduced); combined.pivot_cols.push_back(lead_col); ++combined.rank;
  }
  return logicals;
}

struct ExactDistanceResult1024 {
  int exact_d = 999, proven_lb = 1;
  bool proven_exact = false, hit_cap = false;
  foundry::BitVec1024 witness{};
  std::uint64_t nodes_visited = 0ULL;
};

struct CircuitSolver1024 {
  int n = 0, m = 0, max_col_deg = 0;
  std::vector<std::vector<int>> check_cols, col_checks;
  std::vector<foundry::BitVec1024> check_masks, opp_logicals;

  static CircuitSolver1024 build(int n_qubits, const std::vector<foundry::BitVec1024>& check_rows,
                                 const std::vector<foundry::BitVec1024>& stab_rows) {
    CircuitSolver1024 s{};
    s.n = n_qubits; s.m = static_cast<int>(check_rows.size());
    s.check_cols.resize(static_cast<std::size_t>(s.m));
    s.col_checks.resize(static_cast<std::size_t>(s.n));
    s.check_masks = check_rows;
    for (int r = 0; r < s.m; ++r) {
      foundry::BitVec1024 rem = check_rows[static_cast<std::size_t>(r)];
      while (!rem.is_zero()) {
        const int c = rem.ctz(); rem.clear_bit(c);
        if (c < s.n) { s.check_cols[static_cast<std::size_t>(r)].push_back(c); s.col_checks[static_cast<std::size_t>(c)].push_back(r); }
      }
    }
    for (int c = 0; c < s.n; ++c)
      s.max_col_deg = std::max(s.max_col_deg, static_cast<int>(s.col_checks[static_cast<std::size_t>(c)].size()));
    s.opp_logicals = extract_logical_basis1024(n_qubits, check_rows, stab_rows);
    return s;
  }

  [[nodiscard]] bool is_nontrivial(const foundry::BitVec1024& v) const noexcept {
    for (const auto& opp : opp_logicals) if (v.dot_parity(opp)) return true;
    return false;
  }
};

struct SearchFrame1024 {
  const CircuitSolver1024* solver = nullptr;
  foundry::BitVec1024 current{}, unbanned{}, found_witness{};
  std::array<std::uint8_t, 1024> banned{};
  std::array<int, 1024> free_cnt{}, unsat_pos{}, unsat_list{};
  int unsat_count = 0, limit_w = 0, found_w = 999;
  bool aborted = false;
  std::uint64_t nodes = 0ULL, max_nodes = 0ULL;
  std::atomic<std::uint64_t>* global_nodes = nullptr;
  std::atomic<bool>* global_stop = nullptr;
  std::atomic<int>* global_limit = nullptr;
  std::chrono::steady_clock::time_point deadline{};

  void set_banned(int q, bool add_ban) {
    const int delta = add_ban ? -1 : 1;
    banned[static_cast<std::size_t>(q)] = add_ban ? 1 : 0;
    if (add_ban) unbanned.clear_bit(q); else unbanned.set_bit(q);
    for (int chk : solver->col_checks[static_cast<std::size_t>(q)]) free_cnt[static_cast<std::size_t>(chk)] += delta;
  }

  void toggle_qubit(int q) {
    current.toggle_bit(q);
    for (int chk : solver->col_checks[static_cast<std::size_t>(q)]) {
      int& pos = unsat_pos[static_cast<std::size_t>(chk)];
      if (pos >= 0) { const int last = unsat_list[--unsat_count]; unsat_list[static_cast<std::size_t>(pos)] = last; unsat_pos[static_cast<std::size_t>(last)] = pos; pos = -1; }
      else { pos = unsat_count; unsat_list[static_cast<std::size_t>(unsat_count++)] = chk; }
    }
  }

  void record_hit(int w) {
    found_w = w; found_witness = current; limit_w = w - 1;
    int prev = global_limit->load(std::memory_order_relaxed);
    while (limit_w < prev && !global_limit->compare_exchange_weak(prev, limit_w, std::memory_order_relaxed)) {}
  }

  [[nodiscard]] int lower_bound_and_mrv(int rem, int& best_chk) {
    best_chk = -1; int best_free = 1000000;
    for (int i = 0; i < unsat_count; ++i) {
      const int r = unsat_list[static_cast<std::size_t>(i)], fc = free_cnt[static_cast<std::size_t>(r)];
      if (fc == 0) return 1000000;
      if (fc < best_free) { best_free = fc; best_chk = r; }
    }
    const int deg_lb = (unsat_count + solver->max_col_deg - 1) / std::max(1, solver->max_col_deg);
    if (deg_lb > rem || best_free == 1) return deg_lb;
    int packed = 0; foundry::BitVec1024 used{};
    for (int i = 0; i < unsat_count; ++i) {
      const auto fmask = solver->check_masks[static_cast<std::size_t>(unsat_list[static_cast<std::size_t>(i)])].bit_and(unbanned);
      if (fmask.bit_and(used).is_zero()) {
        if (++packed > rem) return packed;
        for (std::size_t w = 0; w < 16; ++w) used.words[w] |= fmask.words[w];
      }
    }
    return std::max(packed, deg_lb);
  }

  void dfs(int cur_w) {
    ++nodes;
    if ((nodes & 4095ULL) == 0ULL) {
      limit_w = global_limit->load(std::memory_order_relaxed);
      if (global_stop->load(std::memory_order_relaxed)) { aborted = true; return; }
      if (global_nodes->fetch_add(4096ULL, std::memory_order_relaxed) >= max_nodes || std::chrono::steady_clock::now() >= deadline) { aborted = true; global_stop->store(true, std::memory_order_relaxed); return; }
    }
    if (aborted) return;
    if (unsat_count == 0) { if (cur_w > 0 && cur_w <= limit_w && solver->is_nontrivial(current)) record_hit(cur_w); return; }
    const int rem = limit_w - cur_w;
    if (rem <= 0 || unsat_count > rem * solver->max_col_deg) return;
    int best_chk = -1;
    if (lower_bound_and_mrv(rem, best_chk) > rem || best_chk < 0) return;
    if (rem == 1) {
      for (int q : solver->check_cols[static_cast<std::size_t>(best_chk)]) {
        if (banned[static_cast<std::size_t>(q)] || static_cast<int>(solver->col_checks[static_cast<std::size_t>(q)].size()) != unsat_count) continue;
        bool ok = true;
        for (int c : solver->col_checks[static_cast<std::size_t>(q)]) if (unsat_pos[static_cast<std::size_t>(c)] < 0) { ok = false; break; }
        if (ok) { current.toggle_bit(q); if (solver->is_nontrivial(current)) record_hit(cur_w + 1); current.toggle_bit(q); }
      }
      return;
    }
    if (solver->check_cols[static_cast<std::size_t>(best_chk)].size() > 32) { aborted = true; return; }
    int choices[32], n_choices = 0, banned_here = 0;
    for (int q : solver->check_cols[static_cast<std::size_t>(best_chk)]) if (!banned[static_cast<std::size_t>(q)] && n_choices < 32) choices[n_choices++] = q;
    for (int i = 0; i < n_choices; ++i) {
      set_banned(choices[i], true); ++banned_here; toggle_qubit(choices[i]); dfs(cur_w + 1); toggle_qubit(choices[i]);
      if (aborted || cur_w + 1 > limit_w) break;
    }
    for (int i = banned_here - 1; i >= 0; --i) set_banned(choices[i], false);
  }
};

inline ExactDistanceResult1024 certify_exact_side_distance1024(
    const CircuitSolver1024& solver, int target_d, std::uint64_t max_nodes, double max_seconds, int workers = 12) {
  if (solver.n <= 0 || solver.n > 1024 || solver.m <= 0 || solver.m > 1024 || solver.opp_logicals.empty() || target_d <= 0 || target_d > solver.n)
    return ExactDistanceResult1024{0, 0, false, false, foundry::BitVec1024{}, 0ULL};
  for (int r = 0; r < solver.m; ++r) if (solver.check_cols[static_cast<std::size_t>(r)].size() > 32) return ExactDistanceResult1024{0, 0, false, false, foundry::BitVec1024{}, 0ULL};
  const int n_workers = std::clamp(workers, 1, 14);
  const auto deadline = std::chrono::steady_clock::now() + std::chrono::duration_cast<std::chrono::steady_clock::duration>(std::chrono::duration<double>(max_seconds));
  std::atomic<bool> cap_stop{false}; std::atomic<int> global_limit{target_d - 1}; std::atomic<std::uint64_t> total_nodes{0ULL}, live_nodes{0ULL};
  std::mutex res_mtx; ExactDistanceResult1024 res{target_d, target_d, true, false, foundry::BitVec1024{}, 0ULL};
  foundry::parallel_for_chunks(static_cast<std::uint64_t>(solver.n), 1ULL, n_workers, [&](int, std::uint64_t begin, std::uint64_t end) {
    for (std::uint64_t idx = begin; idx < end; ++idx) {
      if (cap_stop.load(std::memory_order_relaxed) || global_limit.load(std::memory_order_relaxed) < 1) return;
      const int root_q = static_cast<int>(idx);
      SearchFrame1024 frame{}; frame.solver = &solver; frame.unsat_pos.fill(-1);
      for (int q = 0; q < solver.n; ++q) frame.unbanned.set_bit(q);
      for (int r = 0; r < solver.m; ++r) frame.free_cnt[static_cast<std::size_t>(r)] = static_cast<int>(solver.check_cols[static_cast<std::size_t>(r)].size());
      frame.max_nodes = max_nodes; frame.global_nodes = &live_nodes; frame.global_stop = &cap_stop; frame.global_limit = &global_limit; frame.deadline = deadline;
      for (int q = 0; q <= root_q; ++q) frame.set_banned(q, true);
      frame.toggle_qubit(root_q); frame.limit_w = global_limit.load(std::memory_order_relaxed); frame.dfs(1);
      total_nodes.fetch_add(frame.nodes, std::memory_order_relaxed);
      if (frame.found_w < 999) {
        std::lock_guard<std::mutex> lock(res_mtx);
        if (frame.found_w < res.exact_d) { res.exact_d = frame.found_w; res.proven_lb = frame.found_w; res.witness = frame.found_witness; }
      }
    }
  });
  if (cap_stop.load()) { res.proven_exact = false; res.hit_cap = true; res.proven_lb = 1; }
  res.nodes_visited = total_nodes.load();
  return res;
}

}
