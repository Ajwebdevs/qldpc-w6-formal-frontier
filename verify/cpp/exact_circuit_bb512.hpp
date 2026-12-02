#pragma once

#include "bitvec512.hpp"
#include "thread_pool.hpp"
#include "isd_distance512.hpp"
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <mutex>
#include <string_view>
#include <vector>

namespace qldpc_w6 {

inline constexpr std::string_view kExactCircuitBb512Description =
    "512-bit sym=0 exact connected-circuit branch-and-bound CSS distance certifier with MRV branching, set-cover pruning, and node/time caps.";

struct ExactDistanceResult512 {
  int exact_d = 999, proven_lb = 1;
  bool proven_exact = false, hit_cap = false;
  foundry::BitVec512 witness{};
  std::uint64_t nodes_visited = 0ULL;
};

struct CircuitSolver512 {
  int n = 0, m = 0, max_col_deg = 0;
  std::vector<std::vector<int>> check_cols, col_checks;
  std::vector<foundry::BitVec512> opp_logicals;

  static CircuitSolver512 build(int n_qubits, const std::vector<foundry::BitVec512>& check_rows,
                                const std::vector<foundry::BitVec512>& stab_rows) {
    CircuitSolver512 s{};
    s.n = n_qubits;
    s.m = static_cast<int>(check_rows.size());
    s.check_cols.resize(static_cast<std::size_t>(s.m));
    s.col_checks.resize(static_cast<std::size_t>(s.n));
    for (int r = 0; r < s.m; ++r) {
      foundry::BitVec512 rem = check_rows[static_cast<std::size_t>(r)];
      while (!rem.is_zero()) {
        const int c = rem.ctz();
        rem.clear_bit(c);
        if (c < s.n) { s.check_cols[static_cast<std::size_t>(r)].push_back(c); s.col_checks[static_cast<std::size_t>(c)].push_back(r); }
      }
    }
    for (int c = 0; c < s.n; ++c)
      s.max_col_deg = std::max(s.max_col_deg, static_cast<int>(s.col_checks[static_cast<std::size_t>(c)].size()));
    s.opp_logicals = extract_logical_basis512(n_qubits, check_rows, stab_rows);
    return s;
  }

  [[nodiscard]] bool is_nontrivial(const foundry::BitVec512& v) const noexcept {
    for (const auto& opp : opp_logicals) if (v.dot_parity(opp)) return true;
    return false;
  }
};

struct SearchFrame512 {
  const CircuitSolver512* solver = nullptr;
  foundry::BitVec512 current{};
  foundry::BitVec512 unsat{};
  std::vector<std::uint8_t> banned;
  std::vector<int> free_cnt;
  std::vector<int> unsat_list;
  int unsat_count = 0, limit_w = 0;
  bool found = false, aborted = false;
  foundry::BitVec512 found_witness{};
  std::uint64_t nodes = 0ULL, max_nodes = 0ULL;
  std::atomic<std::uint64_t>* global_nodes = nullptr;
  std::atomic<bool>* global_stop = nullptr;
  std::chrono::steady_clock::time_point deadline{};

  void set_banned(int q, bool add_ban) {
    const int delta = add_ban ? -1 : 1;
    banned[static_cast<std::size_t>(q)] = add_ban ? 1 : 0;
    for (int chk : solver->col_checks[static_cast<std::size_t>(q)])
      free_cnt[static_cast<std::size_t>(chk)] += delta;
  }

  void toggle_qubit(int q) {
    current.toggle_bit(q);
    for (int chk : solver->col_checks[static_cast<std::size_t>(q)]) {
      const bool was = unsat.test_bit(chk);
      unsat.toggle_bit(chk);
      unsat_count += was ? -1 : 1;
    }
  }

  [[nodiscard]] int lower_bound_and_mrv(int& best_chk) {
    best_chk = -1;
    int best_free = 1000000;
    unsat_list.clear();
    foundry::BitVec512 rem_u = unsat;
    while (!rem_u.is_zero()) {
      const int r = rem_u.ctz();
      rem_u.clear_bit(r);
      const int fc = free_cnt[static_cast<std::size_t>(r)];
      if (fc == 0) return 1000000;
      if (fc < best_free) { best_free = fc; best_chk = r; }
      unsat_list.push_back(r);
    }
    int packed = 0;
    foundry::BitVec512 used{};
    for (int r : unsat_list) {
      bool disjoint = true;
      for (int q : solver->check_cols[static_cast<std::size_t>(r)])
        if (!banned[static_cast<std::size_t>(q)] && used.test_bit(q)) { disjoint = false; break; }
      if (disjoint) {
        ++packed;
        for (int q : solver->check_cols[static_cast<std::size_t>(r)])
          if (!banned[static_cast<std::size_t>(q)]) used.set_bit(q);
      }
    }
    const int deg_lb = (unsat_count + solver->max_col_deg - 1) / std::max(1, solver->max_col_deg);
    return std::max(packed, deg_lb);
  }

  void dfs(int cur_w) {
    ++nodes;
    if ((nodes & 4095ULL) == 0ULL) {
      if (global_stop->load(std::memory_order_relaxed)) { aborted = true; return; }
      if (global_nodes->fetch_add(4096ULL, std::memory_order_relaxed) >= max_nodes ||
          std::chrono::steady_clock::now() >= deadline) {
        aborted = true; global_stop->store(true, std::memory_order_relaxed); return;
      }
    }
    if (found || aborted) return;
    if (unsat_count == 0) {
      if (cur_w > 0 && solver->is_nontrivial(current)) { found = true; found_witness = current; }
      return;
    }
    const int rem = limit_w - cur_w;
    if (rem <= 0 || unsat_count > rem * solver->max_col_deg) return;
    int best_chk = -1;
    if (lower_bound_and_mrv(best_chk) > rem || best_chk < 0) return;
    if (solver->check_cols[static_cast<std::size_t>(best_chk)].size() > 32) {
      aborted = true; global_stop->store(true, std::memory_order_relaxed); return;
    }
    int choices[32], n_choices = 0;
    for (int q : solver->check_cols[static_cast<std::size_t>(best_chk)])
      if (!banned[static_cast<std::size_t>(q)]) choices[n_choices++] = q;
    int banned_here = 0;
    for (int i = 0; i < n_choices; ++i) {
      set_banned(choices[i], true); ++banned_here; toggle_qubit(choices[i]);
      dfs(cur_w + 1);
      toggle_qubit(choices[i]);
      if (found || aborted) break;
    }
    for (int i = banned_here - 1; i >= 0; --i) set_banned(choices[i], false);
  }
};

inline ExactDistanceResult512 certify_exact_side_distance512(
    const CircuitSolver512& solver, int target_d, std::uint64_t max_nodes, double max_seconds, int workers = 8) {
  if (solver.n <= 0 || solver.n > 512 || solver.m <= 0 || solver.m > 512 ||
      solver.opp_logicals.empty() || target_d <= 0 || target_d > solver.n ||
      std::any_of(solver.check_cols.begin(), solver.check_cols.end(), [](const auto& r) { return r.size() > 32; }))
    return ExactDistanceResult512{0, 0, false, false, foundry::BitVec512{}, 0ULL};
  const int n_workers = std::clamp(workers, 1, 8);
  const auto deadline = std::chrono::steady_clock::now() +
      std::chrono::duration_cast<std::chrono::steady_clock::duration>(std::chrono::duration<double>(max_seconds));
  std::atomic<bool> found_lighter{false}, cap_stop{false};
  std::atomic<std::uint64_t> total_nodes{0ULL}, live_nodes{0ULL};
  std::mutex res_mtx;
  ExactDistanceResult512 res{target_d, 1, true, false, foundry::BitVec512{}, 0ULL};
  for (int w = 1; w < target_d; ++w) {
    foundry::parallel_for_chunks(static_cast<std::uint64_t>(solver.n), 1ULL, n_workers,
        [&](int, std::uint64_t begin, std::uint64_t end) {
          for (std::uint64_t idx = begin; idx < end; ++idx) {
            if (found_lighter.load(std::memory_order_relaxed) || cap_stop.load(std::memory_order_relaxed)) return;
            const int root_q = static_cast<int>(idx);
            SearchFrame512 frame{};
            frame.solver = &solver; frame.banned.assign(static_cast<std::size_t>(solver.n), 0);
            frame.free_cnt.resize(static_cast<std::size_t>(solver.m));
            for (int r = 0; r < solver.m; ++r)
              frame.free_cnt[static_cast<std::size_t>(r)] = static_cast<int>(solver.check_cols[static_cast<std::size_t>(r)].size());
            frame.max_nodes = max_nodes; frame.global_nodes = &live_nodes;
            frame.global_stop = &cap_stop; frame.deadline = deadline;
            for (int q = 0; q <= root_q; ++q) frame.set_banned(q, true);
            frame.toggle_qubit(root_q); frame.limit_w = w; frame.dfs(1);
            total_nodes.fetch_add(frame.nodes, std::memory_order_relaxed);
            if (frame.found) {
              bool expected = false;
              if (found_lighter.compare_exchange_strong(expected, true)) {
                std::lock_guard<std::mutex> lock(res_mtx);
                res.exact_d = w; res.proven_lb = w; res.proven_exact = true; res.witness = frame.found_witness;
              }
            }
          }
        });
    if (found_lighter.load()) break;
    if (cap_stop.load()) { res.proven_exact = false; res.hit_cap = true; break; }
    res.proven_lb = w + 1;
  }
  res.nodes_visited = total_nodes.load();
  return res;
}

}
