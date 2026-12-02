#pragma once

#include "bitvec512.hpp"
#include "gf2_rref512.hpp"
#include "thread_pool.hpp"
#include <algorithm>
#include <cstdint>
#include <mutex>
#include <numeric>
#include <random>
#include <string_view>
#include <vector>

namespace qldpc_w6 {

inline constexpr std::string_view kIsdDistance512Description =
    "512-bit ARM64 NEON CSS logical-basis extraction and parallel Randomized Information-Set (RIS) distance upper-bound screener.";

struct CssCode512 {
  int n = 0;
  std::vector<foundry::BitVec512> hx;
  std::vector<foundry::BitVec512> hz;
};

struct DistanceEstimate512 {
  int best_weight = 999;
  foundry::BitVec512 witness{};
};

inline std::vector<foundry::BitVec512> extract_logical_basis512(
    int n,
    const std::vector<foundry::BitVec512>& stabilizer_rows,
    const std::vector<foundry::BitVec512>& commuting_rows) {
  auto combined = foundry::compute_gf2_rref512(stabilizer_rows, n);
  const auto kernel = foundry::compute_gf2_kernel_basis512(commuting_rows, n);
  std::vector<foundry::BitVec512> logicals;
  for (const auto& candidate : kernel) {
    foundry::BitVec512 reduced = candidate;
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
    combined.reduced_rows.push_back(reduced);
    combined.pivot_cols.push_back(lead_col);
    ++combined.rank;
  }
  return logicals;
}

inline DistanceEstimate512 run_ris_distance_side512(
    int n,
    const std::vector<foundry::BitVec512>& stab_rows,
    const std::vector<foundry::BitVec512>& logicals,
    int trials,
    int early_stop_below,
    std::uint64_t seed) {
  DistanceEstimate512 est{};
  if (logicals.empty() || trials <= 0) return est;
  std::mt19937_64 rng(seed);
  std::vector<int> perm(static_cast<std::size_t>(n));
  std::iota(perm.begin(), perm.end(), 0);
  const auto stab_rref = foundry::compute_gf2_rref512(stab_rows, n).reduced_rows;
  const int s_count = static_cast<int>(stab_rref.size());
  const int l_count = static_cast<int>(logicals.size());
  std::vector<foundry::BitVec512> stab_work(static_cast<std::size_t>(s_count));
  std::vector<foundry::BitVec512> log_work(static_cast<std::size_t>(l_count));
  std::vector<int> free_cols;
  free_cols.reserve(static_cast<std::size_t>(n));

  for (int t = 0; t < trials; ++t) {
    std::shuffle(perm.begin(), perm.end(), rng);
    stab_work = stab_rref;
    log_work = logicals;
    free_cols.clear();
    int piv_row = 0;
    for (int idx = 0; idx < n; ++idx) {
      const int col = perm[static_cast<std::size_t>(idx)];
      int found = -1;
      for (int r = piv_row; r < s_count; ++r) {
        if (stab_work[static_cast<std::size_t>(r)].test_bit(col)) { found = r; break; }
      }
      if (found < 0) { free_cols.push_back(col); continue; }
      if (found != piv_row)
        std::swap(stab_work[static_cast<std::size_t>(piv_row)], stab_work[static_cast<std::size_t>(found)]);
      const foundry::BitVec512& pvec = stab_work[static_cast<std::size_t>(piv_row)];
      for (int r = piv_row + 1; r < s_count; ++r)
        if (stab_work[static_cast<std::size_t>(r)].test_bit(col))
          stab_work[static_cast<std::size_t>(r)].xor_in_place(pvec);
      for (int r = 0; r < l_count; ++r)
        if (log_work[static_cast<std::size_t>(r)].test_bit(col))
          log_work[static_cast<std::size_t>(r)].xor_in_place(pvec);
      ++piv_row;
    }
    int lpiv = 0;
    for (int col : free_cols) {
      if (lpiv >= l_count) break;
      int found = -1;
      for (int r = lpiv; r < l_count; ++r) {
        if (log_work[static_cast<std::size_t>(r)].test_bit(col)) { found = r; break; }
      }
      if (found < 0) continue;
      if (found != lpiv)
        std::swap(log_work[static_cast<std::size_t>(lpiv)], log_work[static_cast<std::size_t>(found)]);
      const foundry::BitVec512 pvec = log_work[static_cast<std::size_t>(lpiv)];
      for (int r = 0; r < l_count; ++r)
        if (r != lpiv && log_work[static_cast<std::size_t>(r)].test_bit(col))
          log_work[static_cast<std::size_t>(r)].xor_in_place(pvec);
      ++lpiv;
    }
    for (int i = 0; i < l_count; ++i) {
      const int w = log_work[static_cast<std::size_t>(i)].popcount();
      if (w > 0 && w < est.best_weight) {
        est.best_weight = w;
        est.witness = log_work[static_cast<std::size_t>(i)];
        if (est.best_weight < early_stop_below) return est;
      }
      for (int j = i + 1; j < l_count; ++j) {
        const foundry::BitVec512 pair =
            log_work[static_cast<std::size_t>(i)].bit_xor(log_work[static_cast<std::size_t>(j)]);
        const int pw = pair.popcount();
        if (pw > 0 && pw < est.best_weight) {
          est.best_weight = pw;
          est.witness = pair;
          if (est.best_weight < early_stop_below) return est;
        }
      }
    }
  }
  return est;
}

inline DistanceEstimate512 run_ris_distance_side512_parallel(
    int n,
    const std::vector<foundry::BitVec512>& stab_rows,
    const std::vector<foundry::BitVec512>& logicals,
    int total_trials,
    std::uint64_t seed,
    int max_workers = 6) {
  DistanceEstimate512 best{};
  const int workers = std::clamp(max_workers, 1, 8);
  if (total_trials <= 128 || workers == 1)
    return run_ris_distance_side512(n, stab_rows, logicals, total_trials, 1, seed);
  const std::uint64_t chunk = std::max<std::uint64_t>(
      64ULL, static_cast<std::uint64_t>(total_trials) / static_cast<std::uint64_t>(workers * 2));
  std::mutex mtx;
  foundry::parallel_for_chunks(static_cast<std::uint64_t>(total_trials), chunk, workers,
      [&](int tid, std::uint64_t begin, std::uint64_t end) {
        const auto local = run_ris_distance_side512(
            n, stab_rows, logicals, static_cast<int>(end - begin), 1,
            seed ^ ((begin + 1ULL) * 0x9e3779b97f4a7c15ULL) ^ static_cast<std::uint64_t>(tid));
        std::lock_guard<std::mutex> lock(mtx);
        if (local.best_weight < best.best_weight) best = local;
      });
  return best;
}

}
