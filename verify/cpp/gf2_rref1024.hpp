#pragma once

#include "bitvec1024.hpp"
#include <algorithm>
#include <string_view>
#include <vector>

namespace foundry {

inline constexpr std::string_view kGf2Rref1024Description =
    "ARM64 NEON-accelerated GF(2) RREF, fast rank, kernel basis, rowspace membership, and orthogonality on BitVec1024 up to n=1024.";

struct Gf2Rref1024 {
  std::vector<BitVec1024> reduced_rows;
  std::vector<int> pivot_cols;
  int rank = 0;
};

inline int compute_gf2_rank_fast1024(std::vector<BitVec1024> rows, int num_cols) {
  if (num_cols <= 0) return 0;
  const int limit_cols = std::min(num_cols, 1024);
  const int row_count = static_cast<int>(rows.size());
  int pivot_row = 0;
  for (int col = 0; col < limit_cols && pivot_row < row_count; ++col) {
    int found = -1;
    for (int r = pivot_row; r < row_count; ++r) {
      if (rows[static_cast<std::size_t>(r)].test_bit(col)) {
        found = r;
        break;
      }
    }
    if (found < 0) continue;
    if (found != pivot_row) {
      std::swap(rows[static_cast<std::size_t>(pivot_row)],
                rows[static_cast<std::size_t>(found)]);
    }
    const BitVec1024& pivot = rows[static_cast<std::size_t>(pivot_row)];
    for (int r = pivot_row + 1; r < row_count; ++r) {
      if (rows[static_cast<std::size_t>(r)].test_bit(col)) {
        rows[static_cast<std::size_t>(r)].xor_in_place(pivot);
      }
    }
    ++pivot_row;
  }
  return pivot_row;
}

inline Gf2Rref1024 compute_gf2_rref1024(std::vector<BitVec1024> rows, int num_cols) {
  if (num_cols <= 0) return Gf2Rref1024{{}, {}, 0};
  const int limit_cols = std::min(num_cols, 1024);
  const int row_count = static_cast<int>(rows.size());
  std::vector<int> pivots;
  pivots.reserve(static_cast<std::size_t>(std::min(row_count, limit_cols)));
  int pivot_row = 0;
  for (int col = 0; col < limit_cols && pivot_row < row_count; ++col) {
    int found = -1;
    for (int r = pivot_row; r < row_count; ++r) {
      if (rows[static_cast<std::size_t>(r)].test_bit(col)) {
        found = r;
        break;
      }
    }
    if (found < 0) continue;
    if (found != pivot_row) {
      std::swap(rows[static_cast<std::size_t>(pivot_row)],
                rows[static_cast<std::size_t>(found)]);
    }
    const BitVec1024 pivot = rows[static_cast<std::size_t>(pivot_row)];
    for (int r = 0; r < row_count; ++r) {
      if (r != pivot_row && rows[static_cast<std::size_t>(r)].test_bit(col)) {
        rows[static_cast<std::size_t>(r)].xor_in_place(pivot);
      }
    }
    pivots.push_back(col);
    ++pivot_row;
  }
  rows.resize(static_cast<std::size_t>(pivot_row));
  return Gf2Rref1024{std::move(rows), std::move(pivots), pivot_row};
}

inline std::vector<BitVec1024> compute_gf2_kernel_basis1024(
    const std::vector<BitVec1024>& rows, int num_cols) {
  if (num_cols <= 0) return {};
  const int limit_cols = std::min(num_cols, 1024);
  const Gf2Rref1024 rref = compute_gf2_rref1024(rows, limit_cols);
  std::vector<bool> is_pivot(static_cast<std::size_t>(limit_cols), false);
  for (int p : rref.pivot_cols) is_pivot[static_cast<std::size_t>(p)] = true;
  std::vector<BitVec1024> basis;
  basis.reserve(static_cast<std::size_t>(limit_cols - rref.rank));
  for (int free_col = 0; free_col < limit_cols; ++free_col) {
    if (is_pivot[static_cast<std::size_t>(free_col)]) continue;
    BitVec1024 vec{};
    vec.set_bit(free_col);
    for (int i = 0; i < rref.rank; ++i) {
      if (rref.reduced_rows[static_cast<std::size_t>(i)].test_bit(free_col)) {
        vec.set_bit(rref.pivot_cols[static_cast<std::size_t>(i)]);
      }
    }
    basis.push_back(vec);
  }
  return basis;
}

inline bool is_in_rowspace1024(BitVec1024 vec, const Gf2Rref1024& rref) {
  for (int i = 0; i < rref.rank; ++i) {
    if (vec.test_bit(rref.pivot_cols[static_cast<std::size_t>(i)])) {
      vec.xor_in_place(rref.reduced_rows[static_cast<std::size_t>(i)]);
    }
  }
  return vec.is_zero();
}

inline bool are_matrices_orthogonal1024(const std::vector<BitVec1024>& rows_a,
                                        const std::vector<BitVec1024>& rows_b) {
  for (const auto& a : rows_a) {
    for (const auto& b : rows_b) {
      if (a.dot_parity(b)) return false;
    }
  }
  return true;
}

}
