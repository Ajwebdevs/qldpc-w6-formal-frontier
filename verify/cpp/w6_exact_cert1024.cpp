#include "w6_bb_core1024.hpp"
#include <algorithm>
#include <cctype>
#include <chrono>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

inline constexpr std::string_view kW6ExactCert1024Description =
    "Standalone C++23 CLI exact sym=0 1024-bit CSS distance certifier with parallel root split and witness verification.";

static std::size_t find_key_value_pos(const std::string& s, std::string_view key, std::size_t start) {
  const std::string quoted = "\"" + std::string(key) + "\"";
  std::size_t pos = start;
  while ((pos = s.find(quoted, pos)) != std::string::npos) {
    pos += quoted.size();
    while (pos < s.size() && std::isspace(static_cast<unsigned char>(s[pos]))) ++pos;
    if (pos < s.size() && s[pos] == ':') return pos + 1;
  }
  return std::string::npos;
}

static int parse_int_at(const std::string& s, std::size_t pos) {
  if (pos == std::string::npos) return 0;
  while (pos < s.size() && std::isspace(static_cast<unsigned char>(s[pos]))) ++pos;
  int val = 0;
  while (pos < s.size() && std::isdigit(static_cast<unsigned char>(s[pos]))) { val = val * 10 + (s[pos] - '0'); ++pos; }
  return val;
}

static std::vector<int> parse_int_array(const std::string& s, std::size_t& pos) {
  std::vector<int> out;
  pos = s.find('[', pos);
  if (pos == std::string::npos) return out;
  ++pos;
  while (pos < s.size()) {
    while (pos < s.size() && (std::isspace(static_cast<unsigned char>(s[pos])) || s[pos] == ',')) ++pos;
    if (pos >= s.size() || s[pos] == ']') { if (pos < s.size()) ++pos; break; }
    int sign = 1, val = 0;
    if (s[pos] == '-') { sign = -1; ++pos; }
    while (pos < s.size() && std::isdigit(static_cast<unsigned char>(s[pos]))) { val = val * 10 + (s[pos] - '0'); ++pos; }
    out.push_back(sign * val);
  }
  return out;
}

static foundry::BitVec1024 support_to_bv1024(const std::vector<int>& cols, int n, bool& ok_range) {
  foundry::BitVec1024 v{};
  for (int c : cols) {
    if (c < 0 || c >= n || c >= 1024) { ok_range = false; continue; }
    v.toggle_bit(c);
  }
  return v;
}

static std::vector<foundry::BitVec1024> parse_matrix_rows1024(const std::string& s, std::size_t pos, int n, bool& ok_range) {
  std::vector<foundry::BitVec1024> rows;
  if (pos == std::string::npos) { ok_range = false; return rows; }
  pos = s.find('[', pos);
  if (pos == std::string::npos) { ok_range = false; return rows; }
  ++pos;
  while (pos < s.size()) {
    while (pos < s.size() && (std::isspace(static_cast<unsigned char>(s[pos])) || s[pos] == ',')) ++pos;
    if (pos >= s.size() || s[pos] == ']') break;
    rows.push_back(support_to_bv1024(parse_int_array(s, pos), n, ok_range));
  }
  return rows;
}

static bool parse_optional_witness1024(const std::string& s, std::size_t side_pos, int n,
                                       foundry::BitVec1024& out, bool& range_ok) {
  range_ok = true;
  if (side_pos == std::string::npos) return false;
  std::size_t wpos = find_key_value_pos(s, "witness", side_pos);
  if (wpos == std::string::npos) return false;
  const auto cols = parse_int_array(s, wpos);
  if (cols.empty()) return false;
  out = support_to_bv1024(cols, n, range_ok);
  if (out.popcount() != static_cast<int>(cols.size())) range_ok = false;
  return true;
}

static int count_four_cycles1024(const std::vector<foundry::BitVec1024>& rows) {
  int total = 0;
  for (std::size_t i = 0; i < rows.size(); ++i)
    for (std::size_t j = i + 1; j < rows.size(); ++j) {
      const int ov = rows[i].overlap_count(rows[j]);
      if (ov >= 2) total += (ov * (ov - 1)) / 2;
    }
  return total;
}

static bool verify_logical_witness1024(const foundry::BitVec1024& w, int expected_w,
                                       const std::vector<foundry::BitVec1024>& opp_checks,
                                       const foundry::Gf2Rref1024& same_rref,
                                       const qldpc_w6::CircuitSolver1024& solver) {
  if (w.is_zero() || w.popcount() != expected_w) return false;
  for (const auto& row : opp_checks) if (w.dot_parity(row)) return false;
  if (foundry::is_in_rowspace1024(w, same_rref)) return false;
  return solver.is_nontrivial(w);
}

static void print_witness1024(const char* tag, const foundry::BitVec1024& v, int n) {
  std::cout << tag << "=[";
  bool first = true;
  for (int i = 0; i < n; ++i)
    if (v.test_bit(i)) { if (!first) std::cout << ','; std::cout << i; first = false; }
  std::cout << ']';
}

int main(int argc, char** argv) {
  std::string json_path;
  int target_d_override = 0, threads = 12;
  std::uint64_t max_nodes = 20000000000ULL;
  double max_sec = 600.0;
  for (int i = 1; i < argc; ++i) {
    const std::string_view arg(argv[i]);
    if (arg == "--json" && i + 1 < argc) json_path = argv[++i];
    else if (arg == "--target-d" && i + 1 < argc) target_d_override = std::stoi(argv[++i]);
    else if (arg == "--max-nodes" && i + 1 < argc) max_nodes = std::stoull(argv[++i]);
    else if (arg == "--max-sec" && i + 1 < argc) max_sec = std::stod(argv[++i]);
    else if (arg == "--threads" && i + 1 < argc) threads = std::clamp(std::stoi(argv[++i]), 1, 14);
    else if (arg == "--no-sym") continue;
  }
  if (json_path.empty()) { std::cerr << "Usage: w6_exact_cert1024 --no-sym --json <path>\n"; return 2; }
  std::ifstream ifs(json_path);
  if (!ifs) { std::cerr << "Failed to open: " << json_path << '\n'; return 2; }
  std::ostringstream oss;
  oss << ifs.rdbuf();
  const std::string text = oss.str();

  const int n = parse_int_at(text, find_key_value_pos(text, "n", 0));
  const int claimed_k = parse_int_at(text, find_key_value_pos(text, "k", 0));
  if (n <= 0 || n > 1024) { std::cerr << "Unsupported n=" << n << " (max 1024)\n"; return 2; }
  const std::size_t checks_pos = find_key_value_pos(text, "checks", 0);
  bool hx_range = true, hz_range = true;
  const auto hx = parse_matrix_rows1024(text, checks_pos != std::string::npos ? find_key_value_pos(text, "X", checks_pos) : find_key_value_pos(text, "hx_sparse", 0), n, hx_range);
  const auto hz = parse_matrix_rows1024(text, checks_pos != std::string::npos ? find_key_value_pos(text, "Z", checks_pos) : find_key_value_pos(text, "hz_sparse", 0), n, hz_range);
  if (!hx_range || !hz_range) { std::cerr << "Invalid or out-of-range check index in: " << json_path << '\n'; return 1; }
  const std::size_t dist_pos = find_key_value_pos(text, "distance", checks_pos == std::string::npos ? 0 : checks_pos);
  const int claimed_d = parse_int_at(text, find_key_value_pos(text, "d", dist_pos));
  const std::size_t dx_pos = find_key_value_pos(text, "X", dist_pos), dz_pos = find_key_value_pos(text, "Z", dist_pos);
  const int claimed_dx = parse_int_at(text, find_key_value_pos(text, "value", dx_pos)), claimed_dz = parse_int_at(text, find_key_value_pos(text, "value", dz_pos));
  const int target_dx = (target_d_override > 0) ? target_d_override : (claimed_dx > 0 ? claimed_dx : claimed_d);
  const int target_dz = (target_d_override > 0) ? target_d_override : (claimed_dz > 0 ? claimed_dz : claimed_d);
  foundry::BitVec1024 json_wx{}, json_wz{};
  bool wx_range = true, wz_range = true;
  const bool has_jwx = parse_optional_witness1024(text, dx_pos, n, json_wx, wx_range);
  const bool has_jwz = parse_optional_witness1024(text, dz_pos, n, json_wz, wz_range);
  const auto rref_x = foundry::compute_gf2_rref1024(hx, n), rref_z = foundry::compute_gf2_rref1024(hz, n);
  const int k = n - rref_x.rank - rref_z.rank;
  const bool ortho = foundry::are_matrices_orthogonal1024(hx, hz);
  int w_max = 0;
  for (const auto& r : hx) w_max = std::max(w_max, r.popcount());
  for (const auto& r : hz) w_max = std::max(w_max, r.popcount());

  const auto t0 = std::chrono::steady_clock::now();
  const auto solver_x = qldpc_w6::CircuitSolver1024::build(n, hz, hx);
  const auto solver_z = qldpc_w6::CircuitSolver1024::build(n, hx, hz);
  const auto res_x = qldpc_w6::certify_exact_side_distance1024(solver_x, target_dx, max_nodes, max_sec, threads);
  const auto res_z = qldpc_w6::certify_exact_side_distance1024(solver_z, target_dz, max_nodes, max_sec, threads);
  const double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

  const foundry::BitVec1024 wx = !res_x.witness.is_zero() ? res_x.witness : json_wx;
  const foundry::BitVec1024 wz = !res_z.witness.is_zero() ? res_z.witness : json_wz;
  const bool jwx_ok = !has_jwx || (wx_range && verify_logical_witness1024(json_wx, claimed_dx > 0 ? claimed_dx : target_dx, hz, rref_x, solver_x));
  const bool jwz_ok = !has_jwz || (wz_range && verify_logical_witness1024(json_wz, claimed_dz > 0 ? claimed_dz : target_dz, hx, rref_z, solver_z));
  const bool wx_ok = jwx_ok && verify_logical_witness1024(wx, res_x.exact_d, hz, rref_x, solver_x);
  const bool wz_ok = jwz_ok && verify_logical_witness1024(wz, res_z.exact_d, hx, rref_z, solver_z);

  std::cout << "file=" << std::filesystem::path(json_path).filename().string()
            << " n=" << n << " k=" << k
            << " opp_x_k=" << solver_x.opp_logicals.size() << " opp_z_k=" << solver_z.opp_logicals.size()
            << " w_max=" << w_max << " fc_x=" << count_four_cycles1024(hx) << " fc_z=" << count_four_cycles1024(hz)
            << " ortho=" << (ortho ? 1 : 0) << " sym=0 exact_x=" << (res_x.proven_exact ? 1 : 0)
            << " exact_z=" << (res_z.proven_exact ? 1 : 0) << " d_x=" << res_x.exact_d << " d_z=" << res_z.exact_d
            << " lb_x=" << res_x.proven_lb << " lb_z=" << res_z.proven_lb
            << " nodes_x=" << res_x.nodes_visited << " nodes_z=" << res_z.nodes_visited
            << " wx_ok=" << (wx_ok ? 1 : 0) << " wz_ok=" << (wz_ok ? 1 : 0)
            << " sec=" << std::fixed << std::setprecision(3) << sec << ' ';
  print_witness1024("wx", wx, n); std::cout << ' '; print_witness1024("wz", wz, n); std::cout << '\n';

  const bool d_match = (target_dx > 0 ? res_x.exact_d == target_dx : res_x.exact_d > 0) &&
                       (target_dz > 0 ? res_z.exact_d == target_dz : res_z.exact_d > 0) &&
                       (target_d_override > 0 || claimed_d <= 0 || std::min(res_x.exact_d, res_z.exact_d) == claimed_d);
  const bool ok = ortho && (k == claimed_k) &&
                  (static_cast<int>(solver_x.opp_logicals.size()) == k) &&
                  (static_cast<int>(solver_z.opp_logicals.size()) == k) &&
                  res_x.proven_exact && res_z.proven_exact && d_match && wx_ok && wz_ok;
  return ok ? 0 : 1;
}
