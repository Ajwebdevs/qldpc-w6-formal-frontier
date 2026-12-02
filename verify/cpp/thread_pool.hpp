#pragma once

#include <algorithm>
#include <atomic>
#include <cstdint>
#include <string_view>
#include <thread>
#include <vector>

namespace foundry {

inline constexpr std::string_view kThreadPoolDescription =
    "Multi-core atomic work-chunk parallel runner for C++23 exact distance verification.";

inline int default_worker_count() {
  const unsigned int hw = std::thread::hardware_concurrency();
  return hw == 0U ? 4 : static_cast<int>(hw);
}

template <typename Fn>
inline void parallel_for_chunks(std::uint64_t total_items,
                                std::uint64_t chunk_size,
                                int worker_count,
                                Fn&& fn) {
  if (total_items == 0ULL) return;
  const int threads = std::max(1, worker_count);
  const std::uint64_t step = std::max<std::uint64_t>(1ULL, chunk_size);
  std::atomic<std::uint64_t> cursor{0ULL};
  std::vector<std::thread> pool;
  pool.reserve(static_cast<std::size_t>(threads));
  for (int tid = 0; tid < threads; ++tid) {
    pool.emplace_back([&, tid]() {
      while (true) {
        const std::uint64_t begin = cursor.fetch_add(step, std::memory_order_relaxed);
        if (begin >= total_items) break;
        const std::uint64_t end = std::min(total_items, begin + step);
        fn(tid, begin, end);
      }
    });
  }
  for (auto& worker : pool) worker.join();
}

}
