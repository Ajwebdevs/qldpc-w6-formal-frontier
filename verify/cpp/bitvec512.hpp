#pragma once

#include <array>
#include <bit>
#include <cstdint>
#include <string_view>

#if defined(__ARM_NEON)
#include <arm_neon.h>
#endif

namespace foundry {

inline constexpr std::string_view kBitVec512Description =
    "512-bit GF(2) bitvector using ARM64 NEON 128-bit SIMD intrinsics for XOR, AND, popcount, overlap, dot parity, and ctz.";

struct alignas(16) BitVec512 {
  std::array<std::uint64_t, 8> words{0, 0, 0, 0, 0, 0, 0, 0};

  constexpr void clear() noexcept { words = {0, 0, 0, 0, 0, 0, 0, 0}; }

  constexpr void set_bit(int index) noexcept {
    words[static_cast<std::size_t>(index >> 6)] |= (std::uint64_t{1} << (index & 63));
  }

  constexpr void clear_bit(int index) noexcept {
    words[static_cast<std::size_t>(index >> 6)] &= ~(std::uint64_t{1} << (index & 63));
  }

  constexpr void toggle_bit(int index) noexcept {
    words[static_cast<std::size_t>(index >> 6)] ^= (std::uint64_t{1} << (index & 63));
  }

  [[nodiscard]] constexpr bool test_bit(int index) const noexcept {
    return ((words[static_cast<std::size_t>(index >> 6)] >> (index & 63)) & 1ULL) != 0ULL;
  }

  [[nodiscard]] constexpr bool is_zero() const noexcept {
    return (words[0] | words[1] | words[2] | words[3] |
            words[4] | words[5] | words[6] | words[7]) == 0ULL;
  }

  [[nodiscard]] constexpr int ctz() const noexcept {
    for (int i = 0; i < 8; ++i) {
      const std::uint64_t w = words[static_cast<std::size_t>(i)];
      if (w != 0ULL) return (i << 6) + std::countr_zero(w);
    }
    return 512;
  }

  inline void xor_in_place(const BitVec512& rhs) noexcept {
#if defined(__ARM_NEON)
    vst1q_u64(&words[0], veorq_u64(vld1q_u64(&words[0]), vld1q_u64(&rhs.words[0])));
    vst1q_u64(&words[2], veorq_u64(vld1q_u64(&words[2]), vld1q_u64(&rhs.words[2])));
    vst1q_u64(&words[4], veorq_u64(vld1q_u64(&words[4]), vld1q_u64(&rhs.words[4])));
    vst1q_u64(&words[6], veorq_u64(vld1q_u64(&words[6]), vld1q_u64(&rhs.words[6])));
#else
    for (std::size_t i = 0; i < 8; ++i) words[i] ^= rhs.words[i];
#endif
  }

  [[nodiscard]] inline BitVec512 bit_and(const BitVec512& rhs) const noexcept {
    BitVec512 out{};
#if defined(__ARM_NEON)
    vst1q_u64(&out.words[0], vandq_u64(vld1q_u64(&words[0]), vld1q_u64(&rhs.words[0])));
    vst1q_u64(&out.words[2], vandq_u64(vld1q_u64(&words[2]), vld1q_u64(&rhs.words[2])));
    vst1q_u64(&out.words[4], vandq_u64(vld1q_u64(&words[4]), vld1q_u64(&rhs.words[4])));
    vst1q_u64(&out.words[6], vandq_u64(vld1q_u64(&words[6]), vld1q_u64(&rhs.words[6])));
#else
    for (std::size_t i = 0; i < 8; ++i) out.words[i] = words[i] & rhs.words[i];
#endif
    return out;
  }

  [[nodiscard]] inline BitVec512 bit_xor(const BitVec512& rhs) const noexcept {
    BitVec512 out = *this;
    out.xor_in_place(rhs);
    return out;
  }

  [[nodiscard]] inline int popcount() const noexcept {
#if defined(__ARM_NEON)
    uint8x16_t s0 = vaddq_u8(vcntq_u8(vreinterpretq_u8_u64(vld1q_u64(&words[0]))),
                             vcntq_u8(vreinterpretq_u8_u64(vld1q_u64(&words[2]))));
    uint8x16_t s1 = vaddq_u8(vcntq_u8(vreinterpretq_u8_u64(vld1q_u64(&words[4]))),
                             vcntq_u8(vreinterpretq_u8_u64(vld1q_u64(&words[6]))));
    return static_cast<int>(vaddlvq_u8(vaddq_u8(s0, s1)));
#else
    int total = 0;
    for (std::size_t i = 0; i < 8; ++i) total += std::popcount(words[i]);
    return total;
#endif
  }

  [[nodiscard]] inline int overlap_count(const BitVec512& rhs) const noexcept {
#if defined(__ARM_NEON)
    uint64x2_t c0 = vandq_u64(vld1q_u64(&words[0]), vld1q_u64(&rhs.words[0]));
    uint64x2_t c1 = vandq_u64(vld1q_u64(&words[2]), vld1q_u64(&rhs.words[2]));
    uint64x2_t c2 = vandq_u64(vld1q_u64(&words[4]), vld1q_u64(&rhs.words[4]));
    uint64x2_t c3 = vandq_u64(vld1q_u64(&words[6]), vld1q_u64(&rhs.words[6]));
    uint8x16_t s0 = vaddq_u8(vcntq_u8(vreinterpretq_u8_u64(c0)),
                             vcntq_u8(vreinterpretq_u8_u64(c1)));
    uint8x16_t s1 = vaddq_u8(vcntq_u8(vreinterpretq_u8_u64(c2)),
                             vcntq_u8(vreinterpretq_u8_u64(c3)));
    return static_cast<int>(vaddlvq_u8(vaddq_u8(s0, s1)));
#else
    int total = 0;
    for (std::size_t i = 0; i < 8; ++i) total += std::popcount(words[i] & rhs.words[i]);
    return total;
#endif
  }

  [[nodiscard]] inline bool dot_parity(const BitVec512& rhs) const noexcept {
#if defined(__ARM_NEON)
    uint64x2_t c0 = vandq_u64(vld1q_u64(&words[0]), vld1q_u64(&rhs.words[0]));
    uint64x2_t c1 = vandq_u64(vld1q_u64(&words[2]), vld1q_u64(&rhs.words[2]));
    uint64x2_t c2 = vandq_u64(vld1q_u64(&words[4]), vld1q_u64(&rhs.words[4]));
    uint64x2_t c3 = vandq_u64(vld1q_u64(&words[6]), vld1q_u64(&rhs.words[6]));
    uint64x2_t folded = veorq_u64(veorq_u64(c0, c1), veorq_u64(c2, c3));
    std::uint64_t fold = vgetq_lane_u64(folded, 0) ^ vgetq_lane_u64(folded, 1);
    return (std::popcount(fold) & 1) != 0;
#else
    std::uint64_t fold = (words[0] & rhs.words[0]) ^ (words[1] & rhs.words[1]) ^
                         (words[2] & rhs.words[2]) ^ (words[3] & rhs.words[3]) ^
                         (words[4] & rhs.words[4]) ^ (words[5] & rhs.words[5]) ^
                         (words[6] & rhs.words[6]) ^ (words[7] & rhs.words[7]);
    return (std::popcount(fold) & 1) != 0;
#endif
  }

  [[nodiscard]] inline bool operator==(const BitVec512& rhs) const noexcept {
    return words == rhs.words;
  }
};

}
