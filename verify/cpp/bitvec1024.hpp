#pragma once

#include <array>
#include <bit>
#include <cstdint>
#include <string_view>

#if defined(__ARM_NEON)
#include <arm_neon.h>
#endif

namespace foundry {

inline constexpr std::string_view kBitVec1024Description =
    "1024-bit GF(2) bitvector using ARM64 NEON 128-bit SIMD intrinsics for XOR, AND, popcount, overlap, dot parity, and ctz.";

struct alignas(16) BitVec1024 {
  std::array<std::uint64_t, 16> words{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};

  constexpr void clear() noexcept {
    words = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
  }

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
    std::uint64_t acc = 0ULL;
    for (std::size_t i = 0; i < 16; ++i) acc |= words[i];
    return acc == 0ULL;
  }

  [[nodiscard]] constexpr int ctz() const noexcept {
    for (int i = 0; i < 16; ++i) {
      const std::uint64_t w = words[static_cast<std::size_t>(i)];
      if (w != 0ULL) return (i << 6) + std::countr_zero(w);
    }
    return 1024;
  }

  inline void xor_in_place(const BitVec1024& rhs) noexcept {
#if defined(__ARM_NEON)
    for (std::size_t i = 0; i < 16; i += 2) {
      vst1q_u64(&words[i], veorq_u64(vld1q_u64(&words[i]), vld1q_u64(&rhs.words[i])));
    }
#else
    for (std::size_t i = 0; i < 16; ++i) words[i] ^= rhs.words[i];
#endif
  }

  [[nodiscard]] inline BitVec1024 bit_and(const BitVec1024& rhs) const noexcept {
    BitVec1024 out{};
#if defined(__ARM_NEON)
    for (std::size_t i = 0; i < 16; i += 2) {
      vst1q_u64(&out.words[i], vandq_u64(vld1q_u64(&words[i]), vld1q_u64(&rhs.words[i])));
    }
#else
    for (std::size_t i = 0; i < 16; ++i) out.words[i] = words[i] & rhs.words[i];
#endif
    return out;
  }

  [[nodiscard]] inline BitVec1024 bit_xor(const BitVec1024& rhs) const noexcept {
    BitVec1024 out = *this;
    out.xor_in_place(rhs);
    return out;
  }

  [[nodiscard]] inline int popcount() const noexcept {
#if defined(__ARM_NEON)
    uint8x16_t s0 = vaddq_u8(vcntq_u8(vreinterpretq_u8_u64(vld1q_u64(&words[0]))),
                             vcntq_u8(vreinterpretq_u8_u64(vld1q_u64(&words[2]))));
    uint8x16_t s1 = vaddq_u8(vcntq_u8(vreinterpretq_u8_u64(vld1q_u64(&words[4]))),
                             vcntq_u8(vreinterpretq_u8_u64(vld1q_u64(&words[6]))));
    uint8x16_t s2 = vaddq_u8(vcntq_u8(vreinterpretq_u8_u64(vld1q_u64(&words[8]))),
                             vcntq_u8(vreinterpretq_u8_u64(vld1q_u64(&words[10]))));
    uint8x16_t s3 = vaddq_u8(vcntq_u8(vreinterpretq_u8_u64(vld1q_u64(&words[12]))),
                             vcntq_u8(vreinterpretq_u8_u64(vld1q_u64(&words[14]))));
    return static_cast<int>(vaddlvq_u8(vaddq_u8(vaddq_u8(s0, s1), vaddq_u8(s2, s3))));
#else
    int total = 0;
    for (std::size_t i = 0; i < 16; ++i) total += std::popcount(words[i]);
    return total;
#endif
  }

  [[nodiscard]] inline int overlap_count(const BitVec1024& rhs) const noexcept {
#if defined(__ARM_NEON)
    uint8x16_t s0 = vaddq_u8(
        vcntq_u8(vreinterpretq_u8_u64(vandq_u64(vld1q_u64(&words[0]), vld1q_u64(&rhs.words[0])))),
        vcntq_u8(vreinterpretq_u8_u64(vandq_u64(vld1q_u64(&words[2]), vld1q_u64(&rhs.words[2])))));
    uint8x16_t s1 = vaddq_u8(
        vcntq_u8(vreinterpretq_u8_u64(vandq_u64(vld1q_u64(&words[4]), vld1q_u64(&rhs.words[4])))),
        vcntq_u8(vreinterpretq_u8_u64(vandq_u64(vld1q_u64(&words[6]), vld1q_u64(&rhs.words[6])))));
    uint8x16_t s2 = vaddq_u8(
        vcntq_u8(vreinterpretq_u8_u64(vandq_u64(vld1q_u64(&words[8]), vld1q_u64(&rhs.words[8])))),
        vcntq_u8(vreinterpretq_u8_u64(vandq_u64(vld1q_u64(&words[10]), vld1q_u64(&rhs.words[10])))));
    uint8x16_t s3 = vaddq_u8(
        vcntq_u8(vreinterpretq_u8_u64(vandq_u64(vld1q_u64(&words[12]), vld1q_u64(&rhs.words[12])))),
        vcntq_u8(vreinterpretq_u8_u64(vandq_u64(vld1q_u64(&words[14]), vld1q_u64(&rhs.words[14])))));
    return static_cast<int>(vaddlvq_u8(vaddq_u8(vaddq_u8(s0, s1), vaddq_u8(s2, s3))));
#else
    int total = 0;
    for (std::size_t i = 0; i < 16; ++i) total += std::popcount(words[i] & rhs.words[i]);
    return total;
#endif
  }

  [[nodiscard]] inline bool dot_parity(const BitVec1024& rhs) const noexcept {
#if defined(__ARM_NEON)
    uint64x2_t a0 = veorq_u64(vandq_u64(vld1q_u64(&words[0]), vld1q_u64(&rhs.words[0])),
                              vandq_u64(vld1q_u64(&words[2]), vld1q_u64(&rhs.words[2])));
    uint64x2_t a1 = veorq_u64(vandq_u64(vld1q_u64(&words[4]), vld1q_u64(&rhs.words[4])),
                              vandq_u64(vld1q_u64(&words[6]), vld1q_u64(&rhs.words[6])));
    uint64x2_t a2 = veorq_u64(vandq_u64(vld1q_u64(&words[8]), vld1q_u64(&rhs.words[8])),
                              vandq_u64(vld1q_u64(&words[10]), vld1q_u64(&rhs.words[10])));
    uint64x2_t a3 = veorq_u64(vandq_u64(vld1q_u64(&words[12]), vld1q_u64(&rhs.words[12])),
                              vandq_u64(vld1q_u64(&words[14]), vld1q_u64(&rhs.words[14])));
    uint64x2_t folded = veorq_u64(veorq_u64(a0, a1), veorq_u64(a2, a3));
    std::uint64_t fold = vgetq_lane_u64(folded, 0) ^ vgetq_lane_u64(folded, 1);
    return (std::popcount(fold) & 1) != 0;
#else
    std::uint64_t fold = 0ULL;
    for (std::size_t i = 0; i < 16; ++i) fold ^= (words[i] & rhs.words[i]);
    return (std::popcount(fold) & 1) != 0;
#endif
  }

  [[nodiscard]] inline bool operator==(const BitVec1024& rhs) const noexcept {
    return words == rhs.words;
  }
};

}
