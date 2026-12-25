import VkcProofs.Int128
/-! # Counter-based random numbers (shaders/include/vkc/random.glsl, random_gauss.glsl)

MODEL on `Nat`: a `uint64_t` is a `Nat < 2^64`; `*` and `+` wrap modulo `2^64`; `^` is `^^^`; `>>` is `>>>`.
Same honesty rule as Int128.lean: Lean proves the model; the gap (that the GPU executes the 64-bit integer
operations as modelled) is covered by tests/math64_test.cc, which compares `vkc_random_u64` with SplitMix64 on the
CPU, bit for bit, on every device, and checks a chi-square uniformity statistic.
-/
namespace VkcProofs.Random
open VkcProofs.Int128

/-- random.glsl:9-13, `vkc_mix64` (the SplitMix64 finalizer). -/
def mix64 (z0 : Nat) : Nat :=
  let z1 := mul64w (z0 ^^^ shr64 z0 30) 0xBF58476D1CE4E5B9
  let z2 := mul64w (z1 ^^^ shr64 z1 27) 0x94D049BB133111EB
  z2 ^^^ shr64 z2 31

/-- random.glsl:14-16, `vkc_random_u64`: `mix64(key + counter * 0x9E3779B97F4A7C15)`. -/
def randomU64 (key counter : Nat) : Nat :=
  mix64 (add64 key (mul64w counter 0x9E3779B97F4A7C15))

/-- The three odd constants of the generator are coprime to `2^64`; this is what makes each multiplication a
permutation of the 64-bit values.
Models: shaders/include/vkc/random.glsl:10,11,15 (the constants). Gap covered by: tests/math64_test.cc (vkc_math64_test), word o[6] equals SplitMix64. -/
theorem consts_coprime :
    Nat.Coprime W 0x9E3779B97F4A7C15 ∧ Nat.Coprime W 0xBF58476D1CE4E5B9 ∧ Nat.Coprime W 0x94D049BB133111EB := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Multiplying by a number coprime to `2^64` modulo `2^64` is injective on `uint64_t` values.
Models: random.glsl:10,11,15 (`* constant` on `uint64_t`). Gap covered by: tests/math64_test.cc (vkc_math64_test). -/
theorem mulw_injective (c x y : Nat) (hc : Nat.Coprime W c) (hx : x < W) (hy : y < W)
    (h : mul64w x c = mul64w y c) : x = y := by
  unfold mul64w at h
  rcases Nat.le_total x y with hxy | hxy
  · have hz := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    have hd : W ∣ (y - x) * c := by rw [Nat.sub_mul]; exact Nat.dvd_of_mod_eq_zero hz
    have := Nat.Coprime.dvd_of_dvd_mul_right hc hd
    rcases Nat.eq_zero_or_pos (y - x) with h0 | h0
    · omega
    · have := Nat.le_of_dvd h0 this
      unfold W at *
      omega
  · have hz := Nat.sub_mod_eq_zero_of_mod_eq h
    have hd : W ∣ (x - y) * c := by rw [Nat.sub_mul]; exact Nat.dvd_of_mod_eq_zero hz
    have := Nat.Coprime.dvd_of_dvd_mul_right hc hd
    rcases Nat.eq_zero_or_pos (x - y) with h0 | h0
    · omega
    · have := Nat.le_of_dvd h0 this
      unfold W at *
      omega

/-- `x ^ (x >> s)` is injective for `s > 0`: if two values have the same image, their XOR `d` satisfies
`d = d >> s`, which forces `d = 0`.
Models: random.glsl:10,11,12 (`z ^ (z >> s)`). Gap covered by: tests/math64_test.cc (vkc_math64_test). -/
theorem xorshift_injective (x y s : Nat) (hs : 0 < s) (h : (x ^^^ (x >>> s)) = (y ^^^ (y >>> s))) : x = y := by
  have e : (x ^^^ y) ^^^ ((x ^^^ y) >>> s) = 0 := by
    rw [Nat.shiftRight_xor_distrib]
    have h2 : (x ^^^ (x >>> s)) ^^^ (y ^^^ (y >>> s)) = 0 := by rw [h]; exact Nat.xor_self _
    rw [← h2]
    grind
  have hd : (x ^^^ y) = (x ^^^ y) >>> s := by
    have := congrArg (fun t => t ^^^ ((x ^^^ y) >>> s)) e
    simpa [Nat.xor_assoc] using this
  by_cases hz : x ^^^ y = 0
  · have := congrArg (fun t => t ^^^ y) hz
    simpa [Nat.xor_assoc] using this
  · exfalso
    have hlt : (x ^^^ y) >>> s < (x ^^^ y) := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega))
    omega

/-- Models: random.glsl:10-12. Gap covered by: tests/math64_test.cc (vkc_math64_test). -/
theorem xorshift_lt (x s : Nat) (hx : x < W) : (x ^^^ (x >>> s)) < W := by
  have : (x >>> s) < W := Nat.lt_of_le_of_lt (Nat.shiftRight_le x s) hx
  exact Nat.xor_lt_two_pow (n := 64) hx this

/-- Models: random.glsl:10,11,15. Gap covered by: tests/math64_test.cc (vkc_math64_test). -/
theorem mulw_lt (x c : Nat) : mul64w x c < W := Nat.mod_lt _ (by decide)

/-- `vkc_mix64` is injective on `uint64_t` values: two different inputs never collide. (A map of a finite set
into itself that is injective is a bijection.)
Models: random.glsl:9-13 (`vkc_mix64`). Gap covered by: tests/math64_test.cc (vkc_math64_test), words o[6], o[11] equal SplitMix64 on the CPU; chi-square uniformity. -/
theorem mix64_injective (a b : Nat) (ha : a < W) (hb : b < W) (h : mix64 a = mix64 b) : a = b := by
  obtain ⟨_, c1, c2⟩ := consts_coprime
  unfold mix64 at h
  simp only [shr64] at h
  have s3 := xorshift_injective _ _ 31 (by decide) h
  have s2 := mulw_injective _ _ _ c2 (xorshift_lt _ _ (mulw_lt _ _)) (xorshift_lt _ _ (mulw_lt _ _)) s3
  have s2' := xorshift_injective _ _ 27 (by decide) s2
  have s1 := mulw_injective _ _ _ c1 (xorshift_lt _ _ ha) (xorshift_lt _ _ hb) s2'
  exact xorshift_injective _ _ 30 (by decide) s1

/-- For a fixed key, different counters never give the same 64-bit output: the stream of
`vkc_random_u64(key, 0), vkc_random_u64(key, 1), ...` has no repeat before `2^64` values.
Models: random.glsl:14-16 (`vkc_random_u64`). Gap covered by: tests/math64_test.cc (vkc_math64_test), word o[6]; the injectivity itself (no repeat in 2^64 draws) has no test, it cannot be run. -/
theorem randomU64_injective_in_counter (key c1 c2 : Nat) (h1 : c1 < W) (h2 : c2 < W)
    (h : randomU64 key c1 = randomU64 key c2) : c1 = c2 := by
  obtain ⟨g, _, _⟩ := consts_coprime
  unfold randomU64 at h
  have hm := mix64_injective _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h
  unfold add64 at hm
  have hm2 : mul64w c1 0x9E3779B97F4A7C15 = mul64w c2 0x9E3779B97F4A7C15 := by
    have a1 := mulw_lt c1 0x9E3779B97F4A7C15
    have a2 := mulw_lt c2 0x9E3779B97F4A7C15
    unfold W at *
    omega
  exact mulw_injective _ _ _ g h1 h2 hm2

/-! ## Unit interval (random.glsl:17-20) -/

/-- `vkc_random_unit`: the integer fed to `double(...)` is `r >> 11`; it is below `2^53`, so the conversion is
exact (a `double` holds every integer up to `2^53`), and multiplying by `2^-53` is an exact power-of-two scaling.
The result is therefore `q / 2^53` with `q < 2^53`: in `[0, 1)`, never 1.
Models: random.glsl:17-20 (`vkc_random_unit`). Gap covered by: NO test checks the exactness of the double conversion; chi-square in tests/math64_test.cc (vkc_math64_test) is statistical only. -/
theorem unit_integer_below_2_53 (r : Nat) (hr : r < W) : (r >>> 11) < 2 ^ 53 := by
  rw [Nat.shiftRight_eq_div_pow]
  unfold W at hr
  exact Nat.div_lt_of_lt_mul (by omega)

/-! ## Gaussian uniform (random_gauss.glsl:9): FINDING -/

/-- Round-to-nearest-even of the half-integer `q + 1/2` to an integer, which is what a `double` addition does for
`q >= 2^52` (there the spacing of doubles is 1, so `q + 1/2` lies exactly midway between `q` and `q + 1`; IEEE 754
resolves the tie to the even neighbour). -/
def roundTiesEvenHalf (q : Nat) : Nat := if q % 2 = 0 then q else q + 1

/-- `double(q) + 0.5` is exact only for `q < 2^52`: for `2^52 <= q < 2^53` the doubles of that binade are the
integers, and `q + 1/2` (that is `(2q+1)/2`) is not one of them.
Models: random_gauss.glsl:9 (`double(...) + 0.5lf`). Gap covered by: NO test; a C program run by hand on 2026-12-24 confirmed the rounding (see the finding). -/
theorem half_not_integer (q : Nat) : ¬ ∃ m : Nat, 2 * m = 2 * q + 1 := by
  rintro ⟨m, hm⟩; omega

/-- FINDING. The comment of `vkc_random_gauss2` says `u` is in `(0, 1)`. With `q = r >> 11 = 2^53 - 1` (the largest
value) the rounded sum is `2^53`, so `u = 2^53 * 2^-53 = 1` exactly. The probability is `2^-53` per sample and the
consequence is harmless (`log 1 = 0`, radius 0, both outputs 0), but the interval is `(0, 1]`, not `(0, 1)`.
Models: random_gauss.glsl:9 (`u` in the Gaussian generator). Gap covered by: NO test draws the event (probability 2^-53 per sample); a C program run by hand confirmed `(double)(2^53-1)+0.5` rounds to 2^53; the Gaussian mean and variance are checked in tests/math64_test.cc (vkc_math64_test). -/
theorem gauss_u_can_be_one : roundTiesEvenHalf (2 ^ 53 - 1) = 2 ^ 53 := by decide

/-- For every smaller `q` the rounded value stays below `2^53`, so `u < 1` there.
Models: random_gauss.glsl:9. Gap covered by: NO test; the mean and variance of the Gaussian samples are checked in tests/math64_test.cc (vkc_math64_test). -/
theorem gauss_u_below_one (q : Nat) (hq : q < 2 ^ 53 - 1) : roundTiesEvenHalf q < 2 ^ 53 := by
  unfold roundTiesEvenHalf; split <;> omega

end VkcProofs.Random
