/-! # Phase reduction of `vkc_sincos_turns` (shaders/include/vkc/math64.glsl:84-95)

MODEL on `Nat` of the INTEGER part of the sine/cosine of a phase in turns (one turn = `2^64`). Lean proves the
integer reduction (quadrant, mirror and the split of the 62-bit angle into two exact `double` halves); the
floating-point polynomial that follows (lines 96-113) is not modelled: it is covered by tests/math64_test.cc
(bit-exact against the CPU mirror `tests/math64_ref.hh` and error against `long double`, on the RTX 3050; the
Intel UHD has no fp64).
-/
namespace VkcProofs.Phase

/-- math64.glsl:87-91 for a phase `p < 2^64`: quadrant, in-quadrant part, mirror flag, mirrored angle. -/
def quad (p : Nat) : Nat := p >>> 62
def frac (p : Nat) : Nat := p &&& (2 ^ 62 - 1)
def swap (p : Nat) : Bool := decide (2 ^ 61 ≤ frac p)
def gang (p : Nat) : Nat := if swap p then 2 ^ 62 - frac p else frac p
/-- math64.glsl:92: `g_hi = (g >> 31) << 31`, `g_lo = g & 0x7FFFFFFF`. -/
def gHi (g : Nat) : Nat := (g >>> 31) <<< 31
def gLo (g : Nat) : Nat := g &&& (2 ^ 31 - 1)

/-- Models: shaders/include/vkc/math64.glsl:87-92 (`vkc_sincos_turns`). Gap covered by: tests/math64_test.cc (vkc_math64_test): sine and cosine of 2^18 phases are bit-identical to the CPU mirror tests/math64_ref.hh (RTX 3050 only; the Intel UHD has no fp64). -/
theorem phase_split (p : Nat) (hp : p < 2 ^ 64) : p = quad p * 2 ^ 62 + frac p ∧ quad p < 4 ∧ frac p < 2 ^ 62 := by
  unfold quad frac
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨?_, ?_, Nat.mod_lt _ (by decide)⟩
  · omega
  · omega

/-- The mirrored angle `g` is in `[0, 2^61]` (so `angle = g * (pi/2) * 2^-62` is at most `pi/4`) and mirrors
`f` exactly: `g + f = 2^62` when the flag is set, `g = f` otherwise.
Models: shaders/include/vkc/math64.glsl:87-92 (`vkc_sincos_turns`). Gap covered by: tests/math64_test.cc (vkc_math64_test): sine and cosine of 2^18 phases are bit-identical to the CPU mirror tests/math64_ref.hh (RTX 3050 only; the Intel UHD has no fp64). -/
theorem gang_range (p : Nat) (hp : p < 2 ^ 64) :
    gang p ≤ 2 ^ 61 ∧ (swap p = true → gang p + frac p = 2 ^ 62) ∧ (swap p = false → gang p = frac p) := by
  obtain ⟨_, _, hf⟩ := phase_split p hp
  unfold gang swap
  by_cases h : 2 ^ 61 ≤ frac p
  · simp [h]; omega
  · simp [h]; omega

/-- The two halves of `g` add up to `g` and are exact `double`s: `g_hi` is a multiple of `2^31` with at most
`2^30` as multiplier, `g_lo` is below `2^31`; both are integers below `2^53`.
Models: shaders/include/vkc/math64.glsl:87-92 (`vkc_sincos_turns`). Gap covered by: tests/math64_test.cc (vkc_math64_test): sine and cosine of 2^18 phases are bit-identical to the CPU mirror tests/math64_ref.hh (RTX 3050 only; the Intel UHD has no fp64). -/
theorem split_exact (g : Nat) (hg : g ≤ 2 ^ 61) :
    gHi g + gLo g = g ∧ gLo g < 2 ^ 31 ∧ gHi g = 2 ^ 31 * (g >>> 31) ∧ (g >>> 31) ≤ 2 ^ 30 := by
  unfold gHi gLo
  rw [Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  refine ⟨?_, Nat.mod_lt _ (by decide), by rw [Nat.mul_comm], ?_⟩
  · omega
  · omega

/-- Distinct phases give distinct `(quadrant, mirror, g)` triples: the reduction loses no information.
Models: shaders/include/vkc/math64.glsl:87-92 (`vkc_sincos_turns`). Gap covered by: tests/math64_test.cc (vkc_math64_test): sine and cosine of 2^18 phases are bit-identical to the CPU mirror tests/math64_ref.hh (RTX 3050 only; the Intel UHD has no fp64). -/
theorem reduction_injective (p q : Nat) (hp : p < 2 ^ 64) (hq : q < 2 ^ 64)
    (h1 : quad p = quad q) (h2 : swap p = swap q) (h3 : gang p = gang q) : p = q := by
  obtain ⟨ep, _, fp⟩ := phase_split p hp
  obtain ⟨eq, _, fq⟩ := phase_split q hq
  obtain ⟨_, ap1, ap2⟩ := gang_range p hp
  obtain ⟨_, aq1, aq2⟩ := gang_range q hq
  have : frac p = frac q := by
    cases hs : swap p
    · have hs' : swap q = false := by rw [← h2]; exact hs
      have := ap2 hs; have := aq2 hs'; omega
    · have hs' : swap q = true := by rw [← h2]; exact hs
      have := ap1 hs; have := aq1 hs'; omega
  omega

end VkcProofs.Phase
