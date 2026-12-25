/-! # Workgroup counts (src/blocks.cc) -- the arithmetic that decides how many workgroups run

MODEL on `Nat` (unbounded) of two host formulas: the ceiling division used by Scan, Reduce and Histogram
(src/blocks.cc:59, 88, 150, 172, 207, 225, 436, 466) and `dim2` (src/blocks.cc:236-240) with the thread-index formula
of the FFT kernels (shaders/include/vkc/fft.glsl:24 and the same line in the other four kernels).
The gap (that the C++ types `std::uint32_t` / `std::uint64_t` behave like `Nat` on the values that occur) is
stated in the theorems as explicit bounds. No test reaches those bounds (`total >= 2^32` needs a buffer of more
than 64 GiB); see the finding on `trunc32_loses`.
-/
namespace VkcProofs.Dispatch

/-- `(n + b - 1) / b` of the C++ code. -/
def ceilDiv (n b : Nat) : Nat := (n + b - 1) / b

/-- The `ceilDiv n b` groups of `b` items cover all `n` items, and they are fewer than one extra group.
Models: src/blocks.cc:59,88,150,172,207,225,436,466 (`(n + b - 1) / b`). Gap covered by: tests/blocks_test.cc (vkc_blocks_test: 12 sizes up to 2^24+37) and tests/fft_test.cc (vkc_fft_test). -/
theorem ceilDiv_covers (n b : Nat) (hb : 0 < b) :
    n ≤ ceilDiv n b * b ∧ ceilDiv n b * b < n + b := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (n + b - 1) b
  have h2 := Nat.mod_lt (n + b - 1) hb
  constructor <;> (rw [Nat.mul_comm]; omega)

/-- Models: src/blocks.cc:59,88,150,172,207,225. Gap covered by: vkc_blocks_test. -/
theorem ceilDiv_minimal (n b k : Nat) (hb : 0 < b) (hk : n ≤ k * b) : ceilDiv n b ≤ k := by
  have := ceilDiv_covers n b hb
  rcases Nat.lt_or_ge k (ceilDiv n b) with hc | hc
  · have h : (k + 1) * b ≤ ceilDiv n b * b := Nat.mul_le_mul_right b (by omega)
    have h2 : (k + 1) * b = k * b + b := Nat.succ_mul k b
    omega
  · exact hc

/-- Models: src/blocks.cc:237 (`max(1, ...)` guards the zero case). Gap covered by: vkc_blocks_test (sizes 0 and max_n+1 are refused). -/
theorem ceilDiv_zero_iff (n b : Nat) (hb : 0 < b) : ceilDiv n b = 0 ↔ n = 0 := by
  have := ceilDiv_covers n b hb
  constructor
  · intro h; rw [h] at this; omega
  · intro h; subst h; unfold ceilDiv; exact Nat.div_eq_of_lt (by omega)

/-- Models: src/blocks.cc:239 (`(groups + gx - 1) / gx` with gx = groups). Gap covered by: vkc_fft_test. -/
theorem ceilDiv_self (g : Nat) (hg : 0 < g) : ceilDiv g g = 1 := by
  have h1 := ceilDiv_minimal g g 1 hg (by omega)
  have h2 : ceilDiv g g ≠ 0 := fun h => by have := (ceilDiv_zero_iff g g hg).1 h; omega
  omega

/-- `dim2` of src/blocks.cc:236-240. -/
def groups (total : Nat) : Nat := max 1 (ceilDiv total 256)
def gx (total : Nat) : Nat := min (groups total) 32768
def gy (total : Nat) : Nat := ceilDiv (groups total) (gx total)

/-- fft.glsl:24: `lin = (group.y * gx + group.x) * 256 + local`. -/
def lin (gxv y x l : Nat) : Nat := (y * gxv + x) * 256 + l

/-- Models: src/blocks.cc:238. Gap covered by: vkc_fft_test. -/
theorem gx_pos (total : Nat) : 0 < gx total := by unfold gx groups; omega
/-- Models: src/blocks.cc:238 (`min(groups, 32768)`). Gap covered by: vkc_fft_test. -/
theorem gx_le (total : Nat) : gx total ≤ 32768 := by unfold gx; omega

/-- Coverage: every `i < total` is the linear index of one thread `(y, x, l)` of the grid `gy x gx x 256`, so the
kernel's guard `if (lin >= total) return;` leaves every item processed.
Models: src/blocks.cc:236-240 (`dim2`) and shaders/include/vkc/fft.glsl:24 (`lin`). Gap covered by: vkc_fft_test: batch 5000 and 2^24 points against the long double reference. -/
theorem every_item_has_a_thread (total i : Nat) (hi : i < total) :
    ∃ y x l, y < gy total ∧ x < gx total ∧ l < 256 ∧ lin (gx total) y x l = i := by
  have hg := gx_pos total
  have hc := ceilDiv_covers total 256 (by decide)
  have hw : i / 256 < groups total := by
    unfold groups; omega
  have hcov := (ceilDiv_covers (groups total) (gx total) hg).1
  refine ⟨(i / 256) / gx total, (i / 256) % gx total, i % 256, ?_, Nat.mod_lt _ hg, Nat.mod_lt _ (by decide), ?_⟩
  · unfold gy
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  · unfold lin
    have h1 := Nat.div_add_mod (i / 256) (gx total)
    have h2 : (i / 256) / gx total * gx total + (i / 256) % gx total = i / 256 := by rw [Nat.mul_comm]; exact h1
    rw [h2]; omega

/-- Injectivity: two different threads never get the same index (no item is processed twice).
Models: shaders/include/vkc/fft.glsl:24 (`lin`). Gap covered by: vkc_fft_test. -/
theorem lin_injective (gxv y1 x1 l1 y2 x2 l2 : Nat) (hx1 : x1 < gxv) (hx2 : x2 < gxv)
    (hl1 : l1 < 256) (hl2 : l2 < 256) (h : lin gxv y1 x1 l1 = lin gxv y2 x2 l2) :
    y1 = y2 ∧ x1 = x2 ∧ l1 = l2 := by
  unfold lin at h
  have hl : l1 = l2 := by omega
  subst hl
  have hw : y1 * gxv + x1 = y2 * gxv + x2 := by omega
  have e1 : (y1 * gxv + x1) / gxv = y1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < gxv), Nat.div_eq_of_lt hx1, Nat.zero_add]
  have e2 : (y2 * gxv + x2) / gxv = y2 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < gxv), Nat.div_eq_of_lt hx2, Nat.zero_add]
  have hy : y1 = y2 := by rw [← e1, ← e2, hw]
  subst hy
  exact ⟨rfl, by omega, rfl⟩

/-- Models: shaders/include/vkc/fft.glsl:24. Gap covered by: vkc_fft_test. -/
theorem lin_lt (gxv gyv y x l : Nat) (hy : y < gyv) (hx : x < gxv) (hl : l < 256) :
    lin gxv y x l < gxv * gyv * 256 := by
  unfold lin
  have h1 : (y + 1) * gxv ≤ gyv * gxv := Nat.mul_le_mul_right gxv hy
  have h2 : (y + 1) * gxv = y * gxv + gxv := Nat.succ_mul y gxv
  have h3 : y * gxv + x + 1 ≤ gxv * gyv := by rw [Nat.mul_comm gxv gyv]; omega
  calc (y * gxv + x) * 256 + l < (y * gxv + x + 1) * 256 := by omega
    _ ≤ gxv * gyv * 256 := Nat.mul_le_mul_right 256 h3

/-- Bounds for any `total` that fits the 32-bit push constant: the grid has at most 512 rows (the Vulkan minimum
for `maxComputeWorkGroupCount` is 65535) and the index `lin` of every thread stays below `2^32`, so the 32-bit
arithmetic of the shader does not wrap.
Models: src/blocks.cc:236-240 (`dim2`). Gap covered by: vkc_fft_test covers totals up to about 2^23; totals near 2^32 are NOT tested. -/
theorem grid_bounds (total : Nat) (h : total < 2 ^ 32) :
    gy total ≤ 512 ∧ gx total * gy total ≤ 2 ^ 24 := by
  have hc := ceilDiv_covers total 256 (by decide)
  have hg : groups total ≤ 2 ^ 24 := by unfold groups; omega
  have hpos : 0 < groups total := by unfold groups; omega
  by_cases hs : groups total ≤ 32768
  · have hx : gx total = groups total := by unfold gx; omega
    have hy : gy total = 1 := by unfold gy; rw [hx]; exact ceilDiv_self _ hpos
    rw [hy, hx]; omega
  · have hx : gx total = 32768 := by unfold gx; omega
    have hy : gy total ≤ 512 := by
      unfold gy; rw [hx]; exact ceilDiv_minimal _ _ _ (by decide) (by omega)
    refine ⟨hy, ?_⟩
    rw [hx]
    calc 32768 * gy total ≤ 32768 * 512 := Nat.mul_le_mul_left _ hy
      _ = 2 ^ 24 := by decide

/-- Models: shaders/include/vkc/fft.glsl:24 (32-bit `uint lin`). Gap covered by: vkc_fft_test covers totals up to about 2^23; totals near 2^32 are NOT tested. -/
theorem lin_below_2_32 (total y x l : Nat) (h : total < 2 ^ 32) (hy : y < gy total) (hx : x < gx total) (hl : l < 256) :
    lin (gx total) y x l < 2 ^ 32 := by
  have := lin_lt _ _ y x l hy hx hl
  have := (grid_bounds total h).2
  calc lin (gx total) y x l < gx total * gy total * 256 := by assumption
    _ ≤ 2 ^ 24 * 256 := Nat.mul_le_mul_right 256 (by assumption)
    _ = 2 ^ 32 := by decide

/-- FINDING (latent, not reachable on this hardware). `step_push` (src/blocks.cc:297-300) stores
`threads = batch * n / 2` (or `/ 4`) into a `std::uint32_t` with `static_cast`, and `Fft::create` does not check
that it fits. For `total >= 2^32` the shader would compare `lin` with the truncated value, which is smaller than
`total`: threads would be skipped silently. A buffer for that many complex values needs at least 64 GiB (2^33 complex values of 8 bytes).
Models: src/blocks.cc:297-300 (`static_cast<std::uint32_t>(threads)`). Gap covered by: NO test reaches it (needs a buffer of at least 64 GiB). -/
theorem trunc32_loses (total : Nat) (h : 2 ^ 32 ≤ total) : total % 2 ^ 32 < total := by
  have := Nat.mod_lt total (by decide : 0 < 2 ^ 32)
  have := Nat.mod_add_div total (2 ^ 32)
  have h2 : 1 ≤ total / 2 ^ 32 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
  have : 2 ^ 32 * 1 ≤ 2 ^ 32 * (total / 2 ^ 32) := Nat.mul_le_mul_left _ h2
  omega

end VkcProofs.Dispatch
