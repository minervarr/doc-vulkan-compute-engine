/-! # 128-bit integers on 64-bit halves (shaders/include/vkc/int128.glsl)

MODEL of the GLSL code on `Nat`. A `uint64_t` of the shader is a `Nat < 2^64`; every GLSL operation is
modelled the way GLSL defines it for 64-bit unsigned integers: `+`, `-`, `*` wrap modulo `2^64`, `<<` and `>>`
are shifts whose count must be below 64 (GLSL leaves a count `>= 64` undefined; every theorem here
proves that the shader never uses one), `&` and `|` are the bitwise operations of `Nat`.

Lean proves the MODEL, not the GLSL. The gap (that glslc and the driver implement `uint64_t` as the model says,
and that the file has been transcribed correctly) is covered by tests/math64_test.cc, which compares the
integer kernel `shaders/kernels/test_int64.comp` bit for bit with `unsigned __int128` on the CPU, on every
device. The 128-bit numbers are carried in the structure `U128 = (lo, hi)`.
-/
namespace VkcProofs.Int128

/-- Modulus of a `uint64_t`. -/
def W : Nat := 2 ^ 64
/-- Modulus of a 32-bit limb. -/
def S : Nat := 2 ^ 32

/-- GLSL `uint64_t` addition (wraps). -/
def add64 (a b : Nat) : Nat := (a + b) % W
/-- GLSL `uint64_t` subtraction (wraps): `a - b` computed as `a + (2^64 - b)` for `b < 2^64`. -/
def sub64 (a b : Nat) : Nat := (a + (W - b)) % W
/-- GLSL `uint64_t` multiplication (wraps). -/
def mul64w (a b : Nat) : Nat := (a * b) % W
/-- GLSL `uint64_t << k` (bits shifted out are lost). Only meaningful for `k < 64`. -/
def shl64 (a k : Nat) : Nat := (a <<< k) % W
/-- GLSL `uint64_t >> k`. Only meaningful for `k < 64`. -/
def shr64 (a k : Nat) : Nat := a >>> k

/-- `struct vkc_u128 { uint64_t lo, hi; }` (int128.glsl:8). -/
structure U128 where
  lo : Nat
  hi : Nat

/-- A well-formed value: both halves are `uint64_t`. -/
def Valid (x : U128) : Prop := x.lo < W ∧ x.hi < W
/-- The number a `U128` stands for. -/
def val (x : U128) : Nat := x.lo + W * x.hi

/-- `a < b ? 1ul : 0ul` -/
def b2n (c : Bool) : Nat := if c then 1 else 0

/-- Models: shaders/include/vkc/int128.glsl:5-6 (`uint64_t`). Gap covered by: tests/math64_test.cc (vkc_math64_test): every 64-bit operation of the shader is compared with `unsigned __int128`. -/
theorem Wval : W = 18446744073709551616 := by decide
/-- Models: shaders/include/vkc/int128.glsl:20-21 (32-bit limb mask). Gap covered by: tests/math64_test.cc (vkc_math64_test). -/
theorem Sval : S = 4294967296 := by decide

/-! ## vkc_add128 (int128.glsl:10-14) -/

/-- Models `vkc_add128`: `lo = a.lo + b.lo; carry = lo < a.lo ? 1 : 0; hi = a.hi + b.hi + carry`. -/
def add128 (a b : U128) : U128 :=
  let lo := add64 a.lo b.lo
  let carry := b2n (decide (lo < a.lo))
  ⟨lo, add64 (add64 a.hi b.hi) carry⟩

/-- The carry test `lo < a.lo` detects exactly the overflow of the low halves (so the comparison is a correct
carry).
Models: shaders/include/vkc/int128.glsl:11-12 (`carry = lo < a.lo`). Gap covered by: tests/math64_test.cc (vkc_math64_test), words o[2], o[3]. -/
theorem add128_carry_iff (a b : Nat) (ha : a < W) (hb : b < W) :
    add64 a b < a ↔ W ≤ a + b := by
  unfold add64 W at *
  omega

/-- `vkc_add128` computes the sum modulo `2^128`, and returns well-formed halves.
Models: shaders/include/vkc/int128.glsl:10-14 (`vkc_add128`). Gap covered by: tests/math64_test.cc (vkc_math64_test), words o[2], o[3]. -/
theorem add128_val (a b : U128) (ha : Valid a) (hb : Valid b) :
    Valid (add128 a b) ∧ val (add128 a b) = (val a + val b) % (W * W) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  unfold Valid val add128 add64 b2n W at *
  simp only []
  constructor
  · constructor <;> omega
  · by_cases h : (a.lo + b.lo) % 2 ^ 64 < a.lo <;> simp [h] <;> omega

/-! ## vkc_sub128 (int128.glsl:15-18) -/

/-- Models `vkc_sub128`: `borrow = a.lo < b.lo ? 1 : 0; (a.lo - b.lo, a.hi - b.hi - borrow)`. -/
def sub128 (a b : U128) : U128 :=
  let borrow := b2n (decide (a.lo < b.lo))
  ⟨sub64 a.lo b.lo, sub64 (sub64 a.hi b.hi) borrow⟩

/-- `vkc_sub128` is the inverse of the addition modulo `2^128`: `(a - b) + b = a`.
Models: shaders/include/vkc/int128.glsl:15-18 (`vkc_sub128`). Gap covered by: tests/math64_test.cc (vkc_math64_test), words o[4], o[5]. -/
theorem sub128_add (a b : U128) (ha : Valid a) (hb : Valid b) :
    Valid (sub128 a b) ∧ (val (sub128 a b) + val b) % (W * W) = val a := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  unfold Valid val sub128 sub64 b2n W at *
  simp only []
  constructor
  · constructor <;> omega
  · by_cases h : a.lo < b.lo <;> simp [h] <;> omega

/-- When `b <= a` (as numbers) the difference is the exact subtraction, with no wrap.
Models: shaders/include/vkc/int128.glsl:15-18 (`vkc_sub128`). Gap covered by: tests/math64_test.cc (vkc_math64_test), words o[4], o[5]. -/
theorem sub128_exact (a b : U128) (ha : Valid a) (hb : Valid b) (hle : val b ≤ val a) :
    val (sub128 a b) = val a - val b := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  unfold val sub128 sub64 b2n W at *
  simp only []
  by_cases h : a.lo < b.lo <;> simp [h] <;> omega

/-! ## vkc_mul64 (int128.glsl:19-25): the full 64 x 64 -> 128 product from 32-bit limbs -/

/-- Models `vkc_mul64`, line by line, with the 32-bit limbs `a0, a1, b0, b1` and the four partial products
`p00, p01, p10, p11` (each a wrapping `uint64_t` product). -/
def mul128 (a b : Nat) : U128 :=
  let M := S - 1
  let a0 := a &&& M
  let a1 := shr64 a 32
  let b0 := b &&& M
  let b1 := shr64 b 32
  let p00 := mul64w a0 b0
  let p01 := mul64w a0 b1
  let p10 := mul64w a1 b0
  let p11 := mul64w a1 b1
  let mid := add64 (add64 (shr64 p00 32) (p01 &&& M)) (p10 &&& M)
  ⟨(p00 &&& M) ||| shl64 mid 32,
   add64 (add64 (add64 p11 (shr64 p01 32)) (shr64 p10 32)) (shr64 mid 32)⟩

/-- Models: shaders/include/vkc/int128.glsl:20,21 (`a & M`). Gap covered by: tests/math64_test.cc (vkc_math64_test). -/
theorem and_mask (x : Nat) : x &&& (S - 1) = x % 2 ^ 32 := Nat.and_two_pow_sub_one_eq_mod x 32

/-- Models: shaders/include/vkc/int128.glsl:21,23,24,32,34 (`>>`). Gap covered by: tests/math64_test.cc (vkc_math64_test). -/
theorem shr_eq (x k : Nat) : shr64 x k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k

/-- `(mid << 32)` truncated to 64 bits keeps the low 32 bits of `mid`, placed in the high half.
Models: shaders/include/vkc/int128.glsl:24 (`mid << 32`). Gap covered by: tests/math64_test.cc (vkc_math64_test), words o[0], o[1]. -/
theorem shl32_eq (x : Nat) : shl64 x 32 = 2 ^ 32 * (x % 2 ^ 32) := by
  unfold shl64 W
  rw [Nat.shiftLeft_eq, show (2:Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 from rfl, Nat.mul_comm x, Nat.mul_mod_mul_left]

/-- The `|` that joins the low limb and the shifted middle column is an addition: the two operands occupy
disjoint bit ranges.
Models: shaders/include/vkc/int128.glsl:24 (`(p00 & M) | (mid << 32)`). Gap covered by: tests/math64_test.cc (vkc_math64_test), words o[0], o[1]. -/
theorem or_disjoint (x y : Nat) : (x % 2 ^ 32) ||| (2 ^ 32 * y) = x % 2 ^ 32 + 2 ^ 32 * y := by
  rw [Nat.or_comm]
  exact (Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt x (by decide)) y).symm.trans (by omega)

/-- THE theorem of the file: for any two `uint64_t`, `vkc_mul64` returns exactly `a * b` (as a 128-bit
number). In particular no partial product, no sum of the middle column and no shift loses a bit: every `% 2^64`
of the model is the identity on the values that occur.
Models: shaders/include/vkc/int128.glsl:19-25 (`vkc_mul64`). Gap covered by: tests/math64_test.cc (vkc_math64_test), words o[0], o[1]. -/
theorem mul128_exact (a b : Nat) (ha : a < W) (hb : b < W) :
    Valid (mul128 a b) ∧ val (mul128 a b) = a * b := by
  -- limbs
  have hM : S - 1 = 2 ^ 32 - 1 := rfl
  have e0 : a &&& (S - 1) = a % 2 ^ 32 := by rw [hM]; exact Nat.and_two_pow_sub_one_eq_mod a 32
  have f0 : b &&& (S - 1) = b % 2 ^ 32 := by rw [hM]; exact Nat.and_two_pow_sub_one_eq_mod b 32
  have e1 : shr64 a 32 = a / 2 ^ 32 := Nat.shiftRight_eq_div_pow a 32
  have f1 : shr64 b 32 = b / 2 ^ 32 := Nat.shiftRight_eq_div_pow b 32
  unfold Valid val mul128 W at *
  simp only [e0, f0, e1, f1]
  generalize ha0 : a % 2 ^ 32 = a0
  generalize ha1 : a / 2 ^ 32 = a1
  generalize hb0 : b % 2 ^ 32 = b0
  generalize hb1 : b / 2 ^ 32 = b1
  have ha_eq : a = a0 + 2 ^ 32 * a1 := by omega
  have hb_eq : b = b0 + 2 ^ 32 * b1 := by omega
  have a0lt : a0 < 2 ^ 32 := by omega
  have b0lt : b0 < 2 ^ 32 := by omega
  have a1lt : a1 < 2 ^ 32 := by omega
  have b1lt : b1 < 2 ^ 32 := by omega
  -- each partial product is below 2^64: no wrap
  have bnd : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → x * y < 2 ^ 64 := by
    intro x y hx hy
    calc x * y < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 64 := by decide
  have m00 : mul64w a0 b0 = a0 * b0 := Nat.mod_eq_of_lt (bnd _ _ a0lt b0lt)
  have m01 : mul64w a0 b1 = a0 * b1 := Nat.mod_eq_of_lt (bnd _ _ a0lt b1lt)
  have m10 : mul64w a1 b0 = a1 * b0 := Nat.mod_eq_of_lt (bnd _ _ a1lt b0lt)
  have m11 : mul64w a1 b1 = a1 * b1 := Nat.mod_eq_of_lt (bnd _ _ a1lt b1lt)
  have prod : a * b = a0 * b0 + 2 ^ 32 * (a0 * b1 + a1 * b0) + 2 ^ 64 * (a1 * b1) := by
    rw [ha_eq, hb_eq]; grind
  have bnd2 : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → x * y ≤ 18446744065119617025 := by
    intro x y hx hy
    have h1 : x ≤ 4294967295 := by omega
    have h2 : y ≤ 4294967295 := by omega
    exact Nat.le_trans (Nat.mul_le_mul h1 h2) (by decide)
  have c00 := bnd2 _ _ a0lt b0lt
  have c01 := bnd2 _ _ a0lt b1lt
  have c10 := bnd2 _ _ a1lt b0lt
  have c11 := bnd2 _ _ a1lt b1lt
  have bound11 : a1 * b1 < 2 ^ 64 := bnd _ _ a1lt b1lt
  have b00 : a0 * b0 < 2 ^ 64 := bnd _ _ a0lt b0lt
  have b01 : a0 * b1 < 2 ^ 64 := bnd _ _ a0lt b1lt
  have b10 : a1 * b0 < 2 ^ 64 := bnd _ _ a1lt b0lt
  simp only [m00, m01, m10, m11]
  generalize hp00 : a0 * b0 = p00 at *
  generalize hp01 : a0 * b1 = p01 at *
  generalize hp10 : a1 * b0 = p10 at *
  generalize hp11 : a1 * b1 = p11 at *
  simp only [and_mask, shr_eq, shl32_eq, or_disjoint, add64, W]
  have hmid : p00 / 2 ^ 32 + p01 % 2 ^ 32 + p10 % 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt (by omega : p00 / 2 ^ 32 + p01 % 2 ^ 32 < 2 ^ 64),
      Nat.mod_eq_of_lt hmid]
  constructor
  · constructor <;> omega
  · omega

/-! ## vkc_shl128 / vkc_shr128 (int128.glsl:26-35) -/

/-- Models `vkc_shl128` for `0 <= n < 128`. -/
def shl128 (a : U128) (n : Nat) : U128 :=
  if n = 0 then a
  else if 64 ≤ n then ⟨0, shl64 a.lo (n - 64)⟩
  else ⟨shl64 a.lo n, shl64 a.hi n ||| shr64 a.lo (64 - n)⟩

/-- Models `vkc_shr128` for `0 <= n < 128`. -/
def shr128 (a : U128) (n : Nat) : U128 :=
  if n = 0 then a
  else if 64 ≤ n then ⟨shr64 a.hi (n - 64), 0⟩
  else ⟨shr64 a.lo n ||| shl64 a.hi (64 - n), shr64 a.hi n⟩

/-- Every shift count that `vkc_shl128` / `vkc_shr128` hands to a 64-bit shift is below 64 (GLSL leaves a count of
64 or more undefined), for every `n < 128`. The three branches use the counts `n - 64`, `n` and `64 - n`.
Models: shaders/include/vkc/int128.glsl:26-35 (`vkc_shl128`, `vkc_shr128`). Gap covered by: tests/math64_test.cc (vkc_math64_test), words o[7]-o[10] (shifts exercised on random counts). -/
theorem shift_counts_in_range (n : Nat) (h : n < 128) :
    (n ≠ 0 → 64 ≤ n → n - 64 < 64) ∧ (n ≠ 0 → ¬ 64 ≤ n → n < 64 ∧ 0 < 64 - n ∧ 64 - n < 64) := by
  omega

/-- Core identity of the left shift for `0 < n < 64`: with `P = 2^n`, `Q = 2^(64-n)`.
Models: shaders/include/vkc/int128.glsl:29 (`vkc_shl128`, case 0 < n < 64). Gap covered by: tests/math64_test.cc (vkc_math64_test), words o[7], o[8]. -/
theorem shl_core (lo hi P Q : Nat) (hPQ : P * Q = 2 ^ 64) (hlo : lo < 2 ^ 64)
    (hP : 0 < P) (hQ : 0 < Q) :
    P * (lo % Q) + 2 ^ 64 * (P * (hi % Q) + lo / Q) = (lo + 2 ^ 64 * hi) * P % 2 ^ 128 ∧
    P * (lo % Q) < 2 ^ 64 ∧ P * (hi % Q) + lo / Q < 2 ^ 64 := by
  have h1 : lo % Q < Q := Nat.mod_lt _ hQ
  have h2 : hi % Q < Q := Nat.mod_lt _ hQ
  have h3 : lo / Q < P := by
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have b1 : P * (lo % Q) < 2 ^ 64 := by
    rw [← hPQ]; exact Nat.mul_lt_mul_of_pos_left h1 hP
  have b2 : P * (hi % Q) + lo / Q < 2 ^ 64 := by
    have : P * (hi % Q) + P ≤ P * Q := by
      have := Nat.mul_le_mul_left P (show hi % Q + 1 ≤ Q by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    omega
  refine ⟨?_, b1, b2⟩
  have dl : Q * (lo / Q) + lo % Q = lo := Nat.div_add_mod lo Q
  have dh : Q * (hi / Q) + hi % Q = hi := Nat.div_add_mod hi Q
  have e : (lo + 2 ^ 64 * hi) * P = (P * (lo % Q) + 2 ^ 64 * (P * (hi % Q) + lo / Q)) + 2 ^ 128 * (hi / Q) := by
    have e1 : lo * P = 2 ^ 64 * (lo / Q) + P * (lo % Q) := by
      calc lo * P = (Q * (lo / Q) + lo % Q) * P := by rw [dl]
        _ = (P * Q) * (lo / Q) + P * (lo % Q) := by grind
        _ = _ := by rw [hPQ]
    have e2 : hi * P = P * (hi % Q) + 2 ^ 64 * (hi / Q) := by
      calc hi * P = (Q * (hi / Q) + hi % Q) * P := by rw [dh]
        _ = (P * Q) * (hi / Q) + P * (hi % Q) := by grind
        _ = _ := by rw [hPQ]; omega
    calc (lo + 2 ^ 64 * hi) * P = lo * P + 2 ^ 64 * (hi * P) := by grind
      _ = _ := by rw [e1, e2]; grind
  have hlt : P * (lo % Q) + 2 ^ 64 * (P * (hi % Q) + lo / Q) < 2 ^ 128 := by
    have h128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
    rw [h128]
    calc P * (lo % Q) + 2 ^ 64 * (P * (hi % Q) + lo / Q) < 2 ^ 64 + 2 ^ 64 * (P * (hi % Q) + lo / Q) := by omega
      _ = 2 ^ 64 * (P * (hi % Q) + lo / Q + 1) := by grind
      _ ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_left _ (by omega)
  rw [e, Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt hlt).symm

/-- Models: shaders/include/vkc/int128.glsl:29,34 (`64u - n`). Gap covered by: tests/math64_test.cc (vkc_math64_test). -/
theorem pow_split (n : Nat) (h : n ≤ 64) : 2 ^ 64 = 2 ^ n * 2 ^ (64 - n) := by
  rw [← Nat.pow_add]; congr 1; omega

/-- A 64-bit left shift keeps the low `64 - k` bits of the operand (`k <= 64`).
Models: shaders/include/vkc/int128.glsl:28-29 (`a << n` on `uint64_t`). Gap covered by: tests/math64_test.cc (vkc_math64_test), words o[7], o[8]. -/
theorem shl64_eq (x k : Nat) (h : k ≤ 64) : shl64 x k = 2 ^ k * (x % 2 ^ (64 - k)) := by
  unfold shl64 W
  rw [Nat.shiftLeft_eq, pow_split k h, Nat.mul_comm x, Nat.mul_mod_mul_left]

/-- Models: shaders/include/vkc/int128.glsl:26-30 (`vkc_shl128`). Gap covered by: tests/math64_test.cc (vkc_math64_test), words o[7], o[8]. -/
theorem shl128_val (a : U128) (n : Nat) (ha : Valid a) (hn : n < 128) :
    Valid (shl128 a n) ∧ val (shl128 a n) = (val a * 2 ^ n) % (W * W) := by
  obtain ⟨hlo, hhi⟩ := ha
  unfold Valid val shl128
  unfold W at *
  have h128 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
  by_cases h0 : n = 0
  · subst h0
    simp only [ite_true, Nat.pow_zero, Nat.mul_one, h128]
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    rw [Nat.mod_eq_of_lt]
    calc a.lo + 2 ^ 64 * a.hi < 2 ^ 64 + 2 ^ 64 * a.hi := by omega
      _ = 2 ^ 64 * (a.hi + 1) := by grind
      _ ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ 128 := h128
  · by_cases h1 : 64 ≤ n
    · simp only [h0, h1, ite_true, ite_false]
      obtain ⟨k, rfl⟩ : ∃ k, n = 64 + k := ⟨n - 64, by omega⟩
      have hk : 64 + k - 64 = k := by omega
      rw [hk, shl64_eq _ _ (by omega)]
      have hk2 : 2 ^ k * (a.lo % 2 ^ (64 - k)) < 2 ^ 64 := by
        have := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt a.lo (Nat.two_pow_pos (64 - k))) (Nat.two_pow_pos k)
        rw [← pow_split k (by omega)] at this
        exact this
      refine ⟨⟨by decide, hk2⟩, ?_⟩
      have e : (a.lo + 2 ^ 64 * a.hi) * 2 ^ (64 + k) = 2 ^ 64 * (2 ^ k * a.lo) + 2 ^ 128 * (2 ^ k * a.hi) := by
        rw [Nat.pow_add]; grind
      rw [e, ← h128, Nat.add_mul_mod_self_left, Nat.mul_mod_mul_left, pow_split k (by omega), Nat.mul_mod_mul_left]
      exact Nat.zero_add _
    · simp only [h0, h1, ite_false]
      have hn64 : n < 64 := by omega
      rw [shl64_eq _ _ (by omega), shl64_eq _ _ (by omega), shr_eq]
      have hQ : 0 < 2 ^ (64 - n) := Nat.two_pow_pos _
      have hP : 0 < 2 ^ n := Nat.two_pow_pos _
      have core := shl_core a.lo a.hi (2 ^ n) (2 ^ (64 - n)) (pow_split n (by omega)).symm hlo hP hQ
      have h3 : a.lo / 2 ^ (64 - n) < 2 ^ n := by
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← pow_split n (by omega)]; exact hlo)
      have hor : (2 ^ n * (a.hi % 2 ^ (64 - n))) ||| (a.lo / 2 ^ (64 - n)) = 2 ^ n * (a.hi % 2 ^ (64 - n)) + a.lo / 2 ^ (64 - n) :=
        (Nat.two_pow_add_eq_or_of_lt h3 _).symm
      rw [hor]
      obtain ⟨c1, c2, c3⟩ := core
      refine ⟨⟨c2, c3⟩, ?_⟩
      rw [← h128] at c1
      exact c1

/-- Models: shaders/include/vkc/int128.glsl:31-35 (`vkc_shr128`). Gap covered by: tests/math64_test.cc (vkc_math64_test), words o[9], o[10]. -/
theorem shr128_val (a : U128) (n : Nat) (ha : Valid a) (hn : n < 128) :
    Valid (shr128 a n) ∧ val (shr128 a n) = val a / 2 ^ n := by
  obtain ⟨hlo, hhi⟩ := ha
  unfold Valid val shr128
  unfold W at *
  have h128 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
  by_cases h0 : n = 0
  · subst h0
    simp only [ite_true, Nat.pow_zero, Nat.div_one]
    exact ⟨⟨hlo, hhi⟩, trivial⟩
  · by_cases h1 : 64 ≤ n
    · simp only [h0, h1, ite_true, ite_false]
      obtain ⟨k, rfl⟩ : ∃ k, n = 64 + k := ⟨n - 64, by omega⟩
      have hk : 64 + k - 64 = k := by omega
      rw [hk, shr_eq]
      have hd : (a.lo + 2 ^ 64 * a.hi) / 2 ^ 64 = a.hi := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hlo, Nat.zero_add]
      refine ⟨⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hhi, by decide⟩, ?_⟩
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hd]
      simp
    · simp only [h0, h1, ite_false]
      have hn64 : n < 64 := by omega
      rw [shr_eq, shr_eq, shl64_eq _ _ (by omega)]
      have hQ : 0 < 2 ^ (64 - n) := Nat.two_pow_pos _
      have hP : 0 < 2 ^ n := Nat.two_pow_pos _
      have hPQ : 2 ^ n * 2 ^ (64 - n) = 2 ^ 64 := (pow_split n (by omega)).symm
      have h64n : 64 - (64 - n) = n := by omega
      rw [h64n]
      have hl : a.lo / 2 ^ n < 2 ^ (64 - n) := Nat.div_lt_of_lt_mul (by rw [hPQ]; exact hlo)
      have hor : (a.lo / 2 ^ n) ||| (2 ^ (64 - n) * (a.hi % 2 ^ n)) = a.lo / 2 ^ n + 2 ^ (64 - n) * (a.hi % 2 ^ n) := by
        rw [Nat.or_comm]
        rw [Nat.add_comm]
        exact (Nat.two_pow_add_eq_or_of_lt hl _).symm
      rw [hor]
      have hm : a.hi % 2 ^ n < 2 ^ n := Nat.mod_lt _ hP
      have hb : a.lo / 2 ^ n + 2 ^ (64 - n) * (a.hi % 2 ^ n) < 2 ^ 64 := by
        have : 2 ^ (64 - n) * (a.hi % 2 ^ n) + 2 ^ (64 - n) ≤ 2 ^ (64 - n) * 2 ^ n := by
          have := Nat.mul_le_mul_left (2 ^ (64 - n)) (show a.hi % 2 ^ n + 1 ≤ 2 ^ n by omega)
          rw [Nat.mul_add, Nat.mul_one] at this; exact this
        rw [Nat.mul_comm (2 ^ (64 - n)) (2 ^ n), hPQ] at this
        omega
      refine ⟨⟨hb, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hhi⟩, ?_⟩
      have e2 : (a.lo + 2 ^ 64 * a.hi) / 2 ^ n = a.lo / 2 ^ n + 2 ^ (64 - n) * a.hi := by
        rw [← hPQ, Nat.mul_assoc, Nat.add_mul_div_left _ _ hP]
      have key : 2 ^ (64 - n) * a.hi = 2 ^ 64 * (a.hi / 2 ^ n) + 2 ^ (64 - n) * (a.hi % 2 ^ n) := by
        calc 2 ^ (64 - n) * a.hi = 2 ^ (64 - n) * (2 ^ n * (a.hi / 2 ^ n) + a.hi % 2 ^ n) := by rw [Nat.div_add_mod]
          _ = _ := by rw [← hPQ]; grind
      rw [e2, key]
      omega

end VkcProofs.Int128
