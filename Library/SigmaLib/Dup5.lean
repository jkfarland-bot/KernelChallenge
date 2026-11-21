module

public import LaneLib.Lanes

@[expose] public section

/-!
# Σ0 and Σ1 in five kernel operations (GT-F, r4c)

The shape `v1 = ((2^w+1)*x) * 2^k; v2 = v1 >>> (a+k); v3 = v1 ^^^ v2; v4 = v3 >>> (b+k); y = v4 ^^^ v2`
(mul, shiftRight, xor, shiftRight, xor: five operations) equals the library's `sigB w a b (a+b+k) x`,
the xor of the three shifted duplicates, because the second shift acts on an xor and so produces two
shifted copies at once; the pre-shift `k` makes the third rotation amount the sum of the other two
plus `k`.  Σ0 = (2, 13, 22): k = 7.  Σ1 = (6, 11, 25): k = 8.  Core Lean only (through LaneLib).
-/
namespace SigmaLib.Dup5
open Lanes

/-- The five-operation shape, as a function of the width, the pre-shift and two rotation amounts. -/
def dup5 (w k a b x : Nat) : Nat :=
  let v1 := ((2 ^ w + 1) * x) * 2 ^ k
  let v2 := v1 >>> (a + k)
  let v3 := v1 ^^^ v2
  let v4 := v3 >>> (b + k)
  v4 ^^^ v2

/-- A pre-shift by `k` followed by a right shift by `a + k` is a right shift by `a`. -/
theorem mul_pow_shiftRight (u k a : Nat) : (u * 2 ^ k) >>> (a + k) = u >>> a := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_add,
    Nat.mul_div_mul_right _ _ (Nat.two_pow_pos k)]

/-- The five-operation shape is the xor of the three shifted duplicates (rotations `a`, `b`, `a+b+k`). -/
theorem dup5_eq_sigB (w k a b x : Nat) : dup5 w k a b x = sigB w a b (a + b + k) x := by
  dsimp only [dup5, sigB]
  rw [Nat.shiftRight_xor_distrib, ← Nat.shiftRight_add, mul_pow_shiftRight, mul_pow_shiftRight,
    show a + k + (b + k) = (a + b + k) + k by omega, mul_pow_shiftRight]
  ac_rfl

/-- Σ0 in five operations, literal form, for every 32-bit word: the low 32 bits are
`ROTR 2 xor ROTR 13 xor ROTR 22` (the specification's shift-or form, as in `sigB_mod`). -/
theorem Sigma0_five (x : Nat) (hx : x < 2 ^ 32) :
    (let v1 := x * (2 ^ 39 + 2 ^ 7)
     let v2 := v1 >>> 9
     let v3 := v1 ^^^ v2
     let v4 := v3 >>> 20
     v4 ^^^ v2) % 2 ^ 32
      = ((x >>> 2 ||| x <<< (32 - 2)) % 2 ^ 32) ^^^ ((x >>> 13 ||| x <<< (32 - 13)) % 2 ^ 32) ^^^
        ((x >>> 22 ||| x <<< (32 - 22)) % 2 ^ 32) := by
  have h2 : (2 ^ 39 + 2 ^ 7 : Nat) = (2 ^ 32 + 1) * 2 ^ 7 := by decide
  have h : x * (2 ^ 39 + 2 ^ 7) = ((2 ^ 32 + 1) * x) * 2 ^ 7 := by
    rw [h2, Nat.mul_comm (2 ^ 32 + 1) x, Nat.mul_assoc]
  rw [h]
  show dup5 32 7 2 13 x % 2 ^ 32 = _
  rw [dup5_eq_sigB]
  exact sigB_mod 32 2 13 (2 + 13 + 7) x hx (by decide) (by decide) (by decide)

/-- Σ1 in five operations, literal form. -/
theorem Sigma1_five (x : Nat) (hx : x < 2 ^ 32) :
    (let v1 := x * (2 ^ 40 + 2 ^ 8)
     let v2 := v1 >>> 14
     let v3 := v1 ^^^ v2
     let v4 := v3 >>> 19
     v4 ^^^ v2) % 2 ^ 32
      = ((x >>> 6 ||| x <<< (32 - 6)) % 2 ^ 32) ^^^ ((x >>> 11 ||| x <<< (32 - 11)) % 2 ^ 32) ^^^
        ((x >>> 25 ||| x <<< (32 - 25)) % 2 ^ 32) := by
  have h2 : (2 ^ 40 + 2 ^ 8 : Nat) = (2 ^ 32 + 1) * 2 ^ 8 := by decide
  have h : x * (2 ^ 40 + 2 ^ 8) = ((2 ^ 32 + 1) * x) * 2 ^ 8 := by
    rw [h2, Nat.mul_comm (2 ^ 32 + 1) x, Nat.mul_assoc]
  rw [h]
  show dup5 32 8 6 11 x % 2 ^ 32 = _
  rw [dup5_eq_sigB]
  exact sigB_mod 32 6 11 (6 + 11 + 8) x hx (by decide) (by decide) (by decide)

/-- The largest intermediate of the Σ0 program is below `2^72` (so far below the `2^128` bound);
`v2, v3, v4` are shifts or xors of values below `2^72`. -/
theorem Sigma0_five_bound (x : Nat) (hx : x < 2 ^ 32) : x * (2 ^ 39 + 2 ^ 7) < 2 ^ 72 := by
  have h1 : x * (2 ^ 39 + 2 ^ 7) < 2 ^ 32 * (2 ^ 39 + 2 ^ 7) :=
    Nat.mul_lt_mul_of_pos_right hx (by decide)
  exact Nat.lt_of_lt_of_le h1 (by decide)

/-- The duplicate shifted right by the full width is the word itself (for `x < 2^w`). -/
theorem dup_shiftRight_w (w x : Nat) (hx : x < 2 ^ w) : ((2 ^ w + 1) * x) >>> w = x := by
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul, Nat.one_mul, Nat.mul_add_div (Nat.two_pow_pos w),
    Nat.div_eq_of_lt hx, Nat.add_zero]

/-- The same five-operation shape computes the small sigmas: when `r1 + r2 + k = w + s` the third
shifted duplicate is the plain shift `x >>> s` (its low copy has fallen off). -/
theorem dup5_eq_sigS (w k r1 r2 s x : Nat) (hx : x < 2 ^ w) (hk : r1 + r2 + k = w + s) :
    dup5 w k r1 r2 x = sigS w r1 r2 s x := by
  rw [dup5_eq_sigB, hk]
  unfold sigB sigS
  rw [Nat.shiftRight_add, dup_shiftRight_w w x hx]

/-- σ0 in five operations, literal form: `x * (2^42 + 2^10)`, shifts 17 and 28. -/
theorem sigma0_five (x : Nat) (hx : x < 2 ^ 32) :
    (let v1 := x * (2 ^ 42 + 2 ^ 10)
     let v2 := v1 >>> 17
     let v3 := v1 ^^^ v2
     let v4 := v3 >>> 28
     v4 ^^^ v2) % 2 ^ 32
      = ((x >>> 7 ||| x <<< (32 - 7)) % 2 ^ 32) ^^^ ((x >>> 18 ||| x <<< (32 - 18)) % 2 ^ 32) ^^^
        (x >>> 3) % 2 ^ 32 := by
  have h2 : (2 ^ 42 + 2 ^ 10 : Nat) = (2 ^ 32 + 1) * 2 ^ 10 := by decide
  have h : x * (2 ^ 42 + 2 ^ 10) = ((2 ^ 32 + 1) * x) * 2 ^ 10 := by
    rw [h2, Nat.mul_comm (2 ^ 32 + 1) x, Nat.mul_assoc]
  rw [h]
  show dup5 32 10 7 18 x % 2 ^ 32 = _
  rw [dup5_eq_sigS 32 10 7 18 3 x hx (by decide)]
  exact sigS_mod 32 7 18 3 x hx (by decide) (by decide)

/-- σ1 in five operations, literal form: `x * (2^38 + 2^6)`, shifts 23 and 25. -/
theorem sigma1_five (x : Nat) (hx : x < 2 ^ 32) :
    (let v1 := x * (2 ^ 38 + 2 ^ 6)
     let v2 := v1 >>> 23
     let v3 := v1 ^^^ v2
     let v4 := v3 >>> 25
     v4 ^^^ v2) % 2 ^ 32
      = ((x >>> 17 ||| x <<< (32 - 17)) % 2 ^ 32) ^^^ ((x >>> 19 ||| x <<< (32 - 19)) % 2 ^ 32) ^^^
        (x >>> 10) % 2 ^ 32 := by
  have h2 : (2 ^ 38 + 2 ^ 6 : Nat) = (2 ^ 32 + 1) * 2 ^ 6 := by decide
  have h : x * (2 ^ 38 + 2 ^ 6) = ((2 ^ 32 + 1) * x) * 2 ^ 6 := by
    rw [h2, Nat.mul_comm (2 ^ 32 + 1) x, Nat.mul_assoc]
  rw [h]
  show dup5 32 6 17 19 x % 2 ^ 32 = _
  rw [dup5_eq_sigS 32 6 17 19 10 x hx (by decide)]
  exact sigS_mod 32 17 19 10 x hx (by decide) (by decide)

/-- All intermediates of the four programs stay far below `2^128`: the first value is below
`2^(w + k + 33)`, the others are shifts or xors of it (xor of two values below `2^m` is below `2^m`). -/
theorem dup5_first_lt (w k x : Nat) (hx : x < 2 ^ w) : ((2 ^ w + 1) * x) * 2 ^ k < 2 ^ (w + w + k) := by
  have h1 : (2 ^ w + 1) * x < 2 ^ (w + w) := dup_lt_pow (w + w) w x hx (Nat.le_refl _)
  have h2 : (2 ^ w + 1) * x * 2 ^ k < 2 ^ (w + w) * 2 ^ k := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos k)
  rw [← Nat.pow_add] at h2
  exact h2

end SigmaLib.Dup5
