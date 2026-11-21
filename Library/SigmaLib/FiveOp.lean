module

public import Init

@[expose] public section

/-!
# Five-operation SHA-256 Sigma / sigma (GT-O, r4c). Core Lean only.

Program shape (model K_128, each line one kernel Nat operation):
  v = x * M,  a = v >>> p,  b = v ^^^ a,  c = b >>> q,  y = a ^^^ c
with M = 2^c0 + 2^(c0+32). Since x * M = (x * (2^32+1)) * 2^c0, the shifts give
y = D >>> (p-c0) ^^^ D >>> (q-c0) ^^^ D >>> (p+q-c0) for the duplicate D = x * (2^32+1).
The first six lemmas are copied from the team library LaneLib/Lanes.lean (unchanged).
-/
namespace SigmaLib.FiveOp

def rotr (w x r : Nat) : Nat := x / 2 ^ r + 2 ^ (w - r) * (x % 2 ^ r)

theorem dup_core (P Q q m : Nat) (hP : 0 < P) (hm : m < P) :
    (P * q + m) * (Q * P + 1) / P = q + Q * m + Q * P * q := by
  have e : (P * q + m) * (Q * P + 1) = m + P * (q * Q * P + m * Q + q) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    ac_rfl
  rw [e, Nat.add_mul_div_left m _ hP, Nat.div_eq_of_lt hm, Nat.zero_add]
  ac_rfl

theorem dup_shiftRight (w x r : Nat) (hr : r ≤ w) :
    (x * (2 ^ w + 1)) >>> r = rotr w x r + 2 ^ w * (x / 2 ^ r) := by
  have hw : 2 ^ w = 2 ^ (w - r) * 2 ^ r := by rw [← Nat.pow_add, Nat.sub_add_cancel hr]
  have hm : x % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
  have key := dup_core (2 ^ r) (2 ^ (w - r)) (x / 2 ^ r) (x % 2 ^ r) (Nat.two_pow_pos r) hm
  rw [Nat.div_add_mod, ← hw] at key
  rw [Nat.shiftRight_eq_div_pow, rotr]
  exact key

theorem rotr_lt (w x r : Nat) (hx : x < 2 ^ w) (hr : r ≤ w) : rotr w x r < 2 ^ w := by
  have hw : 2 ^ w = 2 ^ (w - r) * 2 ^ r := by rw [← Nat.pow_add, Nat.sub_add_cancel hr]
  have h1 : x / 2 ^ r < 2 ^ (w - r) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← hw]; exact hx
  have h2 : x % 2 ^ r + 1 ≤ 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
  have h3 : 2 ^ (w - r) * (x % 2 ^ r) + 2 ^ (w - r) ≤ 2 ^ (w - r) * 2 ^ r := by
    rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ h2
  rw [rotr, hw]
  omega

theorem rotr_eq_or (w x r : Nat) (hx : x < 2 ^ w) (hr : r ≤ w) :
    ((x >>> r) ||| (x <<< (w - r))) % 2 ^ w = rotr w x r := by
  have hw : 2 ^ w = 2 ^ (w - r) * 2 ^ r := by rw [← Nat.pow_add, Nat.sub_add_cancel hr]
  have h1 : x >>> r < 2 ^ (w - r) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← hw]; exact hx
  have h2 : (x <<< (w - r)) % 2 ^ w = 2 ^ (w - r) * (x % 2 ^ r) := by
    rw [Nat.shiftLeft_eq, hw, Nat.mul_comm x, Nat.mul_mod_mul_left]
  rw [Nat.or_mod_two_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w r))),
    h2, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h1, rotr, Nat.shiftRight_eq_div_pow, Nat.add_comm]

theorem dup_rotr (w x r : Nat) (hx : x < 2 ^ w) (hr : r ≤ w) :
    ((x * (2 ^ w + 1)) >>> r) % 2 ^ w = ((x >>> r) ||| (x <<< (w - r))) % 2 ^ w := by
  rw [dup_shiftRight w x r hr, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (rotr_lt w x r hx hr), rotr_eq_or w x r hx hr]

/-! ## New lemmas -/

/-- Specification rotation of a `w`-bit word (shift-or-mask form). -/
def ror (w x r : Nat) : Nat := ((x >>> r) ||| (x <<< (w - r))) % 2 ^ w

theorem shiftRight_xor' (a b n : Nat) : (a ^^^ b) >>> n = (a >>> n) ^^^ (b >>> n) :=
  Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_xor, Nat.testBit_shiftRight]

theorem xor_mod_two_pow' (a b n : Nat) : (a ^^^ b) % 2 ^ n = (a % 2 ^ n) ^^^ (b % 2 ^ n) :=
  Nat.eq_of_testBit_eq fun i => by
    by_cases h : i < n <;> simp [h, Nat.testBit_xor, Nat.testBit_mod_two_pow]

/-- Free pre-shift: a factor `2^c` in the multiplier is undone by any later right shift `c + r`. -/
theorem mul_pow_shiftRight (D c r : Nat) : (D * 2 ^ c) >>> (c + r) = D >>> r := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mul_comm D,
    Nat.mul_div_mul_left _ _ (Nat.two_pow_pos c)]

/-- The five-operation shape, for every value `D`, pre-shift `c` and amounts `r1`, `r2`:
`a = v >>> (c+r1)`, `y = a ^^^ ((v ^^^ a) >>> (c+r2))` with `v = D * 2^c` gives three shifts of
`D` whose third amount `c + r1 + r2` is free to choose through `c`. -/
theorem five_op_shape (D c r1 r2 : Nat) :
    ((D * 2 ^ c) >>> (c + r1)) ^^^ (((D * 2 ^ c) ^^^ ((D * 2 ^ c) >>> (c + r1))) >>> (c + r2))
      = (D >>> r1) ^^^ (D >>> r2) ^^^ (D >>> (c + r1 + r2)) := by
  rw [shiftRight_xor', mul_pow_shiftRight D c r1, mul_pow_shiftRight D c r2, ← Nat.shiftRight_add,
    show r1 + (c + r2) = c + r1 + r2 by omega]
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_xor]

/-- Above the word the duplicate reads as a plain shift: `D >>> (w + k) = x >>> k`. -/
theorem dup_shiftRight_high (w x k : Nat) (hx : x < 2 ^ w) :
    (x * (2 ^ w + 1)) >>> (w + k) = x >>> k := by
  have h : x * (2 ^ w + 1) / 2 ^ w = x := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
      Nat.div_eq_of_lt hx, Nat.zero_add]
  rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (x * (2 ^ w + 1)) w, h]

/-- General width `w`: three rotations by `r1`, `r2`, `c + r1 + r2` in five operations. -/
theorem five_op_rot (w x c r1 r2 : Nat) (hx : x < 2 ^ w) (h1 : r1 ≤ w) (h2 : r2 ≤ w)
    (h3 : c + r1 + r2 ≤ w) :
    (((x * (2 ^ w + 1) * 2 ^ c) >>> (c + r1)) ^^^
      (((x * (2 ^ w + 1) * 2 ^ c) ^^^ ((x * (2 ^ w + 1) * 2 ^ c) >>> (c + r1))) >>> (c + r2))) % 2 ^ w
      = ror w x r1 ^^^ ror w x r2 ^^^ ror w x (c + r1 + r2) := by
  rw [five_op_shape, xor_mod_two_pow', xor_mod_two_pow', dup_rotr w x r1 hx h1,
    dup_rotr w x r2 hx h2, dup_rotr w x _ hx h3]
  rfl

/-- General width `w`: two rotations and a plain shift by `k` when `c + r1 + r2 = w + k`. -/
theorem five_op_rot_shr (w x c r1 r2 k : Nat) (hx : x < 2 ^ w) (h1 : r1 ≤ w) (h2 : r2 ≤ w)
    (h3 : c + r1 + r2 = w + k) :
    (((x * (2 ^ w + 1) * 2 ^ c) >>> (c + r1)) ^^^
      (((x * (2 ^ w + 1) * 2 ^ c) ^^^ ((x * (2 ^ w + 1) * 2 ^ c) >>> (c + r1))) >>> (c + r2))) % 2 ^ w
      = ror w x r1 ^^^ ror w x r2 ^^^ (x >>> k) := by
  have hk : x >>> k < 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [five_op_shape, xor_mod_two_pow', xor_mod_two_pow', dup_rotr w x r1 hx h1,
    dup_rotr w x r2 hx h2, h3, dup_shiftRight_high w x k hx, Nat.mod_eq_of_lt hk]
  rfl

/-- Every intermediate of the shape stays below `2^128` when `x < 2^32` and `M < 2^96`. -/
theorem five_op_bounds (x M p q : Nat) (hx : x < 2 ^ 32) (hM : M < 2 ^ 96) :
    x * M < 2 ^ 128 ∧ (x * M) >>> p < 2 ^ 128 ∧ (x * M ^^^ (x * M) >>> p) < 2 ^ 128 ∧
    (x * M ^^^ (x * M) >>> p) >>> q < 2 ^ 128 ∧
    ((x * M) >>> p ^^^ (x * M ^^^ (x * M) >>> p) >>> q) < 2 ^ 128 := by
  have h1 : x * M ≤ (2 ^ 32 - 1) * (2 ^ 96 - 1) :=
    Nat.mul_le_mul (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hM)
  have hv : x * M < 2 ^ 128 := Nat.lt_of_le_of_lt h1 (by decide)
  have ha : (x * M) >>> p < 2 ^ 128 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv
  have hb : (x * M ^^^ (x * M) >>> p) < 2 ^ 128 := Nat.xor_lt_two_pow hv ha
  have hc : (x * M ^^^ (x * M) >>> p) >>> q < 2 ^ 128 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb
  exact ⟨hv, ha, hb, hc, Nat.xor_lt_two_pow ha hc⟩

/-! ## The four SHA-256 functions, five operations each (literals as the program writes them) -/

theorem Sigma0_five (x : Nat) (hx : x < 2 ^ 32) :
    (((x * 549755814016) >>> 9) ^^^
      (((x * 549755814016) ^^^ ((x * 549755814016) >>> 9)) >>> 20)) % 2 ^ 32
      = ror 32 x 2 ^^^ ror 32 x 13 ^^^ ror 32 x 22 := by
  have hM : x * 549755814016 = x * (2 ^ 32 + 1) * 2 ^ 7 := by
    simp only [Nat.mul_assoc, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul]
  rw [hM]; exact five_op_rot 32 x 7 2 13 hx (by decide) (by decide) (by decide)

theorem Sigma1_five (x : Nat) (hx : x < 2 ^ 32) :
    (((x * 1099511628032) >>> 14) ^^^
      (((x * 1099511628032) ^^^ ((x * 1099511628032) >>> 14)) >>> 19)) % 2 ^ 32
      = ror 32 x 6 ^^^ ror 32 x 11 ^^^ ror 32 x 25 := by
  have hM : x * 1099511628032 = x * (2 ^ 32 + 1) * 2 ^ 8 := by
    simp only [Nat.mul_assoc, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul]
  rw [hM]; exact five_op_rot 32 x 8 6 11 hx (by decide) (by decide) (by decide)

theorem sigma0_five (x : Nat) (hx : x < 2 ^ 32) :
    (((x * 4398046512128) >>> 17) ^^^
      (((x * 4398046512128) ^^^ ((x * 4398046512128) >>> 17)) >>> 28)) % 2 ^ 32
      = ror 32 x 7 ^^^ ror 32 x 18 ^^^ (x >>> 3) := by
  have hM : x * 4398046512128 = x * (2 ^ 32 + 1) * 2 ^ 10 := by
    simp only [Nat.mul_assoc, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul]
  rw [hM]; exact five_op_rot_shr 32 x 10 7 18 3 hx (by decide) (by decide) (by decide)

theorem sigma1_five (x : Nat) (hx : x < 2 ^ 32) :
    (((x * 274877907008) >>> 23) ^^^
      (((x * 274877907008) ^^^ ((x * 274877907008) >>> 23)) >>> 25)) % 2 ^ 32
      = ror 32 x 17 ^^^ ror 32 x 19 ^^^ (x >>> 10) := by
  have hM : x * 274877907008 = x * (2 ^ 32 + 1) * 2 ^ 6 := by
    simp only [Nat.mul_assoc, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul]
  rw [hM]; exact five_op_rot_shr 32 x 6 17 19 10 hx (by decide) (by decide) (by decide)

theorem literals_fit : 549755814016 < 2 ^ 96 ∧ 1099511628032 < 2 ^ 96 ∧
    4398046512128 < 2 ^ 96 ∧ 274877907008 < 2 ^ 96 := by decide

/-! ## Tripled word: every three-rotation set (the case r3 < r1 + r2) -/

/-- Below the word, the tripled word `x*(2^w+1) + 2^(2w)*x` reads like the duplicate. -/
theorem trip_low (w x r : Nat) (hr : r ≤ w) :
    ((x * (2 ^ w + 1) + 2 ^ (2 * w) * x) >>> r) % 2 ^ w = ((x * (2 ^ w + 1)) >>> r) % 2 ^ w := by
  have h : 2 ^ (2 * w) * x = (2 ^ (2 * w - r) * x) * 2 ^ r := by
    rw [Nat.mul_comm (2 ^ (2 * w - r)) x, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega),
      Nat.mul_comm (2 ^ (2 * w)) x]
  have h2 : 2 ^ (2 * w - r) * x = 2 ^ w * (2 ^ (w - r) * x) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, show w + (w - r) = 2 * w - r by omega]
  rw [h, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos r), h2, Nat.add_mul_mod_self_left]

/-- Above the word, the tripled word shifted by `w + k` is the duplicate shifted by `k`. -/
theorem trip_high (w x k : Nat) (hx : x < 2 ^ w) :
    (x * (2 ^ w + 1) + 2 ^ (2 * w) * x) >>> (w + k) = (x * (2 ^ w + 1)) >>> k := by
  have h : x * (2 ^ w + 1) + 2 ^ (2 * w) * x = x + x * (2 ^ w + 1) * 2 ^ w := by
    rw [show 2 * w = w + w by omega, Nat.pow_add]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    ac_rfl
  rw [h, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (x + x * (2 ^ w + 1) * 2 ^ w) w,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hx, Nat.zero_add]

/-- Five operations for three rotations when `c + r1 + r2 = w + r3` (tripled word, multiplier
`2^c * (1 + 2^w + 2^(2w))`). With `five_op_rot` this covers every three-rotation set. -/
theorem five_op_rot3 (w x c r1 r2 r3 : Nat) (hx : x < 2 ^ w) (h1 : r1 ≤ w) (h2 : r2 ≤ w)
    (h3 : c + r1 + r2 = w + r3) (h4 : r3 ≤ w) :
    ((((x * (2 ^ w + 1) + 2 ^ (2 * w) * x) * 2 ^ c) >>> (c + r1)) ^^^
      ((((x * (2 ^ w + 1) + 2 ^ (2 * w) * x) * 2 ^ c) ^^^
        (((x * (2 ^ w + 1) + 2 ^ (2 * w) * x) * 2 ^ c) >>> (c + r1))) >>> (c + r2))) % 2 ^ w
      = ror w x r1 ^^^ ror w x r2 ^^^ ror w x r3 := by
  rw [five_op_shape, xor_mod_two_pow', xor_mod_two_pow', trip_low w x r1 h1, trip_low w x r2 h2, h3,
    trip_high w x r3 hx, dup_rotr w x r1 hx h1, dup_rotr w x r2 hx h2, dup_rotr w x r3 hx h4]
  rfl

end SigmaLib.FiveOp

#print axioms SigmaLib.FiveOp.Sigma0_five
#print axioms SigmaLib.FiveOp.sigma1_five
#print axioms SigmaLib.FiveOp.five_op_rot3
