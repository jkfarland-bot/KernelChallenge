module

public import Init

@[expose] public section

/-!
# CT-F (r4b): theorems behind the ca-rule110 entry, stated for every width, lane size and rule

Core Lean only (no imports).  Lemmas marked `(entry)` are copied unchanged from the team's
`entry_ca-rule110_Submission.lean` (namespace `Submission`); everything else is new.

1. Lane packing (Q3a): any arithmetic progression `a + b*i` in lanes of `d` bits is one division,
   `pack_ap_eq`; the geometric series `pack_one_eq` is the entry's `G`.
2. Gathering by one `mod (2^M - 1)` (Q3b): `gather` for an arbitrary lane size `d`, modulus `M`
   and any position map with a left inverse (no coprimality needed); `entry_inv` is the entry's
   instance `d = 65, M = 256, inv j = 193 j mod 256`.
3. Cellular automata on `Nat` rows (Q3c): `BE.eval_testBit` proves every pure bitwise program
   (shifts, and, or, xor, width-mask complement) correct on cells `lr ≤ p < w - rr` for every
   width; `testBit_add_of_carry` is the carry-chain principle behind the `add`/`sub` programs;
   `window_general` is the two-copy window theorem for any local step, any rule, any width.
-/
namespace CTF

/-! ## 1. Lane packing -/

/-- (entry) `∑_{i<k} f i * 2^(d*i)`. -/
def pack (d : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => pack d f k + f k * 2 ^ (d * k)

/-- `∑_{i<k} f i * q^i`, the same sum with the lane base `q` abstracted. -/
def packq (q : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => packq q f k + f k * q ^ k

theorem pack_eq_packq (d : Nat) (f : Nat → Nat) (k : Nat) : pack d f k = packq (2 ^ d) f k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pack, packq]; rw [ih, Nat.pow_mul]

/-- (entry) -/
theorem pack_one_key (d k : Nat) : pack d (fun _ => 1) k * (2 ^ d - 1) + 1 = 2 ^ (d * k) := by
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ d = c + 1 := ⟨2 ^ d - 1, by have := Nat.one_le_two_pow (n := d); omega⟩
  rw [hc, Nat.add_sub_cancel, Nat.pow_mul, hc]
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    simp only [pack]
    rw [Nat.pow_mul, hc, Nat.pow_succ]
    grind

/-- (entry) the all-ones lane constant `G` is a geometric series. -/
theorem pack_one_eq (d k : Nat) (hd : 1 ≤ d) :
    pack d (fun _ => 1) k = (2 ^ (d * k) - 1) / (2 ^ d - 1) := by
  have h2 : 2 ≤ 2 ^ d := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hd)
  have := pack_one_key d k
  rw [← this, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

/-- Key identity for an arithmetic progression in lane base `c + 1` (all terms nonnegative). -/
theorem ap_key (c a b : Nat) : ∀ k,
    c ^ 2 * packq (c + 1) (fun i => a + b * i) k + a * c + b * (c + 1) ^ (k + 1)
      = (c + 1) ^ k * ((a + b * k) * c) + b * (c + 1) := by
  intro k
  induction k with
  | zero => simp [packq]
  | succ k ih =>
    simp only [packq]
    rw [Nat.pow_succ (c + 1) (k + 1)] at *
    rw [Nat.pow_succ (c + 1) k] at *
    grind

/-- Q3(a): an arithmetic progression `a + b*i` in `k` lanes of `d` bits is one division. -/
theorem pack_ap_eq (d k a b : Nat) (hd : 1 ≤ d) :
    pack d (fun i => a + b * i) k =
      (2 ^ (d * k) * ((a + b * k) * (2 ^ d - 1)) + b * 2 ^ d - a * (2 ^ d - 1)
        - b * 2 ^ (d * (k + 1))) / (2 ^ d - 1) ^ 2 := by
  have h2 : 2 ≤ 2 ^ d := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hd)
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ d = c + 1 := ⟨2 ^ d - 1, by omega⟩
  have hc1 : 1 ≤ c := by omega
  rw [pack_eq_packq, hc, Nat.add_sub_cancel, Nat.pow_mul, Nat.pow_mul, hc]
  have key := ap_key c a b k
  have hpos : 0 < c ^ 2 := Nat.pow_pos hc1
  rw [show (c + 1) ^ k * ((a + b * k) * c) + b * (c + 1) - a * c - b * (c + 1) ^ (k + 1)
      = c ^ 2 * packq (c + 1) (fun i => a + b * i) k by omega]
  rw [Nat.mul_div_cancel_left _ hpos]

/-! ## 2. Gathering bits by one reduction modulo `2^M - 1` -/

/-- `∑_{i<k} c i * 2^(p i)`: the bit (or small value) `c i` placed at position `p i`. -/
def psum (p c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => psum p c k + c k * 2 ^ (p k)

/-- (entry) -/
theorem add_eq_or_of_and (a b : Nat) (h : a &&& b = 0) : a + b = a ||| b := by
  have ha : a < 2 ^ (a + b) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : b < 2 ^ (a + b) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  have hx : (BitVec.ofNat (a + b) a &&& BitVec.ofNat (a + b) b) = 0#(a + b) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb, h]; rfl
  have e := BitVec.toNat_add_of_and_eq_zero hx
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hx, BitVec.toNat_or, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
  omega

/-- Bits placed at positions with a left inverse `inv` never collide or carry: bit `j` of the sum
is the bit that was sent to `j`, if any. -/
theorem testBit_psum (p c inv : Nat → Nat) : ∀ (k : Nat), (∀ i < k, c i < 2) →
    (∀ i < k, inv (p i) = i) →
    ∀ j, (psum p c k).testBit j = decide (inv j < k ∧ p (inv j) = j ∧ c (inv j) = 1) := by
  intro k
  induction k with
  | zero => intro _ _ j; simp [psum]
  | succ k ih =>
    intro hc hinv j
    have ih' := ih (fun i hi => hc i (by omega)) (fun i hi => hinv i (by omega))
    have hck : c k < 2 := hc k (by omega)
    have hk : inv (p k) = k := hinv k (by omega)
    simp only [psum]
    rcases Nat.lt_or_ge (c k) 1 with h0 | h1
    · have e : c k = 0 := by omega
      rw [e, Nat.zero_mul, Nat.add_zero, ih' j]
      by_cases hj : inv j = k
      · simp [hj, e]
      · rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
    · have e : c k = 1 := by omega
      rw [e, Nat.one_mul]
      have hbit : (psum p c k).testBit (p k) = false := by
        rw [ih' (p k), hk]; simp
      have hand : psum p c k &&& 2 ^ p k = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hi : p k = i
        · subst hi; rw [hbit]; simp
        · simp [hi]
      rw [add_eq_or_of_and _ _ hand, Nat.testBit_or, Nat.testBit_two_pow, ih' j]
      by_cases hj : p k = j
      · have hjk : inv j = k := by rw [← hj, hk]
        simp [hj, hjk, e]
      · simp only [hj, decide_false, Bool.or_false]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, h2, h3⟩
          rcases Nat.lt_or_ge (inv j) k with h | h
          · exact h
          · exfalso
            have : inv j = k := by omega
            rw [this] at h2; exact hj h2

/-- Reduction of a lane sum modulo `2^M - 1` folds every lane to position `d*i mod M`
(the entry's `pack_mod_rep` for every `M ≥ 2`). -/
theorem pack_mod_psum (d M : Nat) (hM : 2 ≤ M) (c : Nat → Nat) (k : Nat) :
    pack d c k % (2 ^ M - 1) = psum (fun i => d * i % M) c k % (2 ^ M - 1) := by
  have h4 : 4 ≤ 2 ^ M := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hM)
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ M = 1 + m := ⟨2 ^ M - 1, by omega⟩
  have hm' : 2 ^ M - 1 = m := by omega
  have e1 : 2 ^ M % m = 1 := by rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have ep : ∀ a, 2 ^ a % m = 2 ^ (a % M) % m := by
    intro a
    conv => lhs; rw [← Nat.div_add_mod a M, Nat.pow_add, Nat.pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, e1, Nat.one_pow, Nat.mod_eq_of_lt (show 1 < m by omega),
      Nat.one_mul, Nat.mod_mod]
  rw [hm']
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pack, psum]
    rw [Nat.add_mod, ih, Nat.mul_mod (c k), ep, ← Nat.mul_mod, ← Nat.add_mod]

/-- Q3(b): one `mod (2^M - 1)` gathers lane `i` to bit `d*i mod M` whenever the position map has a
left inverse on the lanes (so no two lanes land on the same bit) and the gathered word is below
`2^M - 1`.  No coprimality or lane-width bound beyond `c i < 2` is needed. -/
theorem gather (d M : Nat) (hM : 2 ≤ M) (c inv : Nat → Nat) (k : Nat)
    (hc : ∀ i < k, c i < 2) (hinv : ∀ i < k, inv (d * i % M) = i)
    (hlt : psum (fun i => d * i % M) c k < 2 ^ M - 1) (j : Nat) :
    (pack d c k % (2 ^ M - 1)).testBit j =
      decide (inv j < k ∧ d * inv j % M = j ∧ c (inv j) = 1) := by
  rw [pack_mod_psum d M hM c k, Nat.mod_eq_of_lt hlt]
  exact testBit_psum (fun i => d * i % M) c inv k hc hinv j

set_option maxRecDepth 100000 in
/-- The entry's instance: 65-bit lanes, 256 lanes, modulus `2^256 - 1`; `193 = 65⁻¹ mod 256`. -/
theorem entry_inv : ∀ i < 256, 193 * (65 * i % 256) % 256 = i := by decide

/-! ## 3. Elementary cellular automata on `Nat` rows -/

/-- Pure bitwise step programs: shifts by literals, and, or, xor, and complement within the
width mask `2^w - 1`. -/
inductive BE where
  | var : BE
  | shl : BE → Nat → BE
  | shr : BE → Nat → BE
  | not : BE → BE
  | and : BE → BE → BE
  | or : BE → BE → BE
  | xor : BE → BE → BE

namespace BE

def eval (w : Nat) : BE → Nat → Nat
  | var, W => W
  | shl e k, W => eval w e W <<< k
  | shr e k, W => eval w e W >>> k
  | not e, W => eval w e W ^^^ (2 ^ w - 1)
  | and a b, W => eval w a W &&& eval w b W
  | or a b, W => eval w a W ||| eval w b W
  | xor a b, W => eval w a W ^^^ eval w b W

/-- How far below the cell the program reads. -/
def lr : BE → Nat
  | var => 0
  | shl e k => lr e + k
  | shr e k => lr e - k
  | not e => lr e
  | and a b => max (lr a) (lr b)
  | or a b => max (lr a) (lr b)
  | xor a b => max (lr a) (lr b)

/-- How far above the cell the program reads. -/
def rr : BE → Nat
  | var => 0
  | shl e k => rr e - k
  | shr e k => rr e + k
  | not e => rr e
  | and a b => max (rr a) (rr b)
  | or a b => max (rr a) (rr b)
  | xor a b => max (rr a) (rr b)

/-- The intended bit `p` of the result as a Boolean function of the row's bits `f`. -/
def den : BE → (Nat → Bool) → Nat → Bool
  | var, f, p => f p
  | shl e k, f, p => den e f (p - k)
  | shr e k, f, p => den e f (p + k)
  | not e, f, p => !den e f p
  | and a b, f, p => den a f p && den b f p
  | or a b, f, p => den a f p || den b f p
  | xor a b, f, p => den a f p ^^ den b f p

/-- Every pure bitwise program computes its Boolean denotation on every cell `lr e ≤ p < w - rr e`
of every row of every width `w`: the denotation only reads cells `p - lr e .. p + rr e`. -/
theorem eval_testBit (w : Nat) (e : BE) : ∀ (W p : Nat), lr e ≤ p → p + rr e < w →
    (eval w e W).testBit p = den e (fun i => W.testBit i) p := by
  induction e with
  | var => intro W p _ _; rfl
  | shl e k ih =>
    intro W p h1 h2
    simp only [eval, lr, rr, den] at h1 h2 ⊢
    rw [Nat.testBit_shiftLeft, ih W (p - k) (by omega) (by omega)]
    simp [show p ≥ k by omega]
  | shr e k ih =>
    intro W p h1 h2
    simp only [eval, lr, rr, den] at h1 h2 ⊢
    have := ih W (p + k) (by omega) (by omega)
    rw [Nat.testBit_shiftRight, Nat.add_comm k p, this]
  | not e ih =>
    intro W p h1 h2
    simp only [eval, lr, rr, den] at h1 h2 ⊢
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ih W p h1 h2]
    simp [show p < w by omega]
  | and a b iha ihb =>
    intro W p h1 h2
    simp only [eval, lr, rr, den] at h1 h2 ⊢
    have := Nat.le_max_left (lr a) (lr b); have := Nat.le_max_right (lr a) (lr b)
    have := Nat.le_max_left (rr a) (rr b); have := Nat.le_max_right (rr a) (rr b)
    rw [Nat.testBit_and, iha W p (by omega) (by omega), ihb W p (by omega) (by omega)]
  | or a b iha ihb =>
    intro W p h1 h2
    simp only [eval, lr, rr, den] at h1 h2 ⊢
    have := Nat.le_max_left (lr a) (lr b); have := Nat.le_max_right (lr a) (lr b)
    have := Nat.le_max_left (rr a) (rr b); have := Nat.le_max_right (rr a) (rr b)
    rw [Nat.testBit_or, iha W p (by omega) (by omega), ihb W p (by omega) (by omega)]
  | xor a b iha ihb =>
    intro W p h1 h2
    simp only [eval, lr, rr, den] at h1 h2 ⊢
    have := Nat.le_max_left (lr a) (lr b); have := Nat.le_max_right (lr a) (lr b)
    have := Nat.le_max_left (rr a) (rr b); have := Nat.le_max_right (rr a) (rr b)
    rw [Nat.testBit_xor, iha W p (by omega) (by omega), ihb W p (by omega) (by omega)]

end BE

/-- Sample instance from the table: rule 90 (`l xor r`) in 3 operations, every width, cells
`1 ≤ p ≤ w - 2`. -/
theorem rule90_prog (w W p : Nat) (h1 : 1 ≤ p) (h2 : p + 1 < w) :
    ((W <<< 1) ^^^ (W >>> 1)).testBit p = (W.testBit (p - 1) ^^ W.testBit (p + 1)) := by
  have hl : BE.lr (BE.xor (BE.shl BE.var 1) (BE.shr BE.var 1)) = 1 := by decide
  have hr : BE.rr (BE.xor (BE.shl BE.var 1) (BE.shr BE.var 1)) = 1 := by decide
  exact BE.eval_testBit w (BE.xor (BE.shl BE.var 1) (BE.shr BE.var 1)) W p (by omega) (by omega)

/-- `atLeastTwo` is the carry function. -/
theorem atLeastTwo_eq (a b c : Bool) :
    Bool.atLeastTwo a b c = ((a && b) || ((a ^^ b) && c)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Carry-chain principle: if a candidate carry word `C` agrees with the true carry at position `s`
and satisfies the carry recurrence from `s` on, then from `s` on the sum is `a xor b xor C`.
With `s = 0` the first hypothesis is `C.testBit 0 = false`.  This is the principle behind every
`add`/`sub` step program (sub via `x - y = z ↔ z + y = x`): when the recurrence has a local
solution `C`, the arithmetic operation is a local bitwise operation. -/
theorem testBit_add_of_carry (a b C s : Nat)
    (hs : C.testBit s = decide (2 ^ s ≤ a % 2 ^ s + b % 2 ^ s))
    (hC : ∀ i, s ≤ i → C.testBit (i + 1) =
      ((a.testBit i && b.testBit i) || ((a.testBit i ^^ b.testBit i) && C.testBit i))) :
    ∀ i, s ≤ i → (a + b).testBit i = (a.testBit i ^^ (b.testBit i ^^ C.testBit i)) := by
  have hn : a + b < 2 ^ (a + b + 1) :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  generalize hN : a + b + 1 = n at hn
  have ha : a < 2 ^ n := by omega
  have hb : b < 2 ^ n := by omega
  have hx : (BitVec.ofNat n a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  have hy : (BitVec.ofNat n b).toNat = b := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hxy : (BitVec.ofNat n a + BitVec.ofNat n b).toNat = a + b := by
    rw [BitVec.toNat_add, hx, hy, Nat.mod_eq_of_lt hn]
  have gx : ∀ i, (BitVec.ofNat n a).getLsbD i = a.testBit i := by
    intro i; rw [BitVec.getLsbD_ofNat]
    by_cases hin : i < n
    · simp [hin]
    · have : a.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hin, this]
  have gy : ∀ i, (BitVec.ofNat n b).getLsbD i = b.testBit i := by
    intro i; rw [BitVec.getLsbD_ofNat]
    by_cases hin : i < n
    · simp [hin]
    · have : b.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hin, this]
  have hcar : ∀ i, s ≤ i → BitVec.carry i (BitVec.ofNat n a) (BitVec.ofNat n b) false = C.testBit i := by
    intro i
    induction i with
    | zero =>
      intro hi
      have : s = 0 := by omega
      subst this
      rw [hs]; simp [BitVec.carry, hx, hy]
    | succ i ih =>
      intro hi
      rcases Nat.lt_or_ge i s with h | h
      · have : s = i + 1 := by omega
        subst this
        rw [hs]; simp [BitVec.carry, hx, hy]
      · rw [BitVec.carry_succ, gx, gy, ih h, hC i h, atLeastTwo_eq]
  intro i hi
  rcases Nat.lt_or_ge i n with hin | hin
  · have e : (a + b).testBit i = (BitVec.ofNat n a + BitVec.ofNat n b).getLsbD i := by
      show _ = (BitVec.ofNat n a + BitVec.ofNat n b).toNat.testBit i
      rw [hxy]
    rw [e, BitVec.getLsbD_add hin, hcar i hi, gx, gy]
  · have hpow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hin
    have h1 : (a + b).testBit i = false := Nat.testBit_lt_two_pow (by omega)
    have h2 : a.testBit i = false := Nat.testBit_lt_two_pow (by omega)
    have h3 : b.testBit i = false := Nat.testBit_lt_two_pow (by omega)
    have h4 : C.testBit i = false := by
      rw [← hcar i hi]
      simp only [BitVec.carry, hx, hy, Bool.toNat_false, Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    rw [h1, h2, h3, h4]; rfl

/-- `t` steps of a step function. -/
def iter (S : Nat → Nat) : Nat → Nat → Nat
  | 0, T => T
  | t + 1, T => iter S t (S T)

theorem iter_succ' (S : Nat → Nat) (t : Nat) : ∀ T, iter S (t + 1) T = S (iter S t T) := by
  induction t with
  | zero => intro T; rfl
  | succ t ih => intro T; show iter S (t + 1) (S T) = _; rw [ih]; rfl

/-- Two-copy window theorem, for any rule `R`, any width `w ≥ 1`, any step `S` that is exact on
cells `p ≥ s0` (so `s0 = 1` for a strict program, `s0 = 2` for a program exact from cell 2) and
any layout `T` whose bits `p < N` hold cell `(p + o) mod w` (two copies: `N = 2w`).  After `t`
steps bit `p` is exact for `s0 * t ≤ p` and `p + t < N`; with two copies and `s0 = 1` that is
`t ≤ p ≤ 2w - 1 - t`, as the entry's window uses. -/
theorem window_general (R : Bool → Bool → Bool → Bool) (S : Nat → Nat) (s0 : Nat) (hs0 : 1 ≤ s0)
    (hS : ∀ W p, s0 ≤ p → (S W).testBit p = R (W.testBit (p - 1)) (W.testBit p) (W.testBit (p + 1)))
    (w : Nat) (hw : 1 ≤ w) (cells : Nat → Nat → Bool)
    (hcells : ∀ t i, i < w →
      cells (t + 1) i = R (cells t ((i + w - 1) % w)) (cells t (i % w)) (cells t ((i + 1) % w)))
    (o N T : Nat) (hT : ∀ p < N, T.testBit p = cells 0 ((p + o) % w)) :
    ∀ t p, s0 * t ≤ p → p + t < N → (iter S t T).testBit p = cells t ((p + o) % w) := by
  intro t
  induction t with
  | zero => intro p _ hp; exact hT p (by omega)
  | succ t ih =>
    intro p h1 h2
    have h1' : s0 * t + s0 ≤ p := by rw [← Nat.mul_succ]; exact h1
    have hp : s0 ≤ p := by omega
    have e1 : ((p + o) % w + w - 1) % w = (p - 1 + o) % w := by
      rw [show (p + o) % w + w - 1 = (p + o) % w + (w - 1) by omega, Nat.add_mod, Nat.mod_mod,
        ← Nat.add_mod, show p + o + (w - 1) = (p - 1 + o) + w by omega, Nat.add_mod_right]
    have e2 : (p + o) % w % w = (p + o) % w := Nat.mod_mod _ _
    have e3 : ((p + o) % w + 1) % w = (p + 1 + o) % w := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show p + o + 1 = p + 1 + o by omega]
    rw [iter_succ', hS _ p hp, ih p (by omega) (by omega), ih (p + 1) (by omega) (by omega),
      ih (p - 1) (by omega) (by omega), hcells t _ (Nat.mod_lt _ (by omega)), e1, e2, e3]

/-! ### Instances from the search table -/

/-- Rule 226 (left-moving traffic) in three operations, found by the search: with `h = W >>> 1`,
`h + (W &&& h)` has the local carry word `W &&& (W <<< 1)` (bit `i` is `W_{i-1} && W_i`), so the
addition is a bitwise operation on every bit (an instance of `testBit_add_of_carry` with `s = 0`). -/
theorem rule226_carry (W : Nat) :
    W >>> 1 + (W &&& W >>> 1) = (W >>> 1 ^^^ (W &&& W >>> 1)) ^^^ (W &&& W <<< 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_xor, Bool.xor_assoc]
  apply testBit_add_of_carry (W >>> 1) (W &&& W >>> 1) (W &&& W <<< 1) 0 _ _ i (Nat.zero_le _)
  · simp [Nat.mod_one]
  · intro i _
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    cases hu : W.testBit (i + 1) <;> cases hv : W.testBit i <;>
      simp [hu, hv, show 1 + i = i + 1 by omega, show i + 1 - 1 = i by omega,
        show 1 ≤ i + 1 by omega]

/-- Rule 226 on every interior cell of every width: `(not c and r) or (l and c)`. -/
theorem rule226_prog (W p : Nat) (hp : 1 ≤ p) :
    (W >>> 1 + (W &&& W >>> 1)).testBit p =
      ((!W.testBit p && W.testBit (p + 1)) || (W.testBit (p - 1) && W.testBit p)) := by
  rw [rule226_carry]
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  rw [show 1 + p = p + 1 by omega, decide_eq_true hp, Bool.true_and]
  cases W.testBit (p - 1) <;> cases W.testBit p <;> cases W.testBit (p + 1) <;> rfl

/-- Multiplication by 3 is `x ||| (x <<< 1)` when `x` has no two adjacent set bits: one operation
for shift-and-or.  Rule 116's 4-operation extended program `3 * (W ^^^ (W &&& W >>> 1))` is an
instance (its argument is `W &&& not (W >>> 1)`, which never has adjacent ones). -/
theorem three_mul_of_no_adjacent (x : Nat) (h : x &&& x <<< 1 = 0) : 3 * x = x ||| x <<< 1 := by
  rw [← add_eq_or_of_and _ _ h, Nat.shiftLeft_eq, Nat.pow_one]
  omega

theorem no_adjacent_rule116 (W : Nat) :
    (W ^^^ (W &&& W >>> 1)) &&& (W ^^^ (W &&& W >>> 1)) <<< 1 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.zero_testBit]
  by_cases hi : 1 ≤ i
  · rw [show 1 + (i - 1) = i by omega, decide_eq_true hi, Bool.true_and]
    cases W.testBit (i - 1) <;> cases W.testBit i <;> cases W.testBit (1 + i) <;> rfl
  · simp [hi]

end CTF
