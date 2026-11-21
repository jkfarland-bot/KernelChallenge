module

public import CALib.CTF_Theorems

@[expose] public section


/-! # Seat A1 (r25, 20 Nov 2026): corollaries that make the ledger wording of R-024 to R-026 explicit

Everything above this line is `library/CALib/CTF_Theorems.lean`, byte for byte.  New below:
the two-copy corollaries of `window_general` (R-025), the converse and the all-ones case of `gather`
(the "exactly when" of R-024), and the integer form of `ap_key` (R-026: "any integer progression"). -/
namespace CTF

/-! ## R-025: two copies of the row -/

/-- Two copies, strict step (`s0 = 1`): bits `t ≤ p ≤ 2w - 1 - t` are exact after `t` steps. -/
theorem window_two_copies (R : Bool → Bool → Bool → Bool) (S : Nat → Nat)
    (hS : ∀ W p, 1 ≤ p → (S W).testBit p = R (W.testBit (p - 1)) (W.testBit p) (W.testBit (p + 1)))
    (w : Nat) (hw : 1 ≤ w) (cells : Nat → Nat → Bool)
    (hcells : ∀ t i, i < w →
      cells (t + 1) i = R (cells t ((i + w - 1) % w)) (cells t (i % w)) (cells t ((i + 1) % w)))
    (T : Nat) (hT : ∀ p < 2 * w, T.testBit p = cells 0 (p % w)) :
    ∀ t p, t ≤ p → p + t < 2 * w → (iter S t T).testBit p = cells t (p % w) := by
  intro t p h1 h2
  have := window_general R S 1 (Nat.le_refl 1) hS w hw cells hcells 0 (2 * w) T hT t p (by omega) h2
  exact this

/-- Two copies, step exact only from cell 2 (`s0 = 2`): bits `2t ≤ p ≤ 2w - 1 - t`. -/
theorem window_two_copies_from2 (R : Bool → Bool → Bool → Bool) (S : Nat → Nat)
    (hS : ∀ W p, 2 ≤ p → (S W).testBit p = R (W.testBit (p - 1)) (W.testBit p) (W.testBit (p + 1)))
    (w : Nat) (hw : 1 ≤ w) (cells : Nat → Nat → Bool)
    (hcells : ∀ t i, i < w →
      cells (t + 1) i = R (cells t ((i + w - 1) % w)) (cells t (i % w)) (cells t ((i + 1) % w)))
    (T : Nat) (hT : ∀ p < 2 * w, T.testBit p = cells 0 (p % w)) :
    ∀ t p, 2 * t ≤ p → p + t < 2 * w → (iter S t T).testBit p = cells t (p % w) := by
  intro t p h1 h2
  exact window_general R S 2 (by decide) hS w hw cells hcells 0 (2 * w) T hT t p h1 h2

/-- The doubled row `x + x * 2^w` of a row `x < 2^w` holds cell `p mod w` at every bit `p < 2w`. -/
theorem double_testBit (w x : Nat) (hx : x < 2 ^ w) (p : Nat) (hp : p < 2 * w) :
    (x + x * 2 ^ w).testBit p = x.testBit (p % w) := by
  rw [show x + x * 2 ^ w = 2 ^ w * x + x by rw [Nat.mul_comm, Nat.add_comm],
    Nat.testBit_two_pow_mul_add _ hx]
  by_cases h : p < w
  · rw [if_pos h, Nat.mod_eq_of_lt h]
  · rw [if_neg h]
    have : p % w = p - w := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this]

/-- R-025 for the concrete doubled row: any rule, any width, any strict step; `cells` is the true
cyclic evolution of the row `x`. -/
theorem window_doubled (R : Bool → Bool → Bool → Bool) (S : Nat → Nat)
    (hS : ∀ W p, 1 ≤ p → (S W).testBit p = R (W.testBit (p - 1)) (W.testBit p) (W.testBit (p + 1)))
    (w : Nat) (hw : 1 ≤ w) (x : Nat) (hx : x < 2 ^ w) (cells : Nat → Nat → Bool)
    (h0 : ∀ i, i < w → cells 0 i = x.testBit i)
    (hcells : ∀ t i, i < w →
      cells (t + 1) i = R (cells t ((i + w - 1) % w)) (cells t (i % w)) (cells t ((i + 1) % w))) :
    ∀ t p, t ≤ p → p + t < 2 * w → (iter S t (x + x * 2 ^ w)).testBit p = cells t (p % w) :=
  window_two_copies R S hS w hw cells hcells _
    (fun p hp => by rw [double_testBit w x hx p hp, h0 _ (Nat.mod_lt _ (by omega))])

/-- Tightness (ledger): width 8, row `0b10000011`, Rule 110 with the left neighbour at bit `i - 1`.
The strict step reads a zero below bit 0, so bit 0 of the stepped doubled row is 1, while the true
cell 0 (neighbours: cell 7 = 1, cell 0 = 1, cell 1 = 1) is 0. -/
theorem window_tight :
    let R : Bool → Bool → Bool → Bool := fun l c r => (110 : Nat).testBit (4 * l.toNat + 2 * c.toNat + r.toNat)
    let x : Nat := 0b10000011
    let T : Nat := x + x * 2 ^ 8
    R false (T.testBit 0) (T.testBit 1) = true ∧ R (x.testBit 7) (x.testBit 0) (x.testBit 1) = false := by
  decide

/-! ## R-024: the converse of `gather` and the all-ones word -/

theorem psum_single (p : Nat → Nat) (i : Nat) : ∀ k, i < k →
    psum p (fun x => if x = i then 1 else 0) k = 2 ^ p i := by
  have hz : ∀ k, k ≤ i → psum p (fun x => if x = i then 1 else 0) k = 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [psum]
      rw [ih (by omega), if_neg (by omega)]; simp
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk
    simp only [psum]
    by_cases h : i < k
    · rw [ih h, if_neg (by omega)]; simp
    · have : k = i := by omega
      subst this
      rw [hz k (Nat.le_refl _)]; simp

/-- Converse of `gather`: if one reduction modulo `2^M - 1` reads lane `inv j` at bit `j` for every
0/1 word whose placed sum is below `2^M - 1`, then `inv` is a left inverse of `i ↦ d i mod M` on
the `k` lanes (so the residues are distinct).  With `gather` this is the "exactly when" of R-024. -/
theorem gather_converse (d M : Nat) (hM : 2 ≤ M) (inv : Nat → Nat) (k : Nat)
    (h : ∀ c : Nat → Nat, (∀ i < k, c i < 2) → psum (fun i => d * i % M) c k < 2 ^ M - 1 →
      ∀ j, (pack d c k % (2 ^ M - 1)).testBit j =
        decide (inv j < k ∧ d * inv j % M = j ∧ c (inv j) = 1)) :
    ∀ i < k, inv (d * i % M) = i := by
  intro i hi
  have hr : d * i % M < M := Nat.mod_lt _ (by omega)
  have hps := psum_single (fun i => d * i % M) i k hi
  have hlt : (2 : Nat) ^ (d * i % M) < 2 ^ M - 1 := by
    have h1 : (2 : Nat) ^ (d * i % M) ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (2 : Nat) ^ M = 2 * 2 ^ (M - 1) := by
      rw [show M = (M - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]; simp
    have h3 : (2 : Nat) ≤ 2 ^ (M - 1) := by
      have := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) (show 1 ≤ M - 1 by omega)
      simpa using this
    omega
  have key := h (fun x => if x = i then 1 else 0) (fun x _ => by show (if x = i then 1 else 0) < 2; split <;> decide)
    (by rw [hps]; exact hlt) (d * i % M)
  rw [pack_mod_psum d M hM, hps, Nat.mod_eq_of_lt hlt, Nat.testBit_two_pow_self] at key
  have key' := of_decide_eq_true key.symm
  have h3 := key'.2.2
  by_cases hx : inv (d * i % M) = i
  · exact hx
  · simp [hx] at h3

/-- The all-ones word: when the placed sum is exactly `2^M - 1` the reduction returns 0, so no bit
is read back (the reason the entry keeps one cell at zero). -/
theorem fold_full (d M : Nat) (hM : 2 ≤ M) (c : Nat → Nat) (k : Nat)
    (hfull : psum (fun i => d * i % M) c k = 2 ^ M - 1) : pack d c k % (2 ^ M - 1) = 0 := by
  rw [pack_mod_psum d M hM, hfull, Nat.mod_self]

/-- The ledger's collision example: `d = 4, M = 8`, three lanes of ones fold to 18. -/
theorem collision_example : pack 4 (fun _ => 1) 3 % (2 ^ 8 - 1) = 18 := by decide

/-! ## R-026: the progression identity over the integers -/

/-- `∑_{i<k} f i * q^i` over `Int`. -/
def packZ (q : Int) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => packZ q f k + f k * q ^ k

/-- `ap_key` for every integer first term `a`, step `b` and lane base `c + 1`. -/
theorem ap_key_int (c a b : Int) : ∀ k : Nat,
    c ^ 2 * packZ (c + 1) (fun i => a + b * (i : Int)) k + a * c + b * (c + 1) ^ (k + 1)
      = (c + 1) ^ k * ((a + b * (k : Int)) * c) + b * (c + 1) := by
  intro k
  induction k with
  | zero => simp [packZ, Int.pow_succ]
  | succ k ih =>
    simp only [packZ]
    rw [Int.pow_succ (c + 1) (k + 1)] at *
    rw [Int.pow_succ (c + 1) k] at *
    push_cast
    grind

/-- Any integer progression in `k` lanes of base `q = c + 1 ≠ 1` is one exact division. -/
theorem pack_ap_int (c a b : Int) (hc : c ≠ 0) (k : Nat) :
    packZ (c + 1) (fun i => a + b * (i : Int)) k
      = ((c + 1) ^ k * ((a + b * (k : Int)) * c) + b * (c + 1) - a * c - b * (c + 1) ^ (k + 1)) / c ^ 2 := by
  have key := ap_key_int c a b k
  have hne : c ^ 2 ≠ 0 := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    exact Int.mul_ne_zero hc hc
  rw [show (c + 1) ^ k * ((a + b * (k : Int)) * c) + b * (c + 1) - a * c - b * (c + 1) ^ (k + 1)
      = c ^ 2 * packZ (c + 1) (fun i => a + b * (i : Int)) k by omega]
  rw [Int.mul_ediv_cancel_left _ hne]

end CTF
