module

public import Init

@[expose] public section

/-!
# ArithLib.Seed: an inverse modulo `q ^ n` by one exact division (G1)

Generalizes `seedP` / `seedP_spec` of the polydisc entry (`((pm^2 - 1)^n + 1) / pm` inverts an odd
`pp` modulo `2^(3n)` for odd `n`). The argument needs no base 2, no oddness and no sign condition:

* `seed_exact` (no hypotheses, over `Int`, `m = 0` allowed):
  `m * ((1 - (1 - m * x) ^ n) / m) = 1 - (1 - m * x) ^ n`, i.e. the error `m * y - 1` is exactly
  `-(1 - m * x) ^ n`; so the precision is exactly `n` times that of `x`.
* `seed_mod`: if `q ∣ m * x - 1` then `q ^ n ∣ m * y - 1` (any modulus `q`).
* `seed_sigma`: the brief's form with `e = m x - 1` and `σ = -(-1)^n` (`1` for odd `n`, `-1` for even).
* `seed_neumann`: for `m ≠ 0`, `y = x * (1 + d + ... + d^(n-1))` with `d = 1 - m x` (the truncated
  Neumann series; the division computes it in one primitive operation).
* `seed_nat_odd`, `seed_nat_even`: the `Nat` forms (odd `n` with `m x ≥ 1`; even `n` needs `m x ≥ 2`),
  and `seed_nat_even_cex`: with `m = x = 1`, `q = 2`, `n = 2` the even form fails.
Core Lean only (`import Init`); no Mathlib, no `sorry`.
-/

namespace ArithLib

/-- `q ∣ a → q ^ n ∣ a ^ n` over `Int` (core Lean has no such lemma). -/
theorem int_pow_dvd_pow {q a : Int} (h : q ∣ a) : ∀ n : Nat, q ^ n ∣ a ^ n
  | 0 => by rw [Int.pow_zero, Int.pow_zero]; exact Int.dvd_refl 1
  | n + 1 => by rw [Int.pow_succ, Int.pow_succ]; exact Int.mul_dvd_mul (int_pow_dvd_pow h n) h

/-- `q ∣ a → q ^ n ∣ a ^ n` over `Nat`. -/
theorem nat_pow_dvd_pow {q a : Nat} (h : q ∣ a) : ∀ n : Nat, q ^ n ∣ a ^ n
  | 0 => Nat.dvd_refl _
  | n + 1 => by rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_dvd_mul (nat_pow_dvd_pow h n) h

/-- `m ∣ 1 - (1 - m x)^n`, by `1 - d^(n+1) = (1 - d^n) + m (x d^n)` with `d = 1 - m x`. -/
theorem seed_dvd (m x : Int) : ∀ n : Nat, m ∣ 1 - (1 - m * x) ^ n
  | 0 => ⟨0, by rw [Int.pow_zero, Int.sub_self, Int.mul_zero]⟩
  | n + 1 => by
    have e : 1 - (1 - m * x) ^ (n + 1) = (1 - (1 - m * x) ^ n) + m * (x * (1 - m * x) ^ n) := by
      rw [Int.pow_succ]; generalize (1 - m * x) ^ n = P; grind
    rw [e]; exact Int.dvd_add (seed_dvd m x n) (Int.dvd_mul_right _ _)

/-- **G1, exact form.** No hypotheses: the one division is exact and the error is `-(1 - m x)^n`. -/
theorem seed_exact (m x : Int) (n : Nat) :
    m * ((1 - (1 - m * x) ^ n) / m) = 1 - (1 - m * x) ^ n :=
  Int.mul_ediv_cancel' (seed_dvd m x n)

/-- **G1, modular form.** If `x` inverts `m` modulo `q`, the one-division seed inverts `m` modulo `q ^ n`. -/
theorem seed_mod (m x q : Int) (n : Nat) (h : q ∣ m * x - 1) :
    q ^ n ∣ m * ((1 - (1 - m * x) ^ n) / m) - 1 := by
  rw [seed_exact]
  have hd : q ∣ 1 - m * x := by
    have : 1 - m * x = -(m * x - 1) := by omega
    rw [this]; exact Int.dvd_neg.mpr h
  have hp := int_pow_dvd_pow hd n
  generalize (1 - m * x) ^ n = P at hp ⊢
  rw [show 1 - P - 1 = -P by omega]; exact Int.dvd_neg.mpr hp

/-- `m ∣ (m x - 1)^n - (-1)^n`: `e ≡ -1 (mod m)` for `e = m x - 1`. -/
theorem seed_dvd_alt (m x : Int) : ∀ n : Nat, m ∣ (m * x - 1) ^ n - (-1) ^ n
  | 0 => ⟨0, by rw [Int.pow_zero, Int.pow_zero, Int.sub_self, Int.mul_zero]⟩
  | n + 1 => by
    have e : (m * x - 1) ^ (n + 1) - (-1) ^ (n + 1)
        = (m * x - 1) * ((m * x - 1) ^ n - (-1) ^ n) + m * (x * (-1) ^ n) := by
      rw [Int.pow_succ, Int.pow_succ]
      generalize (m * x - 1) ^ n = P; generalize ((-1 : Int)) ^ n = S; grind
    rw [e]; exact Int.dvd_add (Int.dvd_trans (seed_dvd_alt m x n) (Int.dvd_mul_left _ _)) (Int.dvd_mul_right _ _)

/-- `(-1)^n` by parity. -/
theorem neg_one_pow_parity : ∀ n : Nat, (-1 : Int) ^ n = if n % 2 = 0 then 1 else -1
  | 0 => rfl
  | n + 1 => by
    rw [Int.pow_succ, neg_one_pow_parity n]
    by_cases h : n % 2 = 0
    · rw [if_pos h, if_neg (by omega)]; rfl
    · rw [if_neg h, if_pos (by omega)]; rfl

/-- **G1, the brief's sign form.** With `e = m x - 1` and `σ = -(-1)^n` (`1` for odd `n`, `-1` for even
`n`): `m ∣ e^n + σ`, and `m * ((e^n + σ) / m) ≡ σ (mod q^n)` whenever `q ∣ e`. -/
theorem seed_sigma (m x q : Int) (n : Nat) (h : q ∣ m * x - 1) :
    m ∣ (m * x - 1) ^ n + -(-1) ^ n ∧
    q ^ n ∣ m * (((m * x - 1) ^ n + -(-1) ^ n) / m) - -(-1) ^ n := by
  have hd : m ∣ (m * x - 1) ^ n + -(-1) ^ n := by
    rw [← Int.sub_eq_add_neg]; exact seed_dvd_alt m x n
  refine ⟨hd, ?_⟩
  rw [Int.mul_ediv_cancel' hd, Int.add_sub_cancel]
  exact int_pow_dvd_pow h n

/-- `σ` written as in the brief. -/
theorem sigma_eq (n : Nat) : -(-1 : Int) ^ n = if n % 2 = 1 then 1 else -1 := by
  rw [neg_one_pow_parity]
  by_cases h : n % 2 = 0
  · rw [if_pos h, if_neg (by omega)] <;> decide
  · rw [if_neg h, if_pos (by omega)] <;> decide

/-- `1 + d + ... + d^(n-1)`. -/
def geomSum (d : Int) : Nat → Int
  | 0 => 0
  | n + 1 => geomSum d n + d ^ n

theorem one_sub_pow (d : Int) : ∀ n : Nat, 1 - d ^ n = (1 - d) * geomSum d n
  | 0 => by rw [Int.pow_zero, Int.sub_self, geomSum, Int.mul_zero]
  | n + 1 => by
    rw [geomSum, Int.mul_add, ← one_sub_pow d n, Int.pow_succ]
    generalize d ^ n = P; grind

/-- **G1, closed form.** For `m ≠ 0` the seed is the truncated Neumann series `x * Σ_{i<n} (1 - m x)^i`
of `m⁻¹ = x / (1 - (1 - m x))`. -/
theorem seed_neumann (m x : Int) (n : Nat) (hm : m ≠ 0) :
    (1 - (1 - m * x) ^ n) / m = x * geomSum (1 - m * x) n := by
  rw [one_sub_pow, show 1 - (1 - m * x) = m * x by omega, Int.mul_assoc]
  exact Int.mul_ediv_cancel_left _ hm

/-- Cast of a truncated subtraction `m x - 1` when `m x ≥ 1`. -/
theorem cast_mx (m x : Nat) (h : 1 ≤ m * x) : ((m * x - 1 : Nat) : Int) = (m : Int) * x - 1 := by
  rw [Int.ofNat_sub h, Int.natCast_mul]; rfl

theorem one_le_pow' (a : Nat) (ha : 1 ≤ a) : ∀ n : Nat, 1 ≤ a ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by rw [Nat.pow_succ]; exact Nat.mul_le_mul (one_le_pow' a ha n) ha

/-- **G1 over `Nat`, odd `n`.** `m ∣ (m x - 1)^n + 1` and `m * (((m x - 1)^n + 1) / m) ≡ 1 (mod q^n)`. -/
theorem seed_nat_odd (m x q n : Nat) (hn : n % 2 = 1) (hmx : 1 ≤ m * x) (hq : q ∣ m * x - 1) :
    m ∣ (m * x - 1) ^ n + 1 ∧ m * (((m * x - 1) ^ n + 1) / m) % q ^ n = 1 % q ^ n := by
  have hI := seed_dvd_alt (m : Int) (x : Int) n
  rw [neg_one_pow_parity, if_neg (by omega), ← cast_mx m x hmx] at hI
  have hd : m ∣ (m * x - 1) ^ n + 1 := by
    rw [← Int.natCast_dvd_natCast]; push_cast; rw [← Int.sub_neg]; exact hI
  refine ⟨hd, ?_⟩
  rw [Nat.mul_div_cancel' hd]
  obtain ⟨c, hc⟩ := nat_pow_dvd_pow hq n
  rw [hc, Nat.mul_add_mod]

/-- **G1 over `Nat`, even `n`** (the negative inverse): needs `m x ≥ 2`, see `seed_nat_even_cex`. -/
theorem seed_nat_even (m x q n : Nat) (hn : n % 2 = 0) (hmx : 2 ≤ m * x) (hq : q ∣ m * x - 1) :
    m ∣ (m * x - 1) ^ n - 1 ∧ (m * (((m * x - 1) ^ n - 1) / m) + 1) % q ^ n = 0 := by
  have hI := seed_dvd_alt (m : Int) (x : Int) n
  rw [neg_one_pow_parity, if_pos hn, ← cast_mx m x (by omega)] at hI
  have hpos : 1 ≤ (m * x - 1) ^ n := one_le_pow' _ (by omega) n
  have hd : m ∣ (m * x - 1) ^ n - 1 := by
    rw [← Int.natCast_dvd_natCast, Int.ofNat_sub hpos, Int.natCast_pow]; exact hI
  refine ⟨hd, ?_⟩
  rw [Nat.mul_div_cancel' hd, Nat.sub_add_cancel hpos]
  obtain ⟨c, hc⟩ := nat_pow_dvd_pow hq n
  rw [hc, Nat.mul_mod_right]

/-- The even `Nat` form fails at `m = x = 1`, `q = 2`, `n = 2` (`(m x - 1)^n - 1` truncates to `0`). -/
theorem seed_nat_even_cex :
    ¬ ((1 * (((1 * 1 - 1) ^ 2 - 1) / 1) + 1) % 2 ^ 2 = 0) := by decide

end ArithLib
