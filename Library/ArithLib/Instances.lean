module

public import ArithLib.Seed
public import ArithLib.Lambert

@[expose] public section

/-!
# ArithLib.Instances: the entries' one-division lemmas as corollaries of G1 and G2

* `seedP_spec`: the polydisc statement, verbatim, for `seedP` copied verbatim (from `seed_nat_odd`);
  `seed8_spec`: the same seed with `x = pm % 8` in place of `x = pm` (half the operand size).
* `enc_key`: the mertens identity, with the entry's `enc a (fun _ => True) m` (a Mathlib `Finset`
  sum) restated in core Lean as `encT a m = Σ_{i<m} 2^(a i)` (from `per_seq`, base `2^a`, period 1).
* `testBit_topdiv`: the mertens statement, verbatim (from `per_seq` in base 2, period `a`, the
  divisor-sequence lemmas and the offset numerator `offset_div`, then `digitN`).
* `fast_identity`, `fast_quot`: the one-division identity of primecount's `fast` (Part 2).
-/

namespace ArithLib.Instances
open ArithLib

/-! ## G1: `seedP` of the polydisc entry -/

theorem p_land (a b : Nat) : Nat.land a b = a &&& b := rfl

theorem shl_one (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  rw [show Nat.shiftLeft 1 k = 1 <<< k from rfl, Nat.one_shiftLeft]

/-- Copied verbatim from `/mnt/user-data/outputs/upload_30oct/polydisc_Submission.lean`, line 900. -/
noncomputable def seedP (pp n : Nat) : Nat :=
  let mk := Nat.sub (Nat.shiftLeft 1 (Nat.mul 3 n)) 1
  let pm := Nat.land pp mk
  Nat.land (Nat.div (Nat.add (Nat.pow (Nat.sub (Nat.mul pm pm) 1) n) 1) pm) mk

theorem odd_sq_mod8 (r : Nat) (h : r % 2 = 1) : r * r % 8 = 1 := by
  have key : ∀ t, t < 8 → t % 2 = 1 → t * t % 8 = 1 := by decide
  rw [Nat.mul_mod]
  exact key (r % 8) (Nat.mod_lt _ (by decide)) (by rw [Nat.mod_mod_of_dvd r (by decide : 2 ∣ 8)]; exact h)

theorem odd_mul_mod8 (r : Nat) (h : r % 2 = 1) : r * (r % 8) % 8 = 1 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; exact odd_sq_mod8 r h

theorem mod_one_to_dvd (a M : Nat) (h : a % M = 1) : (M : Int) ∣ (a : Int) - 1 := by
  have h1 := Nat.div_add_mod a M
  rw [h] at h1
  refine ⟨((a / M : Nat) : Int), ?_⟩
  have e : ((M * (a / M) + 1 : Nat) : Int) = (a : Int) := by rw [h1]
  rw [Int.natCast_add, Int.natCast_mul] at e
  omega

theorem two_pow_mod_odd (pp k : Nat) (hk : 1 ≤ k) (hodd : pp % 2 = 1) : pp % 2 ^ k % 2 = 1 := by
  have h2 : 2 ∣ 2 ^ k := ⟨2 ^ (k - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
  rw [Nat.mod_mod_of_dvd pp h2]; exact hodd

/-- **Instance of G1** (`seed_nat_odd` with `m = x = pp mod 2^(3n)`, `q = 8`): the polydisc statement. -/
theorem seedP_spec (pp n : Nat) (hodd : pp % 2 = 1) (hn : n % 2 = 1) :
    seedP pp n < 2 ^ (3 * n) ∧ ((2 ^ (3 * n) : Nat) : Int) ∣ (pp : Int) * seedP pp n - 1 := by
  have hland : ∀ x, Nat.land x (Nat.sub (Nat.shiftLeft 1 (Nat.mul 3 n)) 1) = x % 2 ^ (3 * n) := by
    intro x; rw [shl_one, p_land]; exact Nat.and_two_pow_sub_one_eq_mod x (3 * n)
  simp only [seedP, hland]
  have hpm := two_pow_mod_odd pp (3 * n) (by omega) hodd
  generalize hP : pp % 2 ^ (3 * n) = pm at hpm
  have hsq := odd_sq_mod8 pm hpm
  obtain ⟨_, hmod⟩ := seed_nat_odd pm pm 8 n hn (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  rw [show (8 : Nat) ^ n = 2 ^ (3 * n) by rw [Nat.pow_mul]] at hmod
  have hM : 2 ≤ 2 ^ (3 * n) := by
    have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show 1 ≤ 3 * n by omega); rwa [Nat.pow_one] at this
  show ((pm * pm - 1) ^ n + 1) / pm % 2 ^ (3 * n) < 2 ^ (3 * n) ∧
    ((2 ^ (3 * n) : Nat) : Int) ∣ (pp : Int) * ((((pm * pm - 1) ^ n + 1) / pm % 2 ^ (3 * n) : Nat) : Int) - 1
  generalize ((pm * pm - 1) ^ n + 1) / pm = y at hmod ⊢
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  rw [← Int.natCast_mul]
  apply mod_one_to_dvd
  rw [Nat.mul_mod, Nat.mod_mod, hP, Nat.mul_mod pm (y % 2 ^ (3 * n)), Nat.mod_mod, ← Nat.mul_mod, hmod,
    Nat.mod_eq_of_lt (by omega)]

/-- The seed with `x = pm % 8` (any inverse of `pm` modulo 8 works): `e` has `3n + 3` bits, not `6n`. -/
def seed8 (pp n : Nat) : Nat :=
  (((pp % 2 ^ (3 * n)) * ((pp % 2 ^ (3 * n)) % 8) - 1) ^ n + 1) / (pp % 2 ^ (3 * n)) % 2 ^ (3 * n)

theorem seed8_spec (pp n : Nat) (hodd : pp % 2 = 1) (hn : n % 2 = 1) :
    ((2 ^ (3 * n) : Nat) : Int) ∣ (pp : Int) * seed8 pp n - 1 := by
  unfold seed8
  have hpm := two_pow_mod_odd pp (3 * n) (by omega) hodd
  generalize hP : pp % 2 ^ (3 * n) = pm at hpm ⊢
  have h8 := odd_mul_mod8 pm hpm
  obtain ⟨_, hmod⟩ := seed_nat_odd pm (pm % 8) 8 n hn (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  rw [show (8 : Nat) ^ n = 2 ^ (3 * n) by rw [Nat.pow_mul]] at hmod
  have hM : 2 ≤ 2 ^ (3 * n) := by
    have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show 1 ≤ 3 * n by omega); rwa [Nat.pow_one] at this
  generalize ((pm * (pm % 8) - 1) ^ n + 1) / pm = y at hmod ⊢
  rw [← Int.natCast_mul]
  apply mod_one_to_dvd
  rw [Nat.mul_mod, Nat.mod_mod, hP, Nat.mul_mod pm (y % 2 ^ (3 * n)), Nat.mod_mod, ← Nat.mul_mod, hmod,
    Nat.mod_eq_of_lt (by omega)]

/-! ## G2: the mertens repunit lemmas -/

/-- `Σ_{i<m} 2^(a i)`: the mertens entry's `enc a (fun _ => True) m`, restated without `Finset`. -/
def encT (a m : Nat) : Nat := sumN (fun i => 2 ^ (a * i)) m

theorem geom_horner (B : Nat) : ∀ m, sumN (fun i => B ^ i) (m + 1) = B * sumN (fun i => B ^ i) m + 1
  | 0 => by show 0 + B ^ 0 = B * 0 + 1; rw [Nat.pow_zero, Nat.mul_zero]
  | m + 1 => by
    show sumN (fun i => B ^ i) (m + 1) + B ^ (m + 1) = B * (sumN (fun i => B ^ i) m + B ^ m) + 1
    rw [geom_horner B m, Nat.pow_succ]
    generalize sumN (fun i => B ^ i) m = s
    grind

theorem horN_one (B : Nat) : ∀ m, horN B (fun _ => 1) m = sumN (fun i => B ^ i) m
  | 0 => rfl
  | m + 1 => by show B * horN B (fun _ => 1) m + 1 = _; rw [horN_one B m, geom_horner]

/-- G2 (i) for one periodic `Nat` sequence (`per_seq` with `w = 1`, cast to `Nat`). -/
theorem one_seqN (b N k : Nat) (a : Nat → Nat) (hb : 1 ≤ b) (hper : ∀ n, 1 ≤ n → a (n + k) = a n) :
    b ^ N * horN b a k = (b ^ k - 1) * horN b a N + horN b (fun t => a (N + t)) k := by
  have key := per_seq (b : Int) 1 k (fun n => (a n : Int))
    (fun n hn => by rw [Int.one_mul]; exact congrArg _ (hper n hn)) N
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow, horN_cast, horN_cast, horN_cast,
    Int.ofNat_sub (pow_ge_one b hb k), Int.natCast_pow]
  exact key

/-- **Instance of G2 (i)** (base `2^a`, the constant sequence `1`, period 1): mertens' `enc_key`. -/
theorem enc_key (a m : Nat) : (2 ^ a - 1) * encT a m + 1 = 2 ^ (a * m) := by
  have h := one_seqN (2 ^ a) m 1 (fun _ => 1) (pow_ge_one 2 (by decide) a) (fun _ _ => rfl)
  have h1 : horN (2 ^ a) (fun _ => 1) 1 = 1 := by show 2 ^ a * 0 + 1 = 1; rw [Nat.mul_zero]
  rw [h1, Nat.mul_one, Nat.pow_one, horN_one] at h
  have e : encT a m = sumN (fun i => (2 ^ a) ^ i) m := sumN_congr _ _ m (fun i _ => by rw [Nat.pow_mul])
  rw [e, Nat.pow_mul]
  omega

/-- **Instance of G2 (i), the offset numerator and (iii)** (base 2, `[a ∣ n]`, period `a`): mertens'
`testBit_topdiv`, verbatim. -/
theorem testBit_topdiv (N a j : Nat) (ha : 1 ≤ a) :
    ((2 ^ N - 1) / (2 ^ a - 1)).testBit j = decide (j < N ∧ a ∣ N - j) := by
  have hper : ∀ n, 1 ≤ n → (fun n => if a ∣ n then 1 else 0) (n + a) = (fun n => if a ∣ n then 1 else 0) n := by
    intro n _
    show (if a ∣ n + a then 1 else 0) = if a ∣ n then 1 else 0
    have e : a ∣ n + a ↔ a ∣ n := by rw [Nat.add_comm n a]; exact Nat.dvd_add_right (Nat.dvd_refl a)
    by_cases h : a ∣ n
    · rw [if_pos (e.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (e.mp h')), if_neg h]
  have h := one_seqN 2 N a (fun n => if a ∣ n then 1 else 0) (by decide) hper
  rw [lambert_Q 2 a 1 ha, lambert_QN 2 a 1 N ha, Nat.mul_one, Nat.one_mul] at h
  have hdig : ∀ i, 1 ≤ i → i ≤ N → (fun n => if a ∣ n then 1 else 0) i < 2 := by
    intro i _ _; show (if a ∣ i then 1 else 0) < 2; split <;> decide
  have hlt := horN_lt 2 (fun n => if a ∣ n then 1 else 0) N hdig
  have hdg := fun n h1 h2 => digitN 2 (fun n => if a ∣ n then 1 else 0) N n hdig h1 h2
  generalize horN 2 (fun n => if a ∣ n then 1 else 0) N = V at h hlt hdg
  have hr : N % a < a := Nat.mod_lt N (by omega)
  have h2r : 2 ^ (N % a) < 2 ^ a := Nat.pow_lt_pow_right (by decide) hr
  have h1r : 1 ≤ 2 ^ (N % a) := pow_ge_one 2 (by decide) _
  have hdiv : (2 ^ N - 1) / (2 ^ a - 1) = V := by
    rw [h]; exact offset_div (2 ^ a - 1) V (2 ^ (N % a)) 1 (by omega) h1r (by omega)
  rw [hdiv, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hj : j < N
  · have hd := hdg (N - j) (by omega) (by omega)
    rw [show N - (N - j) = j by omega] at hd
    rw [hd]
    by_cases hdv : a ∣ N - j
    · rw [if_pos hdv]; simp [hj, hdv]
    · rw [if_neg hdv]; simp [hdv]
  · have : V / 2 ^ j = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [this]; simp [hj]

/-! ## G2: the one division of primecount's `fast`

`fast n = ((SF <<< 4n) / RF &&& mask) % 255` (primecount entry, line 785, literals copied). In base 16,
`SF / RF = 1/15 - (17/4) Σ_p 256^((p-1)/2) / (256^p - 1) - Z0 / 16^33` over the odd primes `p ≤ 31`
(partial fractions, `checks/check_fast.py`): twelve sequences, `L = 68 RF`, `A = 68 SF`. -/

/-- The numerator literal of `fast`. -/
def SF : Nat := 24604892271673927436911487320866619956517157464023129554350727935604736832702623003877966377923179996840144491361841443757630171131554737492979246246284173477108489648522749594276573602496331874772176310307251448283507503945455048720711827473740149597868958055001187691407136961573878979725514526380303542761157218828215827706059821017311464734183739519183017228972265477371796559228527148922367

/-- The divisor literal of `fast` (`2^130` times an odd number). -/
def RF : Nat := 5578319492606738199187728533698316978948124839996849531554254240350963467028618293892586319032089802655118413840455998957841338600671437401580405102891173443700411867226472122985023671015270608874322610333907383795609487257053897522622631280229918497060602348050783620181013054266918630740418487936482342224597518362703150307609081453185314128061085058112085819558725125068124560201621204002406400

/-- The finite correction, 33 hexadecimal digits. -/
def Z0 : Nat := 0x0febbbbbbffbbbbffbbbbffbbffffbbbc

def pF (j : Nat) : Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31].getD (j - 1) 0
def kF (j : Nat) : Nat := if j = 0 then 1 else if j = 11 then 33 else 2 * pF j
def wF (j : Nat) : Int := if j = 11 then 0 else 1

/-- Sequence `j` of `fast`'s expansion in base 16: `j = 0` the constant `1` (period 1); `j = 1..10`
the prime `p = pF j`: `-4` at positions `≡ p + 1, p + 2 (mod 2p)` (period `2p`); `j = 11` the finite
correction: minus the digits of `Z0` on positions `1..33` (`w = 0`). -/
def aF (j m : Nat) : Int :=
  if j = 0 then 1
  else if j = 11 then (if 1 ≤ m ∧ m ≤ 33 then -((Z0 / 16 ^ (33 - m) % 16 : Nat) : Int) else 0)
  else if m % (2 * pF j) = pF j + 1 ∨ m % (2 * pF j) = pF j + 2 then -4 else 0

def LF : Int := 68 * (RF : Int)
def μF (j : Nat) : Int := LF / ((16 : Int) ^ kF j - wF j)

theorem fast_hL : ∀ j, j < 12 → ((16 : Int) ^ kF j - wF j) * μF j = LF := by decide +kernel

/-- The decomposition of `fast`'s constant: `Σ_j Q_j μ_j = 68 SF` (kernel arithmetic). -/
theorem fast_hA : sumJ (fun j => hor 16 (aF j) (kF j) * μF j) 12 = 68 * (SF : Int) := by decide +kernel

theorem fast_hper : ∀ j, j < 12 → ∀ n, 1 ≤ n → aF j (n + kF j) = wF j * aF j n := by
  intro j _ n hn
  by_cases h0 : j = 0
  · subst h0; show (1 : Int) = 1 * 1; rfl
  by_cases h11 : j = 11
  · subst h11
    have hc : ¬ (1 ≤ n + 33 ∧ n + 33 ≤ 33) := by omega
    show aF 11 (n + 33) = 0 * aF 11 n
    rw [Int.zero_mul]
    unfold aF
    rw [if_neg (by decide), if_pos rfl, if_neg hc]
  · have hk : kF j = 2 * pF j := by unfold kF; rw [if_neg h0, if_neg h11]
    have hw : wF j = 1 := by unfold wF; rw [if_neg h11]
    rw [hk, hw, Int.one_mul]
    unfold aF
    rw [if_neg h0, if_neg h0, if_neg h11, if_neg h11, Nat.add_mod_right]

/-- **Instance of G2 (i)**: the one-division identity of `fast`, for every `n`:
`16^n * (68 SF) = (68 RF) * V_n + R_n`, `V_n` the base-16 reading of `c = Σ_j aF j`. -/
theorem fast_identity (n : Nat) :
    (16 : Int) ^ n * (68 * (SF : Int)) = LF * hor 16 (fun m => sumJ (fun j => aF j m) 12) n
      + sumJ (fun j => hor 16 (fun t => aF j (n + t)) (kF j) * μF j) 12 := by
  rw [← fast_hA]; exact family 16 LF kF wF aF μF n 12 fast_hper fast_hL

/-- `fast`'s quotient (its `Nat.div` term, verbatim up to the names `SF`, `RF`) is `V_n + ⌊R_n / L⌋`. -/
theorem fast_quot (n : Nat) :
    ((Nat.div (Nat.shiftLeft SF (Nat.mul 4 n)) RF : Nat) : Int)
      = hor 16 (fun m => sumJ (fun j => aF j m) 12) n
        + sumJ (fun j => hor 16 (fun t => aF j (n + t)) (kF j) * μF j) 12 / LF := by
  have e1 : Nat.div (Nat.shiftLeft SF (Nat.mul 4 n)) RF = SF * 16 ^ n / RF := by
    show SF <<< (4 * n) / RF = _
    rw [Nat.shiftLeft_eq, Nat.pow_mul]
  rw [e1, Int.natCast_ediv, ← Int.mul_ediv_mul_of_pos _ _ (show (0 : Int) < 68 by decide)]
  have e2 : (68 : Int) * ((SF * 16 ^ n : Nat) : Int) = (16 : Int) ^ n * (68 * (SF : Int)) := by
    push_cast; generalize (16 : Int) ^ n = X; generalize (SF : Int) = s; grind
  rw [e2, show (68 : Int) * (RF : Int) = LF from rfl, fast_identity n]
  generalize hor 16 (fun m => sumJ (fun j => aF j m) 12) n = V
  generalize sumJ (fun j => hor 16 (fun t => aF j (n + t)) (kF j) * μF j) 12 = R
  rw [show LF * V + R = R + LF * V by omega, Int.add_mul_ediv_left R V (by decide +kernel)]
  omega

end ArithLib.Instances
