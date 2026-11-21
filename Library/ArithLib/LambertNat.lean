module

public import Init

@[expose] public section

/-! Ported into the library on 30 Oct from r4g seat GE-F (/home/claude/sair/r4g/GE-F/ArithLib/Lambert.lean),
unchanged except the namespace (ArithLib.NatForm), so that it sits beside GE-O's Int development in
ArithLib/Lambert.lean. Ported for: lambert_divisor, lambert_divisor_div, tail_lt, horner_le_bound,
div_offset_eq_iff, eventually_periodic_main_D (r4g cold reader). -/
/-
ArithLib/Lambert.lean (G2): a sum of (eventually) periodic sequences read as a base-`b` numeral, by one
division. Core Lean v4.33.1, `import Init` only.

Indexing from 0: `horner b a N = Σ_{i<N} a i * b^(N-1-i)` (the brief's `n = i + 1`). For `a` periodic
with period `k`: `Q = horner b a k`, `V = horner b a N`, `QN = horner b (fun t => a (N + t)) k`, and
    b^N Q + V = b^k V + QN            (no hypothesis on `b`; `b ≥ 1` gives b^N Q = (b^k - 1) V + QN).
Summing with weights `w j (b^(k j) - 1) = L`:  b^N A = L V + R, so `(b^N A) / L = V ↔ R < L`.
-/
namespace ArithLib.NatForm

/-- The first `N` terms of `a` read as a base-`b` numeral, `a 0` most significant. -/
def horner (b : Nat) (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => b * horner b a N + a N

/-- `sumTo n f = Σ_{j<n} f j`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem horner_zero (b : Nat) (a : Nat → Nat) : horner b a 0 = 0 := rfl
theorem horner_succ (b : Nat) (a : Nat → Nat) (N : Nat) : horner b a (N + 1) = b * horner b a N + a N := rfl
theorem sumTo_zero (f : Nat → Nat) : sumTo 0 f = 0 := rfl
theorem sumTo_succ (n : Nat) (f : Nat → Nat) : sumTo (n + 1) f = sumTo n f + f n := rfl

theorem horner_ext (b : Nat) (a a' : Nat → Nat) : ∀ N, (∀ i, i < N → a i = a' i) → horner b a N = horner b a' N
  | 0, _ => rfl
  | N + 1, h => by
    rw [horner_succ, horner_succ, horner_ext b a a' N (fun i hi => h i (Nat.lt_succ_of_lt hi)), h N (Nat.lt_succ_self N)]

theorem sumTo_congr (f g : Nat → Nat) : ∀ n, (∀ j, j < n → f j = g j) → sumTo n f = sumTo n g
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumTo_succ, sumTo_succ, sumTo_congr f g n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem sumTo_add (f g : Nat → Nat) : ∀ n, sumTo n (fun j => f j + g j) = sumTo n f + sumTo n g
  | 0 => rfl
  | n + 1 => by rw [sumTo_succ, sumTo_succ, sumTo_succ, sumTo_add f g n]; omega

theorem sumTo_mul_left (c : Nat) (f : Nat → Nat) : ∀ n, c * sumTo n f = sumTo n (fun j => c * f j)
  | 0 => rfl
  | n + 1 => by rw [sumTo_succ, sumTo_succ, Nat.mul_add, sumTo_mul_left c f n]

/-- Reading the leading term off the front: `horner b a (k+1) = a 0 * b^k + horner b (a ∘ succ) k`. -/
theorem horner_front (b : Nat) : ∀ (k : Nat) (a : Nat → Nat),
    horner b a (k + 1) = a 0 * b ^ k + horner b (fun t => a (t + 1)) k
  | 0, a => by rw [horner_succ, horner_zero, horner_zero, Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  | k + 1, a => by
    rw [horner_succ, horner_front b k a, horner_succ, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b (a 0),
      Nat.mul_assoc, ← Nat.pow_succ', Nat.add_assoc]

/-- Splitting a numeral: `horner b a (m + n) = b^n * horner b a m + horner b (shift a m) n`. -/
theorem horner_split (b : Nat) (a : Nat → Nat) (m : Nat) : ∀ n,
    horner b a (m + n) = b ^ n * horner b a m + horner b (fun t => a (m + t)) n
  | 0 => by rw [Nat.add_zero, horner_zero, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
  | n + 1 => by
    rw [← Nat.add_assoc, horner_succ, horner_succ, horner_split b a m n, Nat.mul_add, ← Nat.mul_assoc,
      Nat.mul_comm b (b ^ n), ← Nat.pow_succ, Nat.add_assoc]

/-- One step of the periodic tail: `b * QN_N + a N = b^k * a N + QN_(N+1)` for `a` periodic (period `k`)
from index `i0 ≤ N`. -/
theorem horner_tail_step (b k i0 : Nat) (a : Nat → Nat) (hp : ∀ i, i0 ≤ i → a (i + k) = a i)
    (N : Nat) (hN : i0 ≤ N) :
    b * horner b (fun t => a (N + t)) k + a N = b ^ k * a N + horner b (fun t => a (N + 1 + t)) k := by
  have h1 : horner b (fun t => a (N + t)) (k + 1) = b * horner b (fun t => a (N + t)) k + a N := by
    rw [horner_succ, hp N hN]
  have h2 : horner b (fun t => a (N + t)) (k + 1) = a N * b ^ k + horner b (fun t => a (N + 1 + t)) k := by
    rw [horner_front]
    show a N * b ^ k + _ = _
    exact congrArg _ (horner_ext b _ _ k (fun t _ => by rw [show N + (t + 1) = N + 1 + t by omega]))
  rw [← h1, h2, Nat.mul_comm (a N) (b ^ k)]

/-- MAIN (G2, one sequence, subtraction-free, no hypothesis on `b`): for `a` periodic with period `k`,
`b^N Q + V = b^k V + QN`. -/
theorem periodic_main (b k : Nat) (a : Nat → Nat) (hp : ∀ i, a (i + k) = a i) : ∀ N,
    b ^ N * horner b a k + horner b a N = b ^ k * horner b a N + horner b (fun t => a (N + t)) k
  | 0 => by
    rw [Nat.pow_zero, Nat.one_mul, horner_zero, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    exact horner_ext b _ _ k (fun t _ => by rw [Nat.zero_add])
  | N + 1 => by
    have ih := periodic_main b k a hp N
    have hs := horner_tail_step b k 0 a (fun i _ => hp i) N (Nat.zero_le N)
    rw [horner_succ, Nat.pow_succ, Nat.mul_comm (b ^ N) b, Nat.mul_assoc]
    -- b (b^N Q) + (b V + a N) = b^k (b V + a N) + QN'
    have e1 : b * (b ^ N * horner b a k) + (b * horner b a N + a N)
        = b * (b ^ N * horner b a k + horner b a N) + a N := by rw [Nat.mul_add]; omega
    rw [e1, ih, Nat.mul_add, Nat.add_assoc, hs, Nat.mul_add, Nat.mul_left_comm]
    omega

/-- The brief's form (needs `b ≥ 1` for the `Nat` subtraction): `b^N Q = (b^k - 1) V + QN`. -/
theorem periodic_main_D (b k : Nat) (hb : 1 ≤ b) (a : Nat → Nat) (hp : ∀ i, a (i + k) = a i) (N : Nat) :
    b ^ N * horner b a k = (b ^ k - 1) * horner b a N + horner b (fun t => a (N + t)) k := by
  have h := periodic_main b k a hp N
  have hk : 1 ≤ b ^ k := Nat.one_le_pow k b hb
  have e : (b ^ k - 1) * horner b a N + horner b a N = b ^ k * horner b a N := by
    rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hk)]
  omega

/-- Eventually periodic (period `k` from index `i0`), `N = i0 + N'`: the finite correction is the
pre-period `P = horner b a i0`:  b^N' (b^k P + Q') + V = b^k V + QN + b^N' P, with `Q'` the period
read from `i0`. -/
theorem eventually_periodic_main (b k i0 : Nat) (a : Nat → Nat) (hp : ∀ i, i0 ≤ i → a (i + k) = a i) (N' : Nat) :
    b ^ N' * (b ^ k * horner b a i0 + horner b (fun t => a (i0 + t)) k) + horner b a (i0 + N')
      = b ^ k * horner b a (i0 + N') + horner b (fun t => a (i0 + N' + t)) k + b ^ N' * horner b a i0 := by
  have hp' : ∀ i, (fun t => a (i0 + t)) (i + k) = (fun t => a (i0 + t)) i := fun i => by
    simp only; rw [← Nat.add_assoc]; exact hp (i0 + i) (Nat.le_add_right i0 i)
  have h := periodic_main b k (fun t => a (i0 + t)) hp' N'
  have hsh : horner b (fun t => a (i0 + (N' + t))) k = horner b (fun t => a (i0 + N' + t)) k :=
    horner_ext b _ _ k (fun t _ => by rw [Nat.add_assoc])
  rw [hsh] at h
  rw [horner_split b a i0 N', Nat.mul_add, Nat.mul_add, Nat.mul_left_comm]
  omega

/-- Eventually periodic, the brief's form (`b ≥ 1`): `b^N' ((b^k - 1) P + Q') = (b^k - 1) V + QN`. -/
theorem eventually_periodic_main_D (b k i0 : Nat) (hb : 1 ≤ b) (a : Nat → Nat)
    (hp : ∀ i, i0 ≤ i → a (i + k) = a i) (N' : Nat) :
    b ^ N' * ((b ^ k - 1) * horner b a i0 + horner b (fun t => a (i0 + t)) k)
      = (b ^ k - 1) * horner b a (i0 + N') + horner b (fun t => a (i0 + N' + t)) k := by
  have h := eventually_periodic_main b k i0 a hp N'
  have hk : 1 ≤ b ^ k := Nat.one_le_pow k b hb
  have e1 : (b ^ k - 1) * horner b a i0 + horner b a i0 = b ^ k * horner b a i0 := by
    rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hk)]
  have e2 : (b ^ k - 1) * horner b a (i0 + N') + horner b a (i0 + N') = b ^ k * horner b a (i0 + N') := by
    rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hk)]
  rw [← e1, Nat.add_right_comm, Nat.mul_add] at h
  omega

/-! ### Sums of sequences -/

theorem horner_add (b : Nat) (a1 a2 : Nat → Nat) : ∀ N,
    horner b (fun i => a1 i + a2 i) N = horner b a1 N + horner b a2 N
  | 0 => rfl
  | N + 1 => by rw [horner_succ, horner_succ, horner_succ, horner_add b a1 a2 N, Nat.mul_add]; omega

theorem horner_const_zero (b : Nat) : ∀ N, horner b (fun _ => 0) N = 0
  | 0 => rfl
  | N + 1 => by rw [horner_succ, horner_const_zero b N, Nat.mul_zero]

theorem horner_sum (b : Nat) (a : Nat → Nat → Nat) (N : Nat) : ∀ J,
    horner b (fun i => sumTo J (fun j => a j i)) N = sumTo J (fun j => horner b (a j) N)
  | 0 => by simp only [sumTo_zero]; exact horner_const_zero b N
  | J + 1 => by
    simp only [sumTo_succ]
    rw [horner_add, horner_sum b a N J]

/-- MAIN (G2, sums): sequences `a j` (`j < J`) periodic with periods `k j`, weights
`w j * (b^(k j) - 1) = L`:  b^N A = L V + R  with `A = Σ w j Q j`, `V` the numeral of `c = Σ_j a j`,
`R = Σ w j QN j`. -/
theorem lambert_main (b N J L : Nat) (hb : 1 ≤ b) (a : Nat → Nat → Nat) (k w : Nat → Nat)
    (hper : ∀ j, j < J → ∀ i, a j (i + k j) = a j i)
    (hw : ∀ j, j < J → w j * (b ^ k j - 1) = L) :
    b ^ N * sumTo J (fun j => w j * horner b (a j) (k j))
      = L * horner b (fun i => sumTo J (fun j => a j i)) N
        + sumTo J (fun j => w j * horner b (fun t => a j (N + t)) (k j)) := by
  rw [horner_sum, sumTo_mul_left, sumTo_mul_left, ← sumTo_add]
  apply sumTo_congr
  intro j hj
  rw [Nat.mul_left_comm, periodic_main_D b (k j) hb (a j) (hper j hj) N, Nat.mul_add, ← Nat.mul_assoc, hw j hj]

/-- (ii) The one division: `(L V + R) / L = V ↔ R < L`. -/
theorem div_eq_iff (L V R : Nat) (hL : 0 < L) : (L * V + R) / L = V ↔ R < L := by
  rw [Nat.mul_add_div hL]
  constructor
  · intro h; exact (Nat.div_eq_zero_iff_lt hL).mp (by omega)
  · intro h; rw [Nat.div_eq_of_lt h, Nat.add_zero]

/-- (ii) with an offset numerator (`c ≤ R`): `(L V + R - c) / L = V ↔ R - c < L`. -/
theorem div_offset_eq_iff (L V R c : Nat) (hL : 0 < L) (hc : c ≤ R) : (L * V + R - c) / L = V ↔ R - c < L := by
  rw [Nat.add_sub_assoc hc]; exact div_eq_iff L V (R - c) hL

/-! ### Digits -/

theorem horner_lt (b : Nat) (a : Nat → Nat) : ∀ N, (∀ i, i < N → a i < b) → horner b a N < b ^ N
  | 0, _ => by rw [horner_zero, Nat.pow_zero]; exact Nat.zero_lt_one
  | N + 1, h => by
    have ih := horner_lt b a N (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hN := h N (Nat.lt_succ_self N)
    rw [horner_succ, Nat.pow_succ']
    have : b * (horner b a N + 1) ≤ b * b ^ N := Nat.mul_le_mul_left b ih
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

/-- (iii) Digit extraction: if all `a i < b` (`i < N`) then `a i = (V / b^(N-1-i)) % b`. -/
theorem horner_digit (b : Nat) (a : Nat → Nat) (N : Nat) (h : ∀ i, i < N → a i < b) (i : Nat) (hi : i < N) :
    horner b a N / b ^ (N - 1 - i) % b = a i := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) (h i hi)
  have hsplit := horner_split b a (i + 1) (N - 1 - i)
  rw [show i + 1 + (N - 1 - i) = N by omega] at hsplit
  rw [hsplit, Nat.mul_add_div (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_pow _ _ hb)),
    Nat.div_eq_of_lt (horner_lt b _ _ (fun t ht => h (i + 1 + t) (by omega))), Nat.add_zero, horner_succ,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (h i hi)]

/-- Digit sum modulo `b - 1`: `V ≡ Σ_{i<N} a i (mod b - 1)` (any `b ≥ 1`; trivial for `b = 1`). -/
theorem horner_mod_pred (b : Nat) (hb : 1 ≤ b) (a : Nat → Nat) : ∀ N, horner b a N % (b - 1) = sumTo N a % (b - 1)
  | 0 => rfl
  | N + 1 => by
    have hb1 : b % (b - 1) = 1 % (b - 1) := by
      conv => lhs; rw [show b = (b - 1) + 1 by omega]
      exact Nat.add_mod_left _ _
    rw [horner_succ, sumTo_succ, Nat.add_mod, Nat.mul_mod, hb1, ← Nat.mul_mod, Nat.one_mul,
      horner_mod_pred b hb a N, ← Nat.add_mod]

/-! ### A cheap sufficient condition for `R < L`: digit bounds -/

/-- `(b - 1) * horner b a n + m ≤ m * b^n` when all `a i ≤ m` (`b ≥ 1`; false for `b = 0`, `m > 0`). -/
theorem horner_le_bound (b m : Nat) (hb : 1 ≤ b) (a : Nat → Nat) : ∀ n, (∀ i, i < n → a i ≤ m) →
    (b - 1) * horner b a n + m ≤ m * b ^ n
  | 0, _ => by rw [horner_zero, Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one]; exact Nat.le_refl m
  | n + 1, h => by
    have ih := horner_le_bound b m hb a n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    have e : m * b ^ (n + 1) = b * (m * b ^ n) := by
      rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm m b, Nat.mul_assoc]
    have h2 : b * ((b - 1) * horner b a n + m) ≤ b * (m * b ^ n) := Nat.mul_le_mul_left b ih
    rw [Nat.mul_add] at h2
    have h3 : (b - 1) * (b * horner b a n + a n) = b * ((b - 1) * horner b a n) + (b - 1) * a n := by
      rw [Nat.mul_add, Nat.mul_left_comm]
    have h4 : (b - 1) * a n + m ≤ b * m := by
      have h5 := Nat.mul_le_mul_left (b - 1) hn
      have h6 := Nat.sub_one_mul b m
      have h7 := Nat.le_mul_of_pos_left m hb
      omega
    rw [horner_succ, e, h3]
    omega

/-- If `a j i ≤ m j` for all `j < J`, `i`, and `Σ_j m j + 2 ≤ b`, then `R < L` (for `L ≥ 1`). -/
theorem tail_lt (b J L : Nat) (a : Nat → Nat → Nat) (k w m : Nat → Nat) (N : Nat) (hL : 0 < L)
    (hw : ∀ j, j < J → w j * (b ^ k j - 1) = L)
    (hm : ∀ j, j < J → ∀ i, a j i ≤ m j) (hb : sumTo J m + 2 ≤ b) :
    sumTo J (fun j => w j * horner b (fun t => a j (N + t)) (k j)) < L := by
  -- (b - 1) R + Σ w j m j ≤ Σ w j m j b^(k j) = L Σ m j + Σ w j m j
  have key : ∀ J', J' ≤ J → (b - 1) * sumTo J' (fun j => w j * horner b (fun t => a j (N + t)) (k j))
      ≤ L * sumTo J' m := by
    intro J' hJ'
    induction J' with
    | zero => exact Nat.le_refl 0
    | succ J' ih =>
      have ih := ih (Nat.le_of_succ_le hJ')
      have hj : J' < J := hJ'
      have hb0 := horner_le_bound b (m J') (by omega) (fun t => a J' (N + t)) (k J') (fun t _ => hm J' hj (N + t))
      -- w J' * ((b-1) QN + m) ≤ w J' * m * b^k = (L + w J') * m
      have h1 : w J' * ((b - 1) * horner b (fun t => a J' (N + t)) (k J') + m J') ≤ w J' * (m J' * b ^ k J') :=
        Nat.mul_le_mul_left _ hb0
      have hk : 1 ≤ b ^ k J' := Nat.one_le_pow _ b (by omega)
      have h2 : w J' * b ^ k J' = L + w J' := by
        have := hw J' hj
        rw [Nat.mul_sub_one] at this
        have : w J' ≤ w J' * b ^ k J' := Nat.le_mul_of_pos_right _ hk
        omega
      rw [Nat.mul_add, Nat.mul_left_comm (w J') (m J') (b ^ k J'), h2, Nat.mul_add,
        Nat.mul_left_comm (w J') (b - 1), Nat.mul_comm (m J') L, Nat.mul_comm (m J') (w J')] at h1
      rw [sumTo_succ, sumTo_succ, Nat.mul_add, Nat.mul_add]
      omega
  have hk := key J (Nat.le_refl J)
  have hb1 : L * sumTo J m < L * (b - 1) := Nat.mul_lt_mul_of_pos_left (by omega) hL
  have : (b - 1) * sumTo J (fun j => w j * horner b (fun t => a j (N + t)) (k j)) < (b - 1) * L := by
    rw [Nat.mul_comm (b - 1) L]; omega
  exact Nat.lt_of_mul_lt_mul_left this

/-! ### Corollary: divisor sums (a truncated Lambert series) -/

/-- A numeral with a single nonzero digit at `t0 < k`. -/
theorem horner_single (b : Nat) (a : Nat → Nat) : ∀ (k t0 : Nat), t0 < k → (∀ i, i < k → i ≠ t0 → a i = 0) →
    horner b a k = a t0 * b ^ (k - 1 - t0)
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, t0, ht, h0 => by
    rw [horner_succ]
    rcases Nat.lt_or_ge t0 k with hlt | hge
    · rw [horner_single b a k t0 hlt (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
        h0 k (Nat.lt_succ_self k) (by omega), Nat.add_zero, Nat.mul_left_comm, ← Nat.pow_succ']
      congr 2; omega
    · have ht0 : t0 = k := by omega
      subst ht0
      have hz : horner b a t0 = 0 := by
        rw [horner_ext b a (fun _ => 0) t0 (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
        exact horner_const_zero b t0
      rw [hz, Nat.mul_zero, Nat.zero_add, show t0 + 1 - 1 - t0 = 0 by omega, Nat.pow_zero, Nat.mul_one]

/-- The period of the divisor indicator read from `N`: `QN = f * b^(N mod k)`. -/
theorem horner_dvd_shift (b k N f : Nat) (hk : 1 ≤ k) :
    horner b (fun t => if k ∣ N + t + 1 then f else 0) k = f * b ^ (N % k) := by
  have hr : N % k < k := Nat.mod_lt N hk
  have hN := Nat.div_add_mod N k
  -- the single nonzero position is t0 = k - 1 - N % k
  have hdiv : ∀ t, t < k → (k ∣ N + t + 1 ↔ t = k - 1 - N % k) := by
    intro t ht
    have e : N + t + 1 = k * (N / k) + (N % k + t + 1) := by omega
    rw [e, Nat.dvd_add_right (Nat.dvd_mul_right k _)]
    constructor
    · rintro ⟨u, hu⟩
      rcases u with _ | _ | u
      · omega
      · omega
      · rw [Nat.mul_succ, Nat.mul_succ] at hu; omega
    · intro h; exact ⟨1, by omega⟩
  have hext : horner b (fun t => if k ∣ N + t + 1 then f else 0) k
      = horner b (fun t => if t = k - 1 - N % k then f else 0) k := by
    apply horner_ext
    intro t ht
    by_cases h : t = k - 1 - N % k
    · rw [if_pos h, if_pos ((hdiv t ht).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((hdiv t ht).mp h'))]
  rw [hext, horner_single b _ k (k - 1 - N % k) (by omega) (fun i _ hne => if_neg hne), if_pos rfl,
    show k - 1 - (k - 1 - N % k) = N % k by omega]

/-- One period of the divisor indicator: `Q = f`. -/
theorem horner_dvd_period (b k f : Nat) (hk : 1 ≤ k) :
    horner b (fun i => if k ∣ i + 1 then f else 0) k = f := by
  have h := horner_dvd_shift b k 0 f hk
  rw [Nat.zero_mod, Nat.pow_zero, Nat.mul_one] at h
  exact (horner_ext b _ _ k (fun t _ => by rw [Nat.zero_add])).trans h

theorem dvd_indicator_periodic (k f : Nat) (i : Nat) :
    (if k ∣ i + k + 1 then f else 0) = (if k ∣ i + 1 then f else 0) := by
  have e : i + k + 1 = k + (i + 1) := by omega
  rw [e]
  by_cases h : k ∣ i + 1
  · rw [if_pos h, if_pos ((Nat.dvd_add_right (Nat.dvd_refl k)).mpr h)]
  · rw [if_neg h, if_neg (fun h' => h ((Nat.dvd_add_right (Nat.dvd_refl k)).mp h'))]

/-- COROLLARY (truncated Lambert series): with `c i = Σ_{j<J, k j ∣ i+1} f j`,
`b^N Σ_j w j f j = L V + Σ_j w j f j b^(N mod k j)`, where `w j (b^(k j) - 1) = L`. -/
theorem lambert_divisor (b N J L : Nat) (hb : 1 ≤ b) (k f w : Nat → Nat)
    (hk : ∀ j, j < J → 1 ≤ k j) (hw : ∀ j, j < J → w j * (b ^ k j - 1) = L) :
    b ^ N * sumTo J (fun j => w j * f j)
      = L * horner b (fun i => sumTo J (fun j => if k j ∣ i + 1 then f j else 0)) N
        + sumTo J (fun j => w j * (f j * b ^ (N % k j))) := by
  have h := lambert_main b N J L hb (fun j i => if k j ∣ i + 1 then f j else 0) k w
    (fun j _ i => dvd_indicator_periodic (k j) (f j) i) hw
  have hQ : sumTo J (fun j => w j * horner b (fun i => if k j ∣ i + 1 then f j else 0) (k j))
      = sumTo J (fun j => w j * f j) :=
    sumTo_congr _ _ J (fun j hj => by rw [horner_dvd_period b (k j) (f j) (hk j hj)])
  have hR : sumTo J (fun j => w j * horner b (fun t => if k j ∣ N + t + 1 then f j else 0) (k j))
      = sumTo J (fun j => w j * (f j * b ^ (N % k j))) :=
    sumTo_congr _ _ J (fun j hj => by rw [horner_dvd_shift b (k j) N (f j) (hk j hj)])
  rw [hQ, hR] at h
  exact h

/-- The divisor-sum numeral by one division: `(b^N A) / L = V ↔ R < L`. -/
theorem lambert_divisor_div (b N J L : Nat) (hb : 1 ≤ b) (hL : 0 < L) (k f w : Nat → Nat)
    (hk : ∀ j, j < J → 1 ≤ k j) (hw : ∀ j, j < J → w j * (b ^ k j - 1) = L) :
    (b ^ N * sumTo J (fun j => w j * f j)) / L
        = horner b (fun i => sumTo J (fun j => if k j ∣ i + 1 then f j else 0)) N
      ↔ sumTo J (fun j => w j * (f j * b ^ (N % k j))) < L := by
  rw [lambert_divisor b N J L hb k f w hk hw]; exact div_eq_iff L _ _ hL

/-- Summatory function of the divisor sum by one `mod`: `V ≡ Σ_{i<N} c i (mod b - 1)`. -/
theorem lambert_divisor_summatory (b N J : Nat) (hb : 1 ≤ b) (k f : Nat → Nat) :
    horner b (fun i => sumTo J (fun j => if k j ∣ i + 1 then f j else 0)) N % (b - 1)
      = sumTo N (fun i => sumTo J (fun j => if k j ∣ i + 1 then f j else 0)) % (b - 1) :=
  horner_mod_pred b hb _ N

end ArithLib.NatForm
