module

public import SubresLib.Det

@[expose] public section

/-!
# SubresLib.Bareiss: Chio condensation, the Sylvester identity and fraction-free elimination

* `chio`: `a^n * det (n+1) M = a * det n (cond M)` where `a = M 0 0` and
  `cond M r c = a * M (r+1) (c+1) - M (r+1) 0 * M 0 (c+1)` (one fraction-free elimination step).
* `D M k i j`: the bordered minor, rows `0..k-1, i` and columns `0..k-1, j` (order `k+1`).
* `sylvester`: `D M (k+1) i j * D M (k-1) (k-1) (k-1) = D M k k k * D M k i j - D M k i k * D M k k j`
  (with `D M (-1) .. := 1`), for `k < i`, `k < j`, when the leading minors `D M t t t`, `t < k`,
  are nonzero.
* `bareiss_eq`: Bareiss's algorithm `bar` (integer division by the previous pivot at every step)
  computes exactly `D M k i j`; `bareiss_exact`: every division is exact; `bareiss_det`: the last
  pivot is the determinant.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubresLib

/-- one fraction-free elimination step with pivot `M 0 0` (rows and columns shift down by one) -/
def cond (M : Nat → Nat → Int) : Nat → Nat → Int :=
  fun r c => M 0 0 * M (r + 1) (c + 1) - M (r + 1) 0 * M 0 (c + 1)

/-- the elimination after `t` rows: rows `1..t` replaced by `a * row r - M r 0 * row 0` -/
def elimT (M : Nat → Nat → Int) (t : Nat) : Nat → Nat → Int :=
  fun r c => if 1 ≤ r ∧ r ≤ t then M 0 0 * M r c + (-(M r 0)) * M 0 c else M r c

theorem elim_step (n t : Nat) (M : Nat → Nat → Int) (ht : t < n) :
    det (n + 1) (elimT M (t + 1)) = M 0 0 * det (n + 1) (elimT M t) := by
  have hM : elimT M (t + 1) = updRow (elimT M t) (t + 1)
      (fun c => M 0 0 * elimT M t (t + 1) c + ((-(M (t + 1) 0)) * elimT M t 0 c + 0)) := by
    funext r c
    simp only [updRow, elimT]
    by_cases hr : r = t + 1
    · subst hr; simp [show ¬ (t + 1 ≤ t) by omega]
    · rw [if_neg hr]
      by_cases h1 : 1 ≤ r ∧ r ≤ t
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
  rw [hM]
  exact det_comb1 _ _ (t + 1) 0 _ _ (by omega) (by omega) (by omega)

/-- Chio's condensation -/
theorem chio (n : Nat) (M : Nat → Nat → Int) :
    M 0 0 ^ n * det (n + 1) M = M 0 0 * det n (cond M) := by
  have it := det_iter (n + 1) n (elimT M) (M 0 0) (fun t ht => elim_step n t M ht)
  have h0 : elimT M 0 = M := by funext r c; simp only [elimT]; rw [if_neg (by omega)]
  rw [h0] at it
  rw [← it, det_col_single n 0 _ (by omega) (fun r hr hr0 => by
    simp only [elimT]; rw [if_pos ⟨by omega, by omega⟩]; grind)]
  have e : elimT M n 0 0 = M 0 0 := by simp [elimT]
  rw [e]
  have e2 : det n (minor (elimT M n) 0) = det n (cond M) := by
    apply det_congr
    intro r c hr hc
    simp only [minor, elimT, cond, if_neg (show ¬ (r < 0) by omega)]
    rw [if_pos ⟨by omega, by omega⟩]; grind
  rw [e2]; simp

/-- the bordered submatrix: rows `0..k-1, i`, columns `0..k-1, j` -/
def Sub (M : Nat → Nat → Int) (k i j : Nat) : Nat → Nat → Int :=
  fun r c => M (if r < k then r else i) (if c < k then c else j)

/-- the bordered minor of order `k + 1` -/
def D (M : Nat → Nat → Int) (k i j : Nat) : Int := det (k + 1) (Sub M k i j)

/-- the previous pivot: `1` at stage 0, `D M (k-1) (k-1) (k-1)` at stage `k ≥ 1` -/
def prevP (M : Nat → Nat → Int) : Nat → Int
  | 0 => 1
  | k + 1 => D M k k k

theorem D_zero (M : Nat → Nat → Int) (i j : Nat) : D M 0 i j = M i j := by
  simp [D, Sub, det, sumTo]

theorem cond_Sub (M : Nat → Nat → Int) (s i j : Nat) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    cond (Sub M (s + 1) i j) = Sub (cond M) s (i - 1) (j - 1) := by
  funext r c
  have hr : (if r + 1 < s + 1 then r + 1 else i) = (if r < s then r else i - 1) + 1 := by
    split <;> split <;> omega
  have hc : (if c + 1 < s + 1 then c + 1 else j) = (if c < s then c else j - 1) + 1 := by
    split <;> split <;> omega
  simp only [cond, Sub, hr, hc, show 0 < s + 1 by omega, if_true]

/-- condensation of a bordered minor -/
theorem D_cond (M : Nat → Nat → Int) (s i j : Nat) (ha : M 0 0 ≠ 0) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    M 0 0 ^ s * D M (s + 1) i j = D (cond M) s (i - 1) (j - 1) := by
  have e := chio (s + 1) (Sub M (s + 1) i j)
  have h0 : Sub M (s + 1) i j 0 0 = M 0 0 := by simp [Sub]
  rw [h0, cond_Sub M s i j hi hj, Int.pow_succ] at e
  apply Int.eq_of_mul_eq_mul_left ha
  unfold D
  rw [← e]; grind

theorem D_cond_diag (M : Nat → Nat → Int) (s : Nat) (ha : M 0 0 ≠ 0) :
    M 0 0 ^ s * D M (s + 1) (s + 1) (s + 1) = D (cond M) s s s := by
  have e := D_cond M s (s + 1) (s + 1) ha (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at e
  exact e

/-- Sylvester's identity, the step of Bareiss's algorithm, when the leading minors are nonzero -/
theorem sylvester : ∀ (k : Nat) (M : Nat → Nat → Int) (i j : Nat), k < i → k < j →
    (∀ t, t < k → D M t t t ≠ 0) →
    D M (k + 1) i j * prevP M k = D M k k k * D M k i j - D M k i k * D M k k j := by
  intro k
  induction k with
  | zero =>
    intro M i j hi hj _
    simp only [prevP, D_zero]
    simp [D, Sub, det, sumTo, minor]
    grind
  | succ k ih =>
    intro M i j hi hj hlm
    have ha : M 0 0 ≠ 0 := by have := hlm 0 (by omega); rwa [D_zero] at this
    have hlm' : ∀ t, t < k → D (cond M) t t t ≠ 0 := by
      intro t ht
      rw [← D_cond_diag M t ha]
      exact Int.mul_ne_zero (pow_ne _ ha t) (hlm (t + 1) (by omega))
    have e := ih (cond M) (i - 1) (j - 1) (by omega) (by omega) hlm'
    have cX := D_cond M (k + 1) i j ha (by omega) (by omega)
    have cY := D_cond_diag M k ha
    have cZ := D_cond M k i j ha (by omega) (by omega)
    have cU := D_cond M k i (k + 1) ha (by omega) (by omega)
    have cV := D_cond M k (k + 1) j ha (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at cU cV
    rw [← cX, ← cY, ← cZ, ← cU, ← cV] at e
    cases k with
    | zero =>
      simp only [prevP, D_zero] at e ⊢
      simp only [Int.pow_zero, Int.pow_one, Int.one_mul, Int.mul_one] at e
      rw [← e]; grind
    | succ s =>
      simp only [prevP] at e ⊢
      rw [← D_cond_diag M s ha] at e
      have p1 : M 0 0 ^ (s + 1) = M 0 0 ^ s * M 0 0 := Int.pow_succ _ _
      have p2 : M 0 0 ^ (s + 1 + 1) = M 0 0 ^ s * M 0 0 * M 0 0 := by rw [Int.pow_succ, p1]
      rw [p1, p2] at e
      have hu : M 0 0 ^ s ≠ 0 := pow_ne _ ha s
      generalize M 0 0 ^ s = u at e hu
      generalize M 0 0 = a at e ha hu
      have hk : (u * a) * (u * a) ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero hu ha) (Int.mul_ne_zero hu ha)
      apply Int.eq_of_mul_eq_mul_left hk
      generalize D M (s + 1 + 1 + 1) i j = X at e ⊢
      generalize D M (s + 1) (s + 1) (s + 1) = W at e ⊢
      generalize D M (s + 1 + 1) (s + 1 + 1) (s + 1 + 1) = Y at e ⊢
      generalize D M (s + 1 + 1) i j = Z at e ⊢
      generalize D M (s + 1 + 1) i (s + 1 + 1) = U at e ⊢
      generalize D M (s + 1 + 1) (s + 1 + 1) j = V at e ⊢
      calc u * a * (u * a) * (X * W) = u * a * a * X * (u * W) := by grind
        _ = u * a * Y * (u * a * Z) - u * a * U * (u * a * V) := e
        _ = u * a * (u * a) * (Y * Z - U * V) := by grind

/-- Bareiss's fraction-free elimination: stage `k`, entry `(i, j)` (meaningful for `i, j ≥ k`);
every stage divides by the previous pivot with integer division `/` -/
def bar (M : Nat → Nat → Int) : Nat → Nat → Nat → Int
  | 0 => M
  | 1 => fun i j => M 0 0 * M i j - M i 0 * M 0 j
  | s + 2 => fun i j =>
      (bar M (s + 1) (s + 1) (s + 1) * bar M (s + 1) i j
        - bar M (s + 1) i (s + 1) * bar M (s + 1) (s + 1) j) / bar M s s s

/-- Bareiss's algorithm computes the bordered minors, when the leading minors are nonzero -/
theorem bareiss_eq (M : Nat → Nat → Int) : ∀ (k : Nat), (∀ t, t + 1 < k → D M t t t ≠ 0) →
    ∀ i j, k ≤ i → k ≤ j → bar M k i j = D M k i j
  | 0, _, i, j, _, _ => by rw [D_zero]; rfl
  | 1, _, i, j, hi, hj => by
    have e := sylvester 0 M i j (by omega) (by omega) (fun t ht => by omega)
    simp only [prevP, D_zero, Int.mul_one] at e
    rw [e]; rfl
  | s + 2, hlm, i, j, hi, hj => by
    have ih1 := bareiss_eq M (s + 1) (fun t ht => hlm t (by omega))
    have ih0 := bareiss_eq M s (fun t ht => hlm t (by omega))
    show (bar M (s + 1) (s + 1) (s + 1) * bar M (s + 1) i j
        - bar M (s + 1) i (s + 1) * bar M (s + 1) (s + 1) j) / bar M s s s = _
    rw [ih1 _ _ (by omega) (by omega), ih1 _ _ (by omega) (by omega), ih1 _ _ (by omega) (by omega),
      ih1 _ _ (by omega) (by omega), ih0 _ _ (by omega) (by omega),
      ← sylvester (s + 1) M i j (by omega) (by omega) (fun t ht => hlm t (by omega))]
    exact Int.mul_ediv_cancel _ (hlm s (by omega))

/-- every division in Bareiss's algorithm is exact -/
theorem bareiss_exact (M : Nat → Nat → Int) (s i j : Nat) (hi : s + 1 < i) (hj : s + 1 < j)
    (hlm : ∀ t, t ≤ s → D M t t t ≠ 0) :
    bar M s s s ∣ (bar M (s + 1) (s + 1) (s + 1) * bar M (s + 1) i j
        - bar M (s + 1) i (s + 1) * bar M (s + 1) (s + 1) j) := by
  have ih1 := bareiss_eq M (s + 1) (fun t ht => hlm t (by omega))
  have ih0 := bareiss_eq M s (fun t ht => hlm t (by omega))
  rw [ih1 _ _ (by omega) (by omega), ih1 _ _ (by omega) (by omega), ih1 _ _ (by omega) (by omega),
    ih1 _ _ (by omega) (by omega), ih0 _ _ (by omega) (by omega),
    ← sylvester (s + 1) M i j (by omega) (by omega) (fun t ht => hlm t (by omega))]
  exact ⟨D M (s + 1 + 1) i j, by simp only [prevP]; rw [Int.mul_comm]⟩

/-- the last pivot is the determinant -/
theorem bareiss_det (M : Nat → Nat → Int) (m : Nat) (hlm : ∀ t, t + 1 < m → D M t t t ≠ 0) :
    bar M m m m = det (m + 1) M := by
  rw [bareiss_eq M m hlm m m (Nat.le_refl _) (Nat.le_refl _)]
  apply det_congr
  intro r c hr hc
  simp only [Sub]
  congr 1
  · split <;> omega
  · split <;> omega

end SubresLib
