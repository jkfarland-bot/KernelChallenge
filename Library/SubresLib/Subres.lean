module

public import SubresLib.Det

@[expose] public section

/-!
# SubresLib.Subres: Sylvester subresultants and the normal-case fundamental theorem

Polynomials are coefficient functions `F : Nat → Int`, highest degree first (`F 0` is the leading
coefficient of the formal degree); `coef L` reads a coefficient list. For formal degrees
`deg F = m`, `deg G = p` and `j ≤ p`, the subresultant `sres_j(F, G)` has the coefficient
`sres (p - j) (m - j) F G i` at `x^(j - i)`: the determinant of the Sylvester-type matrix with
`p - j` shifted rows of `F` then `m - j` shifted rows of `G`, the first `m + p - 2j - 1` columns and
the column of `x^(j - i)` (`sresL` packages this on lists).

Main results (degree drop one, `deg G = deg F - 1`, `Q F G` = prem(F, G)):
* `sres_top`: `sres_p(F, G) = lc(G)^(m-p-1) G` (any degrees);
* `sres_one`: `sres_(p-1)(F, G) = prem(F, G)`;
* `sres_prem'` (structure lemma L2, no hypotheses): `lc(G)^(2(n+1)) sres_(n+1)(F, G) =
  lc(G)^2 sres_n(G, prem(F, G))` in `sres` form, via `Cv_true_eq` (the two row layouts agree);
* `sres_rel` (fundamental theorem, normal case): `prem(S_j, S_(j+1)) = lc(S_j)^2 S_(j+2)` for the
  subresultants `S_t`, when `lc S_0 .. lc S_j` are nonzero; `sres_dvd`: the division is exact;
* `PremChain`, `chain_eq_sres`, `chain_exact`: a normal pseudo-remainder chain (Spec style) is the
  subresultant chain, and each of its divisions is exact.
The matrices and the proofs of L2 and `Rel` are prover A's (c7), moved into the namespace.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubresLib

/-! Part 4: the subresultant matrices. Polynomials are coefficient functions, highest first. -/

def Q (F G : Nat → Int) (j : Nat) : Int :=
  (G 0) ^ 2 * F (j + 2) - (G 0) * (F 0) * G (j + 2) - ((G 0) * (F 1) - (F 0) * (G 1)) * G (j + 1)

/-- the row of `x^? f` shifted right by `q` columns -/
def sh (q : Nat) (f : Nat → Int) (c : Nat) : Int := if q ≤ c then f (c - q) else 0

/-- column map: the last column of an `N x N` block reads virtual column `N - 1 + i` -/
def cm (N i c : Nat) : Nat := if c + 1 < N then c else c + i

def mat (rw : Nat → Nat → Int) (N i : Nat) : Nat → Nat → Int := fun r c => rw r (cm N i c)

/-- level `n`: `n` rows of the first polynomial, `n + 1` of the second, in one of two layouts -/
def rowsL (fl : Bool) (n : Nat) (F G : Nat → Int) (r : Nat) : Nat → Int :=
  if fl then (if r < n + 1 then sh r G else sh (r - (n + 1)) F)
  else (if r < n then sh r F else sh (r - n) G)

/-- coefficient `i` of the level-`n` subresultant of `(F, G)` -/
def Cv (fl : Bool) (n : Nat) (F G : Nat → Int) (i : Nat) : Int :=
  det (2 * n + 1) (mat (rowsL fl n F G) (2 * n + 1) i)

theorem sh_add2 (q x : Nat) (f : Nat → Int) : sh (q + 2) f (x + 2) = sh q f x := by
  unfold sh
  by_cases h : q ≤ x
  · rw [if_pos h, if_pos (by omega)]; congr 1; omega
  · rw [if_neg h, if_neg (by omega)]

theorem sh_pos_zero (q : Nat) (f : Nat → Int) : sh (q + 1) f 0 = 0 := by
  unfold sh; rw [if_neg (by omega)]

theorem sh_ge2_one (q : Nat) (f : Nat → Int) : sh (q + 2) f 1 = 0 := by
  unfold sh; rw [if_neg (by omega)]

theorem cm_add2 (N i c : Nat) : cm (N + 2) i (c + 2) = cm N i c + 2 := by
  unfold cm
  by_cases h : c + 1 < N
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]; omega

/-- the pseudo-remainder row: `x^q R = b^2 x^q F - b f0 x^(q+1) G - e x^q G`, as shifted rows -/
theorem sh_Q (q x : Nat) (F G : Nat → Int) :
    sh (q + 2) (Q F G) x = (G 0) ^ 2 * sh q F x + ((-(G 0 * F 0)) * sh q G x
      + ((-(G 0 * F 1 - F 0 * G 1)) * sh (q + 1) G x + 0)) := by
  unfold sh
  by_cases h1 : x < q
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  · by_cases h2 : x = q
    · subst h2
      rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega)]
      simp only [Nat.sub_self]; grind
    · by_cases h3 : x = q + 1
      · subst h3
        rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        simp only [show q + 1 - q = 1 by omega, Nat.sub_self]; grind
      · obtain ⟨d, rfl⟩ : ∃ d, x = q + 2 + d := ⟨x - q - 2, by omega⟩
        rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        simp only [show q + 2 + d - (q + 2) = d by omega, show q + 2 + d - q = d + 2 by omega,
          show q + 2 + d - (q + 1) = d + 1 by omega, Q]
        grind

theorem Cv_zero (fl : Bool) (F G : Nat → Int) (i : Nat) : Cv fl 0 F G i = G i := by
  cases fl <;> simp [Cv, det, sumTo, mat, rowsL, sh, cm]

theorem Cv_one (fl : Bool) (F G : Nat → Int) (i : Nat) : Cv fl 1 F G i = Q F G i := by
  cases fl <;> simp [Cv, det, sumTo, minor, mat, rowsL, sh, cm, Q] <;> grind

/-! Part 5: L2, the structure lemma. Replace every row of `F` by the matching row of `R = Q F G`
(each step scales by `b^2`), then expand the two pivots `b` of `G` in the first two columns. -/

def rowsTF (n : Nat) (F G : Nat → Int) (t r : Nat) : Nat → Int :=
  if r < n + 1 then (if r < t then sh (r + 2) (Q F G) else sh r F) else sh (r - (n + 1)) G

def rowsTT (n : Nat) (F G : Nat → Int) (t r : Nat) : Nat → Int :=
  if r < n + 1 + 1 then sh r G
  else (if r - (n + 1 + 1) < t then sh (r - (n + 1 + 1) + 2) (Q F G) else sh (r - (n + 1 + 1)) F)

theorem stepF (n t i : Nat) (F G : Nat → Int) (ht : t < n + 1) :
    det (2 * n + 1 + 1 + 1) (mat (rowsTF n F G (t + 1)) (2 * n + 1 + 1 + 1) i)
      = G 0 ^ 2 * det (2 * n + 1 + 1 + 1) (mat (rowsTF n F G t) (2 * n + 1 + 1 + 1) i) := by
  have hM : mat (rowsTF n F G (t + 1)) (2 * n + 1 + 1 + 1) i
      = updRow (mat (rowsTF n F G t) (2 * n + 1 + 1 + 1) i) t (fun c =>
          G 0 ^ 2 * mat (rowsTF n F G t) (2 * n + 1 + 1 + 1) i t c
          + ((-(G 0 * F 0)) * mat (rowsTF n F G t) (2 * n + 1 + 1 + 1) i (n + 1 + t) c
          + ((-(G 0 * F 1 - F 0 * G 1)) * mat (rowsTF n F G t) (2 * n + 1 + 1 + 1) i (n + 2 + t) c
          + 0))) := by
    funext r c
    simp only [updRow, mat, rowsTF]
    by_cases hr : r = t
    · subst hr
      have h1 : r < r + 1 := by omega
      have h2 : ¬ (n + 1 + r < n + 1) := by omega
      have h3 : ¬ (n + 2 + r < n + 1) := by omega
      have h4 : ¬ (r < r) := by omega
      simp only [h1, h2, h3, h4, ht, if_true, if_false, sh_Q,
        show n + 1 + r - (n + 1) = r by omega, show n + 2 + r - (n + 1) = r + 1 by omega]
    · rw [if_neg hr]
      by_cases hr2 : r < n + 1
      · by_cases hr3 : r < t
        · have h5 : r < t + 1 := by omega
          simp only [hr2, hr3, h5, if_true]
        · have h5 : ¬ (r < t + 1) := by omega
          simp only [hr2, hr3, h5, if_true, if_false]
      · simp only [hr2, if_false]
  rw [hM]
  exact det_comb _ _ t (n + 1 + t) (n + 2 + t) _ _ _ (by omega) (by omega) (by omega) (by omega)
    (by omega)

theorem stepT (n t i : Nat) (F G : Nat → Int) (ht : t < n + 1) :
    det (2 * n + 1 + 1 + 1) (mat (rowsTT n F G (t + 1)) (2 * n + 1 + 1 + 1) i)
      = G 0 ^ 2 * det (2 * n + 1 + 1 + 1) (mat (rowsTT n F G t) (2 * n + 1 + 1 + 1) i) := by
  have hM : mat (rowsTT n F G (t + 1)) (2 * n + 1 + 1 + 1) i
      = updRow (mat (rowsTT n F G t) (2 * n + 1 + 1 + 1) i) (n + 2 + t) (fun c =>
          G 0 ^ 2 * mat (rowsTT n F G t) (2 * n + 1 + 1 + 1) i (n + 2 + t) c
          + ((-(G 0 * F 0)) * mat (rowsTT n F G t) (2 * n + 1 + 1 + 1) i t c
          + ((-(G 0 * F 1 - F 0 * G 1)) * mat (rowsTT n F G t) (2 * n + 1 + 1 + 1) i (t + 1) c
          + 0))) := by
    funext r c
    simp only [updRow, mat, rowsTT]
    by_cases hr : r = n + 2 + t
    · subst hr
      have h1 : n + 2 + t - (n + 1 + 1) = t := by omega
      have h2 : ¬ (n + 2 + t < n + 1 + 1) := by omega
      have h3 : t < n + 1 + 1 := by omega
      have h4 : t + 1 < n + 1 + 1 := by omega
      have h5 : t < t + 1 := by omega
      have h6 : ¬ (t < t) := by omega
      simp only [h1, h2, h3, h4, h5, h6, if_true, if_false, sh_Q]
    · rw [if_neg hr]
      by_cases hr2 : r < n + 1 + 1
      · simp only [hr2, if_true]
      · by_cases hr3 : r - (n + 1 + 1) < t
        · have h5 : r - (n + 1 + 1) < t + 1 := by omega
          simp only [hr2, hr3, h5, if_true, if_false]
        · have h5 : ¬ (r - (n + 1 + 1) < t + 1) := by omega
          simp only [hr2, hr3, h5, if_false]
  rw [hM]
  exact det_comb _ _ (n + 2 + t) t (t + 1) _ _ _ (by omega) (by omega) (by omega) (by omega)
    (by omega)

theorem expF (n i : Nat) (F G : Nat → Int) :
    det (2 * n + 1 + 1 + 1) (mat (rowsTF n F G (n + 1)) (2 * n + 1 + 1 + 1) i)
      = G 0 ^ 2 * Cv true n G (Q F G) i := by
  have e1 := det_col_single (2 * n + 1 + 1) (n + 1) (mat (rowsTF n F G (n + 1)) (2 * n + 1 + 1 + 1) i)
    (by omega) (by
      intro r hr hrp
      simp only [mat, rowsTF, cm, show 0 + 1 < 2 * n + 1 + 1 + 1 by omega, if_true]
      by_cases h : r < n + 1
      · simp only [h, if_true]; unfold sh; rw [if_neg (by omega)]
      · simp only [h, if_false]; unfold sh; rw [if_neg (by omega)])
  have e2 := det_col_single (2 * n + 1) (n + 1)
    (minor (mat (rowsTF n F G (n + 1)) (2 * n + 1 + 1 + 1) i) (n + 1))
    (by omega) (by
      intro r hr hrp
      simp only [minor, mat, rowsTF, cm, show 0 + 1 + 1 < 2 * n + 1 + 1 + 1 by omega, if_true]
      by_cases h : r < n + 1
      · simp only [h, if_true]; unfold sh; rw [if_neg (by omega)]
      · have h' : ¬ (r + 1 < n + 1) := by omega
        simp only [h, h', if_false]; unfold sh; rw [if_neg (by omega)])
  have e3 : det (2 * n + 1)
      (minor (minor (mat (rowsTF n F G (n + 1)) (2 * n + 1 + 1 + 1) i) (n + 1)) (n + 1))
      = Cv true n G (Q F G) i := by
    unfold Cv
    apply det_congr
    intro r c hr hc
    simp only [minor, mat, cm_add2]
    generalize cm (2 * n + 1) i c = x
    by_cases h : r < n + 1
    · simp only [h, if_true, rowsTF, rowsL, sh_add2]
    · have h' : ¬ (r + 1 < n + 1) := by omega
      have h'' : ¬ (r + 1 + 1 < n + 1) := by omega
      simp only [h, h', h'', if_false, rowsTF, rowsL, if_true]
      rw [show r + 1 + 1 - (n + 1) = r - (n + 1) + 2 by omega, sh_add2]
  rw [e1, e2, e3]
  have v1 : mat (rowsTF n F G (n + 1)) (2 * n + 1 + 1 + 1) i (n + 1) 0 = G 0 := by
    simp [mat, rowsTF, cm, sh]
  have v2 : minor (mat (rowsTF n F G (n + 1)) (2 * n + 1 + 1 + 1) i) (n + 1) (n + 1) 0 = G 0 := by
    simp only [minor, mat, rowsTF, cm, show 0 + 1 + 1 < 2 * n + 1 + 1 + 1 by omega, if_true,
      show ¬ (n + 1 < n + 1) by omega, show ¬ (n + 1 + 1 < n + 1) by omega, if_false]
    simp [sh, show n + 1 + 1 - (n + 1) = 1 by omega]
  rw [v1, v2]
  have s := neg_one_sq (n + 1)
  grind

theorem expT (n i : Nat) (F G : Nat → Int) :
    det (2 * n + 1 + 1 + 1) (mat (rowsTT n F G (n + 1)) (2 * n + 1 + 1 + 1) i)
      = G 0 ^ 2 * Cv false n G (Q F G) i := by
  have e1 := det_col_single (2 * n + 1 + 1) 0 (mat (rowsTT n F G (n + 1)) (2 * n + 1 + 1 + 1) i)
    (by omega) (by
      intro r hr hrp
      simp only [mat, rowsTT, cm, show 0 + 1 < 2 * n + 1 + 1 + 1 by omega, if_true]
      by_cases h : r < n + 1 + 1
      · simp only [h, if_true]; unfold sh; rw [if_neg (by omega)]
      · have h' : r - (n + 1 + 1) < n + 1 := by omega
        simp only [h, h', if_false, if_true]; unfold sh; rw [if_neg (by omega)])
  have e2 := det_col_single (2 * n + 1) 0
    (minor (mat (rowsTT n F G (n + 1)) (2 * n + 1 + 1 + 1) i) 0)
    (by omega) (by
      intro r hr hrp
      simp only [minor, mat, rowsTT, cm, show 0 + 1 + 1 < 2 * n + 1 + 1 + 1 by omega, if_true,
        show ¬ (r < 0) by omega, if_false]
      by_cases h : r + 1 < n + 1 + 1
      · simp only [h, if_true]; unfold sh; rw [if_neg (by omega)]
      · have h' : r + 1 - (n + 1 + 1) < n + 1 := by omega
        simp only [h, h', if_false, if_true]; unfold sh; rw [if_neg (by omega)])
  have e3 : det (2 * n + 1)
      (minor (minor (mat (rowsTT n F G (n + 1)) (2 * n + 1 + 1 + 1) i) 0) 0)
      = Cv false n G (Q F G) i := by
    unfold Cv
    apply det_congr
    intro r c hr hc
    simp only [minor, mat, cm_add2, show ¬ (r < 0) by omega, show ¬ (r + 1 < 0) by omega, if_false]
    generalize cm (2 * n + 1) i c = x
    by_cases h : r < n
    · have h' : r + 1 + 1 < n + 1 + 1 := by omega
      simp only [h, h', if_true, rowsTT, rowsL, sh_add2, Bool.false_eq_true, if_false]
    · have h' : ¬ (r + 1 + 1 < n + 1 + 1) := by omega
      have h'' : r + 1 + 1 - (n + 1 + 1) < n + 1 := by omega
      simp only [h, h', h'', if_false, rowsTT, rowsL, if_true, Bool.false_eq_true]
      rw [show r + 1 + 1 - (n + 1 + 1) = r - n by omega, sh_add2]
  rw [e1, e2, e3]
  have v1 : mat (rowsTT n F G (n + 1)) (2 * n + 1 + 1 + 1) i 0 0 = G 0 := by
    simp [mat, rowsTT, cm, sh]
  have v2 : minor (mat (rowsTT n F G (n + 1)) (2 * n + 1 + 1 + 1) i) 0 0 0 = G 0 := by
    simp only [minor, mat, rowsTT, cm, show 0 + 1 + 1 < 2 * n + 1 + 1 + 1 by omega, if_true,
      show ¬ (0 < 0) by omega, show 0 + 1 < n + 1 + 1 by omega, if_false]
    simp [sh]
  rw [v1, v2]
  grind

/-- L2: `b^(2(n+1)) sres_(n+1)(F, G) = b^2 sres_n(G, prem(F, G))`, sign `+`, layouts alternate -/
theorem L2 (fl : Bool) (n i : Nat) (F G : Nat → Int) :
    (G 0 ^ 2) ^ (n + 1) * Cv fl (n + 1) F G i = G 0 ^ 2 * Cv (!fl) n G (Q F G) i := by
  have hN : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by omega
  cases fl with
  | false =>
    have it := det_iter (2 * n + 1 + 1 + 1) (n + 1)
      (fun t => mat (rowsTF n F G t) (2 * n + 1 + 1 + 1) i) (G 0 ^ 2)
      (fun t ht => stepF n t i F G ht)
    have h0 : rowsTF n F G 0 = rowsL false (n + 1) F G := by
      funext r; simp [rowsTF, rowsL]
    simp only [h0] at it
    show (G 0 ^ 2) ^ (n + 1) * Cv false (n + 1) F G i = G 0 ^ 2 * Cv true n G (Q F G) i
    unfold Cv at *
    rw [hN, ← it, expF]
    rfl
  | true =>
    have it := det_iter (2 * n + 1 + 1 + 1) (n + 1)
      (fun t => mat (rowsTT n F G t) (2 * n + 1 + 1 + 1) i) (G 0 ^ 2)
      (fun t ht => stepT n t i F G ht)
    have h0 : rowsTT n F G 0 = rowsL true (n + 1) F G := by
      funext r; simp [rowsTT, rowsL]
    simp only [h0] at it
    show (G 0 ^ 2) ^ (n + 1) * Cv true (n + 1) F G i = G 0 ^ 2 * Cv false n G (Q F G) i
    rw [← expT]
    unfold Cv
    rw [hN, ← it]

/-! Part 6: the subresultant chain relation, by induction through `(G, prem(F, G))`. -/

theorem Qscale (X Y : Nat → Int) (c d : Int) (j : Nat) :
    Q (fun t => c * X t) (fun t => d * Y t) j = c * d ^ 2 * Q X Y j := by
  unfold Q; grind

theorem Cv_zero_fun (fl : Bool) (F G : Nat → Int) : Cv fl 0 F G = G := by
  funext i; exact Cv_zero fl F G i

theorem Cv_one_fun (fl : Bool) (F G : Nat → Int) : Cv fl 1 F G = Q F G := by
  funext i; exact Cv_one fl F G i

/-- the chain relation: `prem(P_j, P_(j+1)) = lc(P_j)^2 P_(j+2)` when `lc P_0, ..., lc P_j` are nonzero -/
theorem Rel : ∀ (j : Nat) (fl : Bool) (F G : Nat → Int), (∀ t, t ≤ j → Cv fl t F G 0 ≠ 0) →
    ∀ i, Q (Cv fl j F G) (Cv fl (j + 1) F G) i = (Cv fl j F G 0) ^ 2 * Cv fl (j + 2) F G i := by
  intro j
  induction j with
  | zero =>
    intro fl F G h i
    have hb : G 0 ≠ 0 := by have := h 0 (Nat.le_refl 0); rwa [Cv_zero] at this
    have hb2 : G 0 ^ 2 ≠ 0 := pow_ne _ hb 2
    rw [Cv_zero_fun, Cv_one_fun]
    apply Int.eq_of_mul_eq_mul_left hb2
    have e := L2 fl 1 i F G
    rw [Cv_one] at e
    rw [← e]; grind
  | succ j ih =>
    intro fl F G h i
    have hb : G 0 ≠ 0 := by have := h 0 (Nat.zero_le _); rwa [Cv_zero] at this
    have hb2 : G 0 ^ 2 ≠ 0 := pow_ne _ hb 2
    have hP : ∀ t, Cv (!fl) t G (Q F G) = fun x => (G 0 ^ 2) ^ t * Cv fl (t + 1) F G x := by
      intro t; funext x
      apply Int.eq_of_mul_eq_mul_left hb2
      rw [← L2 fl t x F G, Int.pow_succ]; grind
    have hyp : ∀ t, t ≤ j → Cv (!fl) t G (Q F G) 0 ≠ 0 := by
      intro t ht
      rw [hP]
      exact Int.mul_ne_zero (pow_ne _ hb2 t) (h (t + 1) (by omega))
    have e := ih (!fl) G (Q F G) hyp i
    rw [hP, hP, hP, Qscale] at e
    simp only [] at e
    rw [show j + 1 + 2 = j + 2 + 1 by omega]
    have p1 : (G 0 ^ 2) ^ (j + 1) = (G 0 ^ 2) ^ j * G 0 ^ 2 := Int.pow_succ _ _
    have p2 : (G 0 ^ 2) ^ (j + 2) = (G 0 ^ 2) ^ j * G 0 ^ 2 * G 0 ^ 2 := by
      rw [show j + 2 = j + 1 + 1 by omega, Int.pow_succ, p1]
    rw [p1, p2] at e
    have hu : (G 0 ^ 2) ^ j ≠ 0 := pow_ne _ hb2 j
    generalize (G 0 ^ 2) ^ j = u at e hu ⊢
    generalize G 0 ^ 2 = β at e hb2 hu ⊢
    generalize Q (Cv fl (j + 1) F G) (Cv fl (j + 1 + 1) F G) i = qv at e ⊢
    generalize Cv fl (j + 1) F G 0 = c0 at e ⊢
    generalize Cv fl (j + 2 + 1) F G i = c3 at e ⊢
    have hk : u * (u * β) ^ 2 * β ≠ 0 :=
      Int.mul_ne_zero (Int.mul_ne_zero hu (pow_ne _ (Int.mul_ne_zero hu hb2) 2)) hb2
    apply Int.eq_of_mul_eq_mul_left hk
    calc u * (u * β) ^ 2 * β * qv = β * (u * (u * β) ^ 2 * qv) := by grind
      _ = β * ((u * c0) ^ 2 * (u * β * β * c3)) := by rw [e]
      _ = u * (u * β) ^ 2 * β * (c0 ^ 2 * c3) := by grind

/-! Part 7 (lib1): the general Sylvester-type matrices `sres a b`, and their link with `Cv`. -/

/-- `a` shifted rows of `F`, then shifted rows of `G` -/
def sylRows (a : Nat) (F G : Nat → Int) (r : Nat) : Nat → Int :=
  if r < a then sh r F else sh (r - a) G

/-- coefficient `i` of the subresultant built from `a` rows of `F` and `b` rows of `G`: for formal
degrees `m = deg F`, `p = deg G`, `sres_j(F, G)` is `sres (p - j) (m - j) F G` -/
def sres (a b : Nat) (F G : Nat → Int) (i : Nat) : Int :=
  det (a + b) (mat (sylRows a F G) (a + b) i)

/-- coefficients of a list, highest degree first, `0` beyond the end -/
def coef (L : List Int) : Nat → Int := fun j => L.getD j 0

/-- the subresultant `sres_j(A, B)` as a coefficient list of length `j + 1` (highest first), for
`deg A = A.length - 1`, `deg B = B.length - 1` and `j ≤ deg B` -/
def sresL (A B : List Int) (j : Nat) : List Int :=
  (List.range (j + 1)).map (fun i => sres (B.length - 1 - j) (A.length - 1 - j) (coef A) (coef B) i)

theorem sresL_length (A B : List Int) (j : Nat) : (sresL A B j).length = j + 1 := by
  simp [sresL]

theorem sresL_getD (A B : List Int) (j i : Nat) (hi : i ≤ j) :
    (sresL A B j).getD i 0 = sres (B.length - 1 - j) (A.length - 1 - j) (coef A) (coef B) i := by
  simp [sresL, List.getD, hi, show i < j + 1 by omega]

/-- `A = x^2 + 2x + 3`, `B = x + 1`: `sres_0` is the resultant `2`, `sres_1 = B` -/
example : sresL [1, 2, 3] [1, 1] 0 = [2] := by decide
example : sresL [1, 2, 3] [1, 1] 1 = [1, 1] := by decide

theorem Cv_eq_sres (n : Nat) (F G : Nat → Int) : Cv false n F G = sres n (n + 1) F G := by
  funext i
  have hr : rowsL false n F G = sylRows n F G := by funext r; simp [rowsL, sylRows]
  unfold Cv sres
  rw [hr, show n + (n + 1) = 2 * n + 1 by omega]

/-- the top subresultant: `sres_p(F, G) = lc(G)^(m - p - 1) * G` (here `b = m - p ≥ 1`) -/
theorem sres_top (b : Nat) (F G : Nat → Int) (i : Nat) :
    sres 0 (b + 1) F G i = G 0 ^ b * G i := by
  unfold sres
  rw [Nat.zero_add, det_upper (b + 1) _ (fun r c hr hcr => by
    simp only [mat, sylRows, cm, if_neg (show ¬ (r < 0) by omega)]
    rw [if_pos (by omega)]
    simp [sh, show ¬ (r ≤ c) by omega])]
  simp only [prodTo]
  rw [prodTo_const b _ (G 0) (fun k hk => by
    simp only [mat, sylRows, cm, if_neg (show ¬ (k < 0) by omega)]
    rw [if_pos (by omega)]; simp [sh])]
  simp only [mat, sylRows, cm, if_neg (show ¬ (b < 0) by omega)]
  rw [if_neg (by omega)]
  simp [sh]

/-- `sres_(p-1)(F, G) = prem(F, G)` when `deg G = deg F - 1` (level 1 of the chain) -/
theorem sres_one (F G : Nat → Int) (i : Nat) : sres 1 2 F G i = Q F G i := by
  rw [← Cv_eq_sres, Cv_one]

/-- L2 in `sres` form (no hypotheses): the structure lemma `b^(2(n+1)) sres_(n+1)(F, G) =
b^2 sres_n(G, prem(F, G))`, the right side in the layout with the `prem` rows first -/
theorem sres_prem (n : Nat) (F G : Nat → Int) (i : Nat) :
    (G 0 ^ 2) ^ (n + 1) * sres (n + 1) (n + 2) F G i = G 0 ^ 2 * Cv true n G (Q F G) i := by
  rw [← Cv_eq_sres, L2 false n i F G]; rfl

/-! Part 7b (lib1): the two layouts agree (moving the `n + 1` rows of `G` above the `n` rows of `F`
costs `(-1)^(n (n+1)) = 1`), so L2 takes the textbook form. -/

/-- `t` rows of `G`, then the `n` rows of `F`, then the remaining rows of `G` -/
def rowsLt (n t : Nat) (F G : Nat → Int) (r : Nat) : Nat → Int :=
  if r < t then sh r G else if r < t + n then sh (r - t) F else sh (r - n) G

theorem rowsLt_step (n t i : Nat) (F G : Nat → Int) :
    mat (rowsLt n (t + 1) F G) (2 * n + 1) i = cycP t (t + n) (mat (rowsLt n t F G) (2 * n + 1) i) := by
  funext r c
  simp only [mat, cycP, rowsLt]
  by_cases h1 : r < t
  · simp [h1, show r < t + 1 by omega]
  · by_cases h2 : r = t
    · subst h2; simp [show ¬ (r + n < r) by omega]
    · by_cases h3 : r ≤ t + n
      · simp only [h1, h2, h3, if_false, if_true, show ¬ (r < t + 1) by omega,
          show r < t + 1 + n by omega, show ¬ (r - 1 < t) by omega, show r - 1 < t + n by omega]
        congr 1; omega
      · simp only [h1, h2, h3, if_false, show ¬ (r < t + 1) by omega,
          show ¬ (r < t + 1 + n) by omega, show ¬ (r < t + n) by omega]

theorem Cv_true_eq (n : Nat) (F G : Nat → Int) : Cv true n F G = Cv false n F G := by
  funext i
  have it := det_iter (2 * n + 1) (n + 1) (fun t => mat (rowsLt n t F G) (2 * n + 1) i) ((-1) ^ n)
    (fun t ht => by
      show det _ (mat (rowsLt n (t + 1) F G) (2 * n + 1) i) = _
      rw [rowsLt_step]; exact det_cycP _ t n _ (by omega))
  rw [neg_one_pow_pow, Int.one_mul] at it
  unfold Cv
  have e1 : det (2 * n + 1) (mat (rowsL true n F G) (2 * n + 1) i)
      = det (2 * n + 1) (mat (rowsLt n (n + 1) F G) (2 * n + 1) i) := by
    apply det_congr
    intro r c hr hc
    simp only [mat, rowsL, rowsLt, if_true]
    by_cases h : r < n + 1
    · simp [h]
    · simp only [h, if_false, show r < n + 1 + n by omega, if_true]
  have e0 : rowsLt n 0 F G = rowsL false n F G := by
    funext r; simp [rowsLt, rowsL]
  rw [e1]; exact it.trans (by rw [e0])

/-- the structure lemma (L2) in textbook form, no hypotheses:
`lc(G)^(2(n+1)) * sres_(n+1)(F, G) = lc(G)^2 * sres_n(G, prem(F, G))` (degree drop one) -/
theorem sres_prem' (n : Nat) (F G : Nat → Int) (i : Nat) :
    (G 0 ^ 2) ^ (n + 1) * sres (n + 1) (n + 2) F G i = G 0 ^ 2 * sres n (n + 1) G (Q F G) i := by
  rw [sres_prem, Cv_true_eq, Cv_eq_sres]

/-- the fundamental theorem of subresultants, normal case (degree drop one): if the subresultants
`S_t = sres t (t+1) F G`, `t ≤ j`, have nonzero leading coefficients, then
`prem(S_j, S_(j+1)) = lc(S_j)^2 * S_(j+2)` -/
theorem sres_rel (j : Nat) (F G : Nat → Int) (h : ∀ t, t ≤ j → sres t (t + 1) F G 0 ≠ 0) (i : Nat) :
    Q (sres j (j + 1) F G) (sres (j + 1) (j + 2) F G) i
      = (sres j (j + 1) F G 0) ^ 2 * sres (j + 2) (j + 3) F G i := by
  have e := Rel j false F G (fun t ht => by rw [Cv_eq_sres]; exact h t ht) i
  rw [Cv_eq_sres, Cv_eq_sres, Cv_eq_sres] at e
  exact e

/-- exact division: `lc(S_j)^2` divides `prem(S_j, S_(j+1))` -/
theorem sres_dvd (j : Nat) (F G : Nat → Int) (h : ∀ t, t ≤ j → sres t (t + 1) F G 0 ≠ 0) (i : Nat) :
    (sres j (j + 1) F G 0) ^ 2 ∣ Q (sres j (j + 1) F G) (sres (j + 1) (j + 2) F G) i :=
  ⟨_, sres_rel j F G h i⟩

/-! Part 8 (lib1): normal pseudo-remainder chains (Spec style) are subresultant chains. -/

/-- a normal pseudo-remainder chain of formal degree drop one, as coefficient functions: `S 0`,
`S 1` arbitrary, `S 2 = prem(S 0, S 1)`, `lc(S j)^2 S (j+2) = prem(S j, S (j+1))` for `j ≥ 1`,
and nonzero leading coefficients `S 1 0, .., S (K+1) 0` -/
structure PremChain (S : Nat → Nat → Int) (K : Nat) : Prop where
  lc_ne : ∀ j, 1 ≤ j → j ≤ K + 1 → S j 0 ≠ 0
  first : K ≥ 1 → ∀ i, S 2 i = Q (S 0) (S 1) i
  step : ∀ j, 1 ≤ j → j + 2 ≤ K + 1 → ∀ i, (S j 0) ^ 2 * S (j + 2) i = Q (S j) (S (j + 1)) i

theorem chain_cv (S : Nat → Nat → Int) (K : Nat) (h : PremChain S K) : ∀ k t, 1 ≤ t → t ≤ k →
    t ≤ K + 1 → ∀ i, S t i = Cv false (t - 1) (S 0) (S 1) i := by
  intro k
  induction k with
  | zero => intro t h1 h2; omega
  | succ k ih =>
    intro t ht1 htk htK i
    by_cases htk' : t ≤ k
    · exact ih t ht1 htk' htK i
    · by_cases t1 : t = 1
      · subst t1; rw [Cv_zero]
      · by_cases t2 : t = 2
        · subst t2
          rw [h.first (by omega) i, Cv_one]
        · obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
          have hs1 : S (s + 1) = Cv false s (S 0) (S 1) := by
            funext x; exact ih (s + 1) (by omega) (by omega) (by omega) x
          have hs2 : S (s + 2) = Cv false (s + 1) (S 0) (S 1) := by
            funext x; exact ih (s + 2) (by omega) (by omega) (by omega) x
          have hlc : ∀ t', t' ≤ s → Cv false t' (S 0) (S 1) 0 ≠ 0 := by
            intro t' ht'
            have e0 := ih (t' + 1) (by omega) (by omega) (by omega) 0
            simp only [Nat.add_sub_cancel] at e0
            rw [← e0]
            exact h.lc_ne (t' + 1) (by omega) (by omega)
          have hst := h.step (s + 1) (by omega) (by omega) i
          rw [show s + 1 + 1 = s + 2 by omega, hs2, hs1, Rel s false _ _ hlc i] at hst
          have hne : (Cv false s (S 0) (S 1) 0) ^ 2 ≠ 0 := pow_ne _ (hlc s (Nat.le_refl _)) 2
          rw [show s + 3 - 1 = s + 2 by omega, show s + 3 = s + 1 + 2 by omega]
          exact Int.eq_of_mul_eq_mul_left hne hst

/-- a normal pseudo-remainder chain is the subresultant chain: `S t = sres_(p - t + 1)(S 0, S 1)` -/
theorem chain_eq_sres (S : Nat → Nat → Int) (K : Nat) (h : PremChain S K) (t : Nat)
    (h1 : 1 ≤ t) (hK : t ≤ K + 1) : S t = sres (t - 1) t (S 0) (S 1) := by
  funext i
  rw [chain_cv S K h t t h1 (Nat.le_refl _) hK i, Cv_eq_sres,
    show t - 1 + 1 = t by omega]

/-- every division of a normal pseudo-remainder chain is exact -/
theorem chain_exact (S : Nat → Nat → Int) (K : Nat) (h : PremChain S K) (k : Nat) (hk : 1 ≤ k)
    (hK : k + 1 ≤ K + 1) (i : Nat) : (S k 0) ^ 2 ∣ Q (S k) (S (k + 1)) i := by
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  have c := chain_cv S K h (K + 1)
  have hs1 : S (s + 1) = Cv false s (S 0) (S 1) := by
    funext x; exact c (s + 1) (by omega) (by omega) (by omega) x
  have hs2 : S (s + 1 + 1) = Cv false (s + 1) (S 0) (S 1) := by
    funext x; exact c (s + 1 + 1) (by omega) (by omega) (by omega) x
  have hlc : ∀ t', t' ≤ s → Cv false t' (S 0) (S 1) 0 ≠ 0 := by
    intro t' ht'
    have e0 := c (t' + 1) (by omega) (by omega) (by omega) 0
    simp only [Nat.add_sub_cancel] at e0
    rw [← e0]
    exact h.lc_ne (t' + 1) (by omega) (by omega)
  rw [hs1, hs2, Rel s false _ _ hlc i]
  exact ⟨_, rfl⟩

end SubresLib
