module

public import SubresLib.Subres
public import SubresLib.Mult

@[expose] public section

/-!
# SubresLib.Gap: pseudo-remainders with any degree gap and the general structure lemma

For `deg F = p + δ`, `deg G = p` (formal degrees, `δ ≥ 0`), the pseudo-remainder
`prem(F, G) = lc(G)^(δ+1) F mod G` is computed by `δ + 1` fraction-free elimination steps
(`pelim`); `premG δ F G` is its coefficient function (formal degree `p - 1`), and `premG 1 = Q`.

* `sres_expand`: a first column with a single nonzero entry `lc(G)` (the first `G` row);
* `sres_swap`: `sres (a+1) a P G = sres a (a+1) G P` (the two layouts agree);
* `sres_gap` (structure lemma for any gap, no hypotheses): with `j = p - a - 1`,
  `(lc(G)^(a+1))^(δ+1) * sres_j(F, G) = ((-1)^(a+1) * lc(G))^(δ+1) * sres_j(G, prem(F, G))`,
  in `sres` form `sres (a+1) (a+1+δ) F G` and `sres a (a+1) G (premG δ F G)`.
For `δ = 1` this is `sres_prem'`.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubresLib

/-- one elimination step at column `t`: `R ↦ lc(G) R - R_t x^(..) G` -/
def pstep (G : Nat → Int) (t : Nat) (R : Nat → Int) : Nat → Int :=
  fun c => G 0 * R c - R t * sh t G c

/-- `t` elimination steps -/
def pelim (G : Nat → Int) : Nat → (Nat → Int) → Nat → Int
  | 0, R => R
  | t + 1, R => pstep G t (pelim G t R)

/-- the pseudo-remainder of `F` (formal degree `p + δ`) by `G` (formal degree `p`) -/
def premG (δ : Nat) (F G : Nat → Int) : Nat → Int := fun i => pelim G (δ + 1) F (i + (δ + 1))

theorem pelim_zero (G R : Nat → Int) : ∀ t c, c < t → pelim G t R c = 0 := by
  intro t
  induction t with
  | zero => intro c h; omega
  | succ t ih =>
    intro c hc
    show G 0 * pelim G t R c - pelim G t R t * sh t G c = 0
    by_cases h : c < t
    · rw [ih c h]; simp [sh, show ¬ (t ≤ c) by omega]
    · have : c = t := by omega
      subst this
      simp [sh, Int.mul_comm]

theorem premG_one (F G : Nat → Int) : premG 1 F G = Q F G := by
  funext i
  simp only [premG, pelim, pstep, sh, Q]
  simp only [show 0 ≤ i + (1 + 1) by omega, show 1 ≤ i + (1 + 1) by omega, if_true,
    show (0 : Nat) ≤ 0 by omega, show ¬ (0 ≥ 1) by omega, show (0 : Nat) ≤ 1 by omega,
    show (1 : Nat) ≤ 1 by omega, Nat.sub_zero, Nat.sub_self, show ¬ ((1 : Nat) ≤ 0) by omega, if_false,
    show i + (1 + 1) - 1 = i + 1 by omega, show i + (1 + 1) = i + 2 by omega, Int.mul_zero, Int.sub_zero]
  grind

theorem cm_add1 (N i c : Nat) : cm (N + 1) i (c + 1) = cm N i c + 1 := by
  unfold cm
  by_cases h : c + 1 < N
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]; omega

/-- expansion along the first column when it holds only the leading coefficient of the first `G` row -/
theorem sres_expand (a b : Nat) (R G : Nat → Int) (i : Nat) (hR : R 0 = 0) (hab : 1 ≤ a + b) :
    sres a (b + 1) R G i = (-1) ^ a * G 0 * sres a b (fun c => R (c + 1)) G i := by
  unfold sres
  rw [show a + (b + 1) = (a + b) + 1 by omega]
  have h0 : cm (a + b + 1) i 0 = 0 := by unfold cm; rw [if_pos (by omega)]
  rw [det_col_single (a + b) a _ (by omega) (fun r hr hra => by
    simp only [mat, sylRows, h0]
    by_cases h : r < a
    · simp only [h, if_true, sh]; split
      · rw [show 0 - r = 0 by omega]; exact hR
      · rfl
    · simp only [h, if_false, sh]; rw [if_neg (by omega)])]
  congr 1
  · simp [mat, sylRows, h0, sh]
  · apply det_congr
    intro r c hr hc
    simp only [minor, mat, sylRows]
    rw [show c + 1 = c + 1 from rfl, cm_add1]
    generalize cm (a + b) i c = x
    by_cases h : r < a
    · simp only [h, if_true, sh]
      by_cases h2 : r ≤ x
      · rw [if_pos (by omega), if_pos h2, show x + 1 - r = x - r + 1 by omega]
      · by_cases h3 : r = x + 1
        · rw [if_pos (by omega), if_neg h2, show x + 1 - r = 0 by omega, hR]
        · rw [if_neg (by omega), if_neg h2]
    · simp only [h, if_false, show ¬ (r + 1 < a) by omega, sh]
      by_cases h2 : r - a ≤ x
      · rw [if_pos (by omega), if_pos h2, show x + 1 - (r + 1 - a) = x - (r - a) by omega]
      · rw [if_neg (by omega), if_neg h2]

/-- `e` expansions -/
theorem sres_expand_iter (a b : Nat) (G : Nat → Int) (i : Nat) (hab : 1 ≤ a + b) :
    ∀ (e : Nat) (R : Nat → Int), (∀ c, c < e → R c = 0) →
    sres a (b + e) R G i = ((-1) ^ a * G 0) ^ e * sres a b (fun c => R (c + e)) G i := by
  intro e
  induction e with
  | zero => intro R _; simp
  | succ e ih =>
    intro R hR
    rw [show b + (e + 1) = (b + e) + 1 by omega,
      sres_expand a (b + e) R G i (hR 0 (by omega)) (by omega),
      ih (fun c => R (c + 1)) (fun c hc => hR (c + 1) (by omega)), Int.pow_succ]
    have : (fun c => (fun c => R (c + 1)) (c + e)) = (fun c => R (c + (e + 1))) := by
      funext c; exact congrArg R (by omega)
    rw [this]
    generalize sres a b (fun c => R (c + (e + 1))) G i = X
    generalize ((-1 : Int) ^ a * G 0) ^ e = Y
    grind

theorem pow_swap (x : Int) (m n : Nat) : (x ^ m) ^ n = (x ^ n) ^ m := by
  rw [← Int.pow_mul, ← Int.pow_mul, Nat.mul_comm]

/-- the two layouts agree: `a + 1` rows of `P` then `a` rows of `G`, or `a` rows of `G` then `a + 1` rows of `P` -/
theorem sres_swap (a : Nat) (P G : Nat → Int) (i : Nat) : sres (a + 1) a P G i = sres a (a + 1) G P i := by
  unfold sres
  have hs := det_blockSwap (a + 1) a (mat (sylRows (a + 1) P G) (a + 1 + a) i)
  rw [pow_swap, neg_one_pow_pow, Int.one_mul] at hs
  rw [← hs, show a + (a + 1) = a + 1 + a by omega]
  apply det_congr
  intro r c hr hc
  simp only [mat, sylRows]
  by_cases h : r < a
  · simp [h, show ¬ (a + 1 + r < a + 1) by omega]
  · simp [h, show r - a < a + 1 by omega]

/-! The elimination as row operations: stage `t`, rows `r < u` already at stage `t + 1`. -/

def rowsP (a : Nat) (F G : Nat → Int) (t u r : Nat) : Nat → Int :=
  if r < a + 1 then sh r (if r < u then pelim G (t + 1) F else pelim G t F) else sh (r - (a + 1)) G

theorem sh_pstep (u t x : Nat) (G P : Nat → Int) :
    sh u (pstep G t P) x = G 0 * sh u P x + ((-(P t)) * sh (u + t) G x + 0) := by
  unfold sh pstep
  by_cases h : u ≤ x
  · rw [if_pos h, if_pos h]
    by_cases h2 : u + t ≤ x
    · rw [if_pos h2]; unfold sh; rw [if_pos (by omega), show x - u - t = x - (u + t) by omega]; grind
    · rw [if_neg h2]; unfold sh; rw [if_neg (by omega)]; simp
  · rw [if_neg h, if_neg h, if_neg (by omega)]; simp

theorem stage_step (a δ t u i : Nat) (F G : Nat → Int) (hu : u < a + 1) (ht : t ≤ δ) :
    det (a + 1 + (a + 1 + δ)) (mat (rowsP a F G t (u + 1)) (a + 1 + (a + 1 + δ)) i)
      = G 0 * det (a + 1 + (a + 1 + δ)) (mat (rowsP a F G t u) (a + 1 + (a + 1 + δ)) i) := by
  have e : mat (rowsP a F G t (u + 1)) (a + 1 + (a + 1 + δ)) i
      = updRow (mat (rowsP a F G t u) (a + 1 + (a + 1 + δ)) i) u (fun c =>
          G 0 * mat (rowsP a F G t u) (a + 1 + (a + 1 + δ)) i u c
          + ((-(pelim G t F t)) * mat (rowsP a F G t u) (a + 1 + (a + 1 + δ)) i (a + 1 + (u + t)) c
          + 0)) := by
    funext r c
    simp only [updRow, mat, rowsP]
    by_cases hr : r = u
    · subst hr
      simp only [hu, show r < r + 1 by omega, show ¬ (r < r) by omega, if_true, if_false,
        show ¬ (a + 1 + (r + t) < a + 1) by omega, show a + 1 + (r + t) - (a + 1) = r + t by omega]
      exact sh_pstep r t _ G (pelim G t F)
    · rw [if_neg hr]
      by_cases h1 : r < a + 1
      · by_cases h2 : r < u
        · simp [h1, h2, show r < u + 1 by omega]
        · simp [h1, h2, show ¬ (r < u + 1) by omega]
      · simp [h1]
  rw [e]
  exact det_comb1 _ _ u (a + 1 + (u + t)) _ _ (by omega) (by omega) (by omega)

theorem stage_full (a δ t i : Nat) (F G : Nat → Int) (ht : t ≤ δ) :
    det (a + 1 + (a + 1 + δ)) (mat (rowsP a F G (t + 1) 0) (a + 1 + (a + 1 + δ)) i)
      = G 0 ^ (a + 1) * det (a + 1 + (a + 1 + δ)) (mat (rowsP a F G t 0) (a + 1 + (a + 1 + δ)) i) := by
  have it := det_iter (a + 1 + (a + 1 + δ)) (a + 1)
    (fun u => mat (rowsP a F G t u) (a + 1 + (a + 1 + δ)) i) (G 0)
    (fun u hu => stage_step a δ t u i F G hu ht)
  have e : rowsP a F G (t + 1) 0 = rowsP a F G t (a + 1) := by
    funext r; simp only [rowsP]
    by_cases h : r < a + 1
    · simp [h]
    · simp [h]
  rw [e]; exact it

/-- the structure lemma for any degree gap `δ` (no hypotheses) -/
theorem sres_gap (δ a : Nat) (F G : Nat → Int) (i : Nat) :
    (G 0 ^ (a + 1)) ^ (δ + 1) * sres (a + 1) (a + 1 + δ) F G i
      = ((-1) ^ (a + 1) * G 0) ^ (δ + 1) * sres a (a + 1) G (premG δ F G) i := by
  have it := det_iter (a + 1 + (a + 1 + δ)) (δ + 1)
    (fun t => mat (rowsP a F G t 0) (a + 1 + (a + 1 + δ)) i) (G 0 ^ (a + 1))
    (fun t ht => stage_full a δ t i F G (by omega))
  have e0 : rowsP a F G 0 0 = sylRows (a + 1) F G := by
    funext r; simp only [rowsP, sylRows]
    by_cases h : r < a + 1
    · simp [h, pelim]
    · simp [h]
  have e1 : rowsP a F G (δ + 1) 0 = sylRows (a + 1) (pelim G (δ + 1) F) G := by
    funext r; simp only [rowsP, sylRows]
    by_cases h : r < a + 1
    · simp [h]
    · simp [h]
  simp only [e0, e1] at it
  have hx := sres_expand_iter (a + 1) a G i (by omega) (δ + 1) (pelim G (δ + 1) F)
    (fun c hc => pelim_zero G F (δ + 1) c hc)
  unfold sres at hx ⊢
  rw [show a + 1 + (a + (δ + 1)) = a + 1 + (a + 1 + δ) by omega] at hx
  rw [← it, hx]
  congr 1
  have hs := sres_swap a (fun c => pelim G (δ + 1) F (c + (δ + 1))) G i
  unfold sres at hs
  rw [hs]
  rfl

/-- `δ = 1` recovers the structure lemma `sres_prem'` -/
example (a : Nat) (F G : Nat → Int) (i : Nat) :
    (G 0 ^ (a + 1)) ^ 2 * sres (a + 1) (a + 2) F G i = G 0 ^ 2 * sres a (a + 1) G (Q F G) i := by
  have h := sres_gap 1 a F G i
  have hsq : ((-1 : Int) ^ (a + 1)) ^ (1 + 1) = 1 := by rw [Int.pow_succ, Int.pow_one, neg_one_sq]
  rw [premG_one, Int.mul_pow, hsq, Int.one_mul] at h
  exact h

end SubresLib
