module

public import SubresLib.Subres
public import SubresLib.Bareiss
public import SubresLib.Poly

@[expose] public section

/-!
# SubresLib.Generic: the fundamental theorem and Sylvester's identity without side conditions

* `sres_rel_free`: `prem(S_j, S_(j+1)) = lc(S_j)^2 * S_(j+2)` for the subresultants
  `S_t = sres t (t+1) F G` of ANY `F`, `G` (degree drop one), no nonzero hypotheses.
* `sylvester_free`: Sylvester's identity `D M (k+1) i j * prevP M k = D M k k k * D M k i j -
  D M k i k * D M k k j` for any integer matrix, `k < i`, `k < j`.

Method (identity principle, `Poly.lean`): move the data along the line `x ↦ B + x * (data - B)`
through a base point `B` whose pivots are all `1` (the identity matrix for Sylvester; the pair of
Fibonacci-type polynomials `fibP (j+1)`, `fibP j` for subresultants, whose chain is
`fibP j, fibP (j-1), ..`). Along the line every pivot is `≡ 1 (mod x)`, hence nonzero for
`x ≥ 2`, so the phase-1 theorems give the identity there; both sides are polynomial functions of
`x`, so they agree everywhere, in particular at `x = 1`, which is the data.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubresLib

/-! Polynomial dependence of `sres` and `Q` on the coefficients. -/

theorem IsPoly_sh (q c : Nat) (F : Int → Nat → Int) (hF : ∀ k, IsPoly (fun x => F x k)) :
    IsPoly (fun x => sh q (F x) c) := by
  unfold sh
  exact IsPoly_ite (q ≤ c) _ _ (hF _) (IsPoly_const 0)

theorem IsPoly_sres (a b i : Nat) (F G : Int → Nat → Int) (hF : ∀ k, IsPoly (fun x => F x k))
    (hG : ∀ k, IsPoly (fun x => G x k)) : IsPoly (fun x => sres a b (F x) (G x) i) := by
  unfold sres
  apply IsPoly_det
  intro r c _ _
  unfold mat sylRows
  by_cases h : r < a
  · simp only [h, if_true]; exact IsPoly_sh _ _ _ hF
  · simp only [h, if_false]; exact IsPoly_sh _ _ _ hG

theorem IsPoly_Q (A B : Int → Nat → Int) (hA : ∀ k, IsPoly (fun x => A x k))
    (hB : ∀ k, IsPoly (fun x => B x k)) (j : Nat) : IsPoly (fun x => Q (A x) (B x) j) := by
  unfold Q
  refine IsPoly_sub _ _ (IsPoly_sub _ _ ?_ ?_) ?_
  · exact IsPoly_mul _ _ (IsPoly_pow _ (hB 0) 2) (hA _)
  · exact IsPoly_mul _ _ (IsPoly_mul _ _ (hB 0) (hA 0)) (hB _)
  · exact IsPoly_mul _ _ (IsPoly_sub _ _ (IsPoly_mul _ _ (hB 0) (hA 1)) (IsPoly_mul _ _ (hA 0) (hB 1)))
      (hB _)

/-- along a line, the `sres` determinants are congruent to the base point's modulo `x` -/
theorem sres_modeq (a b i : Nat) (F G F0 G0 : Nat → Int) (x : Int) :
    x ∣ sres a b (fun k => F0 k + x * (F k - F0 k)) (fun k => G0 k + x * (G k - G0 k)) i
      - sres a b F0 G0 i := by
  unfold sres
  apply det_modeq
  intro r c _ _
  unfold mat sylRows sh
  split <;> dsimp only <;> split <;> first | exact dvd_line _ _ _ | exact ⟨0, by simp⟩

/-! The base point: Fibonacci-type polynomials `U_0 = U_1 = 1` (as leading-first coefficient
functions), `U_(k+2) = x U_(k+1) + U_k`; the pair `(U_(N+1), U_N)` has the normal chain `U_N, U_(N-1), ..`
with all leading coefficients `1`. -/

/-- `fibP k`: coefficients (highest first) of `U_k`, where `U_0 = 1`, `U_1 = x`, `U_(k+2) = x U_(k+1) + U_k` -/
def fibP : Nat → Nat → Int
  | 0 => fun i => if i = 0 then 1 else 0
  | 1 => fun i => if i = 0 then 1 else 0
  | k + 2 => fun i => fibP (k + 1) i + (if 2 ≤ i then fibP k (i - 2) else 0)

theorem fibP_zero : ∀ k, fibP k 0 = 1
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by simp only [fibP]; rw [fibP_zero (k + 1)]; simp

theorem fibP_one : ∀ k, fibP k 1 = 0
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by simp only [fibP]; rw [fibP_one (k + 1)]; simp

theorem Q_fibP (k : Nat) : Q (fibP (k + 2)) (fibP (k + 1)) = fibP k := by
  funext j
  simp only [Q, fibP_zero, fibP_one]
  conv => lhs; rw [fibP]
  simp only [show 2 ≤ j + 2 by omega, if_true, Nat.add_sub_cancel]
  simp only [Int.one_pow, Int.one_mul, Int.mul_zero, Int.sub_self, Int.zero_mul, Int.sub_zero]
  omega

/-- the subresultants of the base pair: `sres_t(U_(k+t+1), U_(k+t)) = U_k` -/
theorem sres_fibP : ∀ (t k i : Nat), sres t (t + 1) (fibP (k + t + 1)) (fibP (k + t)) i = fibP k i := by
  intro t
  induction t with
  | zero => intro k i; rw [sres_top 0]; simp
  | succ t ih =>
    intro k i
    have e := sres_prem' t (fibP (k + (t + 1) + 1)) (fibP (k + (t + 1))) i
    rw [fibP_zero, show k + (t + 1) + 1 = (k + t) + 2 by omega, show k + (t + 1) = (k + t) + 1 by omega,
      Q_fibP] at e
    simp only [Int.one_pow, Int.one_mul] at e
    rw [show k + (t + 1) + 1 = (k + t) + 2 by omega, show k + (t + 1) = (k + t) + 1 by omega, e, ih k i]

/-- the fundamental theorem of subresultants (degree drop one) with no hypotheses:
`prem(S_j, S_(j+1)) = lc(S_j)^2 * S_(j+2)`, `S_t = sres t (t+1) F G` -/
theorem sres_rel_free (j : Nat) (F G : Nat → Int) (i : Nat) :
    Q (sres j (j + 1) F G) (sres (j + 1) (j + 2) F G) i
      = (sres j (j + 1) F G 0) ^ 2 * sres (j + 2) (j + 3) F G i := by
  -- the line through the base pair `(fibP (j+1), fibP j)` and `(F, G)`
  let Fx : Int → Nat → Int := fun x k => fibP (j + 1) k + x * (F k - fibP (j + 1) k)
  let Gx : Int → Nat → Int := fun x k => fibP j k + x * (G k - fibP j k)
  have hF : ∀ k, IsPoly (fun x => Fx x k) := fun k =>
    IsPoly_add _ _ (IsPoly_const _) (IsPoly_mul _ _ IsPoly_id (IsPoly_const _))
  have hG : ∀ k, IsPoly (fun x => Gx x k) := fun k =>
    IsPoly_add _ _ (IsPoly_const _) (IsPoly_mul _ _ IsPoly_id (IsPoly_const _))
  have hS : ∀ a b, ∀ k, IsPoly (fun x => sres a b (Fx x) (Gx x) k) := fun a b k =>
    IsPoly_sres a b k Fx Gx hF hG
  let f : Int → Int := fun x =>
    Q (sres j (j + 1) (Fx x) (Gx x)) (sres (j + 1) (j + 2) (Fx x) (Gx x)) i
      - (sres j (j + 1) (Fx x) (Gx x) 0) ^ 2 * sres (j + 2) (j + 3) (Fx x) (Gx x) i
  have hf : IsPoly f :=
    IsPoly_sub _ _ (IsPoly_Q (fun x => sres j (j + 1) (Fx x) (Gx x))
        (fun x => sres (j + 1) (j + 2) (Fx x) (Gx x)) (hS _ _) (hS _ _) i)
      (IsPoly_mul _ _ (IsPoly_pow _ (hS _ _ 0) 2) (hS _ _ i))
  have hv : ∀ x, 2 ≤ x → f x = 0 := by
    intro x hx
    have hlc : ∀ t, t ≤ j → sres t (t + 1) (Fx x) (Gx x) 0 ≠ 0 := by
      intro t ht
      apply ne_zero_of_dvd_sub_one _ x hx
      have base : sres t (t + 1) (fibP (j + 1)) (fibP j) 0 = 1 := by
        have := sres_fibP t (j - t) 0
        rw [show j - t + t + 1 = j + 1 by omega, show j - t + t = j by omega, fibP_zero] at this
        exact this
      have := sres_modeq t (t + 1) 0 F G (fibP (j + 1)) (fibP j) x
      rw [base] at this
      exact this
    show _ - _ = 0
    rw [sres_rel j (Fx x) (Gx x) hlc i]; simp
  have h1 := IsPoly_vanish f hf 2 hv 1
  have eF : Fx 1 = F := by funext k; show _ + 1 * _ = _; omega
  have eG : Gx 1 = G := by funext k; show _ + 1 * _ = _; omega
  have : f 1 = Q (sres j (j + 1) F G) (sres (j + 1) (j + 2) F G) i
      - (sres j (j + 1) F G 0) ^ 2 * sres (j + 2) (j + 3) F G i := by
    show _ - _ = _; rw [eF, eG]
  omega

/-- exact division with no hypotheses -/
theorem sres_dvd_free (j : Nat) (F G : Nat → Int) (i : Nat) :
    (sres j (j + 1) F G 0) ^ 2 ∣ Q (sres j (j + 1) F G) (sres (j + 1) (j + 2) F G) i :=
  ⟨_, sres_rel_free j F G i⟩

/-! Sylvester's identity without hypotheses: the base point is the identity matrix. -/

theorem D_idM (t : Nat) : D idM t t t = 1 := by
  unfold D
  rw [det_congr (t + 1) (Sub idM t t t) idM (fun r c hr hc => by
    have h1 : (if r < t then r else t) = r := by split <;> omega
    have h2 : (if c < t then c else t) = c := by split <;> omega
    simp only [Sub]; rw [h1, h2]), det_one]

theorem IsPoly_D (M : Int → Nat → Nat → Int) (hM : ∀ r c, IsPoly (fun x => M x r c)) (k i j : Nat) :
    IsPoly (fun x => D (M x) k i j) := by
  unfold D
  exact IsPoly_det _ _ (fun r c _ _ => by unfold Sub; exact hM _ _)

theorem IsPoly_prevP (M : Int → Nat → Nat → Int) (hM : ∀ r c, IsPoly (fun x => M x r c)) (k : Nat) :
    IsPoly (fun x => prevP (M x) k) := by
  cases k with
  | zero => exact IsPoly_const 1
  | succ k => exact IsPoly_D M hM k k k

/-- Sylvester's determinant identity (the Bareiss step) for any integer matrix -/
theorem sylvester_free (k : Nat) (M : Nat → Nat → Int) (i j : Nat) (hi : k < i) (hj : k < j) :
    D M (k + 1) i j * prevP M k = D M k k k * D M k i j - D M k i k * D M k k j := by
  let Mx : Int → Nat → Nat → Int := fun x r c => idM r c + x * (M r c - idM r c)
  have hM : ∀ r c, IsPoly (fun x => Mx x r c) := fun r c =>
    IsPoly_add _ _ (IsPoly_const _) (IsPoly_mul _ _ IsPoly_id (IsPoly_const _))
  let f : Int → Int := fun x => D (Mx x) (k + 1) i j * prevP (Mx x) k
    - (D (Mx x) k k k * D (Mx x) k i j - D (Mx x) k i k * D (Mx x) k k j)
  have hf : IsPoly f :=
    IsPoly_sub _ _ (IsPoly_mul _ _ (IsPoly_D _ hM _ _ _) (IsPoly_prevP _ hM _))
      (IsPoly_sub _ _ (IsPoly_mul _ _ (IsPoly_D _ hM _ _ _) (IsPoly_D _ hM _ _ _))
        (IsPoly_mul _ _ (IsPoly_D _ hM _ _ _) (IsPoly_D _ hM _ _ _)))
  have hv : ∀ x, 2 ≤ x → f x = 0 := by
    intro x hx
    have hlm : ∀ t, t < k → D (Mx x) t t t ≠ 0 := by
      intro t _
      apply ne_zero_of_dvd_sub_one _ x hx
      have := det_modeq (t + 1) (Sub (Mx x) t t t) (Sub idM t t t) x
        (fun r c _ _ => by unfold Sub; exact dvd_line _ _ _)
      have e := D_idM t
      unfold D at e ⊢
      rw [e] at this
      exact this
    show _ - _ = 0
    rw [sylvester k (Mx x) i j hi hj hlm]; simp
  have h1 := IsPoly_vanish f hf 2 hv 1
  have eM : Mx 1 = M := by funext r c; show _ + 1 * _ = _; omega
  have : f 1 = D M (k + 1) i j * prevP M k - (D M k k k * D M k i j - D M k i k * D M k k j) := by
    show _ - _ = _; rw [eM]
  omega

end SubresLib
