module

public import SubresLib.Subres

@[expose] public section

/-
Interface for the polydisc exactness theorem (cycle c7). Core Lean only.
Polynomials are coefficient lists, highest degree first. `QtL f g` is the coefficient list of
prem(f, g) when deg g = deg f - 1: QtL f g i = g0^2 f(i+2) - g0 f0 g(i+2) - (g0 f1 - f0 g1) g(i+1).
A normal chain: S 0, S 1 arbitrary with lengths L and L - 1, every length drops by one, every
leading coefficient is nonzero, S 2 = prem(S 0, S 1) and lc(S j)^2 * S (j+2) = prem(S j, S (j+1))
for j >= 1. The theorem: every later pseudo-remainder is divisible by lc(S k)^2.
Prover A proves `nchain_exact` exactly as stated (it may add lemmas and definitions above it, but
must not change these definitions or the statement). Prover B uses it as a black box.
-/

def QtL (f g : List Int) (i : Nat) : Int :=
  (g.getD 0 0) ^ 2 * f.getD (i + 2) 0
    - (g.getD 0 0) * (f.getD 0 0) * g.getD (i + 2) 0
    - ((g.getD 0 0) * (f.getD 1 0) - (f.getD 0 0) * (g.getD 1 0)) * g.getD (i + 1) 0

structure NChain (S : Nat → List Int) (K : Nat) : Prop where
  len : ∀ j, j ≤ K + 1 → (S j).length + j = (S 0).length
  len1 : 2 ≤ (S 0).length
  lc_ne : ∀ j, j ≤ K + 1 → (S j).getD 0 0 ≠ 0
  first : K ≥ 1 → ∀ i, (S 2).getD i 0 = QtL (S 0) (S 1) i
  step : ∀ j, 1 ≤ j → j + 2 ≤ K + 1 → ∀ i,
    ((S j).getD 0 0) ^ 2 * (S (j + 2)).getD i 0 = QtL (S j) (S (j + 1)) i


/-! lib1: the polydisc theorem as a corollary of `SubresLib.chain_exact`. The block above (from the
docstring to `NChain`) is byte-identical to c7/shared/Interface.lean lines 1 to 24, and the statement
of `nchain_exact` below is identical to the interface's. -/

open SubresLib

theorem nchain_premChain (S : Nat → List Int) (K : Nat) (h : NChain S K) :
    PremChain (fun j => coef (S j)) K where
  lc_ne j _ hj := h.lc_ne j hj
  first hK i := h.first hK i
  step j h1 h2 i := h.step j h1 h2 i

theorem nchain_exact (S : Nat → List Int) (K : Nat) (h : NChain S K)
    (k : Nat) (hk : 1 ≤ k) (hK : k + 1 ≤ K + 1) (i : Nat) :
    ((S k).getD 0 0) ^ 2 ∣ QtL (S k) (S (k + 1)) i :=
  chain_exact _ K (nchain_premChain S K h) k hk hK i

/-- the Spec chain is the subresultant chain, as lists: `S t = sres_(deg S t)(S 0, S 1)` -/
theorem nchain_eq_sresL (S : Nat → List Int) (K : Nat) (h : NChain S K) (t : Nat)
    (h1 : 1 ≤ t) (hK : t ≤ K + 1) : S t = sresL (S 0) (S 1) ((S t).length - 1) := by
  have e := chain_eq_sres _ K (nchain_premChain S K h) t h1 hK
  have hpos : 0 < (S t).length := by
    have := h.lc_ne t hK
    cases hs : S t with
    | nil => rw [hs] at this; simp at this
    | cons a l => simp
  have l0 := h.len t hK
  have l1 := h.len 1 (by omega)
  apply List.ext_getElem
  · rw [sresL_length]; omega
  · intro i hi hi2
    have g1 : (S t)[i] = (S t).getD i 0 := by simp [List.getD, hi]
    have g2 := sresL_getD (S 0) (S 1) ((S t).length - 1) i (by omega)
    have g3 : (sresL (S 0) (S 1) ((S t).length - 1))[i]
        = (sresL (S 0) (S 1) ((S t).length - 1)).getD i 0 := by simp [List.getD, hi2]
    rw [g1, g3, g2]
    have e2 := congrFun e i
    simp only [coef] at e2
    rw [e2, show (S 1).length - 1 - ((S t).length - 1) = t - 1 by omega,
      show (S 0).length - 1 - ((S t).length - 1) = t by omega]
