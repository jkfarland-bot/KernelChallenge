module

public import CALib.CTF_Theorems

@[expose] public section

/-! Verifier (seat A1, r25): scope of `CTF.window_general` (R-025).

1. `window_hS_impossible`: if the rule maps (0,0,0) to 1 (odd Wolfram number), no `S : Nat → Nat`
   satisfies the step hypothesis `hS` of `window_general` (it would set every bit `p ≥ s0`), so the
   theorem says nothing about such rules.
2. `window_bounded`: the same window with the step only required to be exact on `s0 ≤ p < N`
   (e.g. a complement masked to `N` bits); this covers every elementary rule. Proof: the proof of
   `window_general`, unchanged except for the extra bound. -/
namespace CTF

theorem window_hS_impossible (R : Bool → Bool → Bool → Bool) (hR : R false false false = true)
    (s0 : Nat) (S : Nat → Nat)
    (hS : ∀ W p, s0 ≤ p → (S W).testBit p = R (W.testBit (p - 1)) (W.testBit p) (W.testBit (p + 1))) :
    False := by
  have h := hS 0 (s0 + S 0) (by omega)
  simp only [Nat.zero_testBit, hR] at h
  have hl : S 0 < 2 ^ (s0 + S 0) :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow hl] at h
  exact Bool.false_ne_true h

theorem window_bounded (R : Bool → Bool → Bool → Bool) (S : Nat → Nat) (s0 : Nat) (hs0 : 1 ≤ s0)
    (o N T : Nat)
    (hS : ∀ W p, s0 ≤ p → p < N → (S W).testBit p = R (W.testBit (p - 1)) (W.testBit p) (W.testBit (p + 1)))
    (w : Nat) (hw : 1 ≤ w) (cells : Nat → Nat → Bool)
    (hcells : ∀ t i, i < w →
      cells (t + 1) i = R (cells t ((i + w - 1) % w)) (cells t (i % w)) (cells t ((i + 1) % w)))
    (hT : ∀ p < N, T.testBit p = cells 0 ((p + o) % w)) :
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
    rw [iter_succ', hS _ p hp (by omega), ih p (by omega) (by omega), ih (p + 1) (by omega) (by omega),
      ih (p - 1) (by omega) (by omega), hcells t _ (Nat.mod_lt _ (by omega)), e1, e2, e3]

/-- `window_general` is the special case of `window_bounded` (a check that nothing was lost). -/
theorem window_general_of_bounded (R : Bool → Bool → Bool → Bool) (S : Nat → Nat) (s0 : Nat) (hs0 : 1 ≤ s0)
    (hS : ∀ W p, s0 ≤ p → (S W).testBit p = R (W.testBit (p - 1)) (W.testBit p) (W.testBit (p + 1)))
    (w : Nat) (hw : 1 ≤ w) (cells : Nat → Nat → Bool)
    (hcells : ∀ t i, i < w →
      cells (t + 1) i = R (cells t ((i + w - 1) % w)) (cells t (i % w)) (cells t ((i + 1) % w)))
    (o N T : Nat) (hT : ∀ p < N, T.testBit p = cells 0 ((p + o) % w)) :
    ∀ t p, s0 * t ≤ p → p + t < N → (iter S t T).testBit p = cells t ((p + o) % w) :=
  window_bounded R S s0 hs0 o N T (fun W p h _ => hS W p h) w hw cells hcells hT

/-- A masked strict step for rule 1 (odd: (0,0,0) ↦ 1) exists and satisfies the bounded hypothesis:
`S W = not (W<<<1 or W or W>>>1)` within `N` bits; checked here at one instance by kernel evaluation. -/
example : let N := 12; let R : Bool → Bool → Bool → Bool := fun l c r => !(l || c || r)
    let S : Nat → Nat := fun W => ((W <<< 1) ||| W ||| (W >>> 1)) ^^^ (2 ^ N - 1)
    let W : Nat := 0b100110010110
    ∀ p, p < N → 1 ≤ p → (S W).testBit p = R (W.testBit (p - 1)) (W.testBit p) (W.testBit (p + 1)) := by
  decide

end CTF

#print axioms CTF.window_hS_impossible
#print axioms CTF.window_bounded
#print axioms CTF.window_general_of_bounded
