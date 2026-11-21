module

public import SubresLib.Det

@[expose] public section

/-!
# SubresLib.Poly: polynomial functions `Int → Int` and the identity principle

`PolyD d f` says that the `(d+1)`-th finite difference of `f : Int → Int` vanishes (so `f` is a
polynomial function of degree at most `d`); `IsPoly f` is `∃ d, PolyD d f`. Main facts:
* closure: constants, the identity, `+`, `-`, `*`, powers, finite sums `sumTo`, `if` on a fixed
  condition (`IsPoly_const` .. `IsPoly_ite`);
* `IsPoly_det`: the determinant of a matrix whose entries are polynomial functions of `x` is one;
* `IsPoly_vanish` (identity principle): a polynomial function that vanishes for all `x ≥ T`
  vanishes everywhere;
* `det_modeq`: entrywise congruence modulo `q` gives congruent determinants;
* `ne_zero_of_dvd_sub_one`: `v ≡ 1 (mod q)` with `q ≥ 2` gives `v ≠ 0`.
These are the tools for removing nonzero hypotheses: perturb the data along a line
`x ↦ base + x * (data - base)` through a base point whose pivots are `1`; the pivots along the line
are `≡ 1 (mod x)`, hence nonzero for `x ≥ 2`, and the identity at `x = 1` follows.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubresLib

/-- `f` has degree at most `d`: its `(d+1)`-th forward difference vanishes -/
def PolyD : Nat → (Int → Int) → Prop
  | 0, f => ∀ x, f x = f 0
  | d + 1, f => PolyD d (fun x => f (x + 1) - f x)

theorem PolyD_ext (d : Nat) (f g : Int → Int) (h : ∀ x, f x = g x) (hf : PolyD d f) : PolyD d g := by
  have : f = g := funext h
  subst this; exact hf

theorem PolyD_const : ∀ (d : Nat) (c : Int), PolyD d (fun _ => c) := by
  intro d
  induction d with
  | zero => intro c x; rfl
  | succ d ih =>
    intro c
    show PolyD d (fun x => c - c)
    exact PolyD_ext d _ _ (fun x => by simp) (ih 0)

theorem PolyD_add : ∀ (d : Nat) (f g : Int → Int), PolyD d f → PolyD d g →
    PolyD d (fun x => f x + g x) := by
  intro d
  induction d with
  | zero => intro f g hf hg x; show f x + g x = f 0 + g 0; rw [hf x, hg x]
  | succ d ih =>
    intro f g hf hg
    show PolyD d (fun x => (f (x + 1) + g (x + 1)) - (f x + g x))
    exact PolyD_ext d _ _ (fun x => by omega) (ih _ _ hf hg)

theorem PolyD_smul : ∀ (d : Nat) (c : Int) (f : Int → Int), PolyD d f → PolyD d (fun x => c * f x) := by
  intro d
  induction d with
  | zero => intro c f hf x; show c * f x = c * f 0; rw [hf x]
  | succ d ih =>
    intro c f hf
    show PolyD d (fun x => c * f (x + 1) - c * f x)
    exact PolyD_ext d _ _ (fun x => by rw [Int.mul_sub]) (ih c _ hf)

theorem PolyD_succ : ∀ (d : Nat) (f : Int → Int), PolyD d f → PolyD (d + 1) f := by
  intro d
  induction d with
  | zero =>
    intro f hf
    show ∀ x, f (x + 1) - f x = f (0 + 1) - f 0
    intro x; rw [hf (x + 1), hf x, hf (0 + 1)]
  | succ d ih => intro f hf; exact ih _ hf

theorem PolyD_le (d e : Nat) (f : Int → Int) (h : d ≤ e) (hf : PolyD d f) : PolyD e f := by
  obtain ⟨k, rfl⟩ : ∃ k, e = d + k := ⟨e - d, by omega⟩
  clear h
  induction k with
  | zero => exact hf
  | succ k ih => exact PolyD_succ _ _ ih

theorem PolyD_shift : ∀ (d : Nat) (f : Int → Int), PolyD d f → PolyD d (fun x => f (x + 1)) := by
  intro d
  induction d with
  | zero => intro f hf x; show f (x + 1) = f (0 + 1); rw [hf (x + 1), hf (0 + 1)]
  | succ d ih => intro f hf; exact ih _ hf

theorem PolyD_mul : ∀ (a b : Nat) (f g : Int → Int), PolyD a f → PolyD b g →
    PolyD (a + b) (fun x => f x * g x) := by
  intro a
  induction a with
  | zero =>
    intro b f g hf hg
    rw [Nat.zero_add]
    exact PolyD_ext b _ _ (fun x => by rw [hf x]) (PolyD_smul b (f 0) g hg)
  | succ a iha =>
    intro b
    induction b with
    | zero =>
      intro f g hf hg
      exact PolyD_ext _ _ _ (fun x => by rw [hg x, Int.mul_comm]) (PolyD_smul _ (g 0) f hf)
    | succ b ihb =>
      intro f g hf hg
      rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by omega]
      show PolyD (a + b + 1) (fun x => f (x + 1) * g (x + 1) - f x * g x)
      have h1 := iha (b + 1) (fun x => f (x + 1) - f x) (fun x => g (x + 1)) hf
        (PolyD_shift _ _ hg)
      have h2 := ihb f (fun x => g (x + 1) - g x) hf hg
      rw [show a + (b + 1) = a + b + 1 by omega] at h1
      rw [show a + 1 + b = a + b + 1 by omega] at h2
      exact PolyD_ext _ _ _ (fun x => by rw [Int.sub_mul, Int.mul_sub]; omega) (PolyD_add _ _ _ h1 h2)

/-- `f (x + 1) = f x` everywhere makes `f` constant -/
theorem const_of_step (f : Int → Int) (h : ∀ x, f (x + 1) = f x) (x y : Int) : f x = f y := by
  have up : ∀ (n : Nat) (z : Int), f (z + n) = f z := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [show z + ((n + 1 : Nat) : Int) = (z + n) + 1 by omega, h, ih]
  by_cases hxy : y ≤ x
  · rw [show x = y + ((x - y).toNat : Int) by omega, up]
  · rw [show y = x + ((y - x).toNat : Int) by omega, up]

/-- identity principle: a polynomial function vanishing on `[T, ∞)` vanishes everywhere -/
theorem PolyD_vanish : ∀ (d : Nat) (f : Int → Int), PolyD d f → ∀ T : Int, (∀ x, T ≤ x → f x = 0) →
    ∀ x, f x = 0 := by
  intro d
  induction d with
  | zero => intro f hf T h x; rw [hf x, ← hf T]; exact h T (Int.le_refl T)
  | succ d ih =>
    intro f hf T h x
    have hd := ih _ hf T (fun y hy => by
      show f (y + 1) - f y = 0
      rw [h y hy, h (y + 1) (by omega)]; rfl)
    have hc := const_of_step f (fun y => by have := hd y; omega) x T
    rw [hc]; exact h T (Int.le_refl T)

/-- `f` is a polynomial function -/
def IsPoly (f : Int → Int) : Prop := ∃ d, PolyD d f

theorem IsPoly_ext (f g : Int → Int) (h : ∀ x, f x = g x) (hf : IsPoly f) : IsPoly g := by
  have : f = g := funext h
  subst this; exact hf

theorem IsPoly_const (c : Int) : IsPoly (fun _ => c) := ⟨0, PolyD_const 0 c⟩

theorem IsPoly_id : IsPoly (fun x => x) :=
  ⟨1, show PolyD 0 (fun x => (x + 1) - x) from
    PolyD_ext 0 (fun _ => 1) _ (fun x => by omega) (PolyD_const 0 1)⟩

theorem IsPoly_add (f g : Int → Int) (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, PolyD_add _ _ _ (PolyD_le a _ f (by omega) ha) (PolyD_le b _ g (by omega) hb)⟩

theorem IsPoly_mul (f g : Int → Int) (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x * g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, PolyD_mul a b f g ha hb⟩

theorem IsPoly_neg (f : Int → Int) (hf : IsPoly f) : IsPoly (fun x => - f x) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, PolyD_ext _ _ _ (fun x => by omega) (PolyD_smul a (-1) f ha)⟩

theorem IsPoly_sub (f g : Int → Int) (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x - g x) :=
  IsPoly_ext _ _ (fun x => by omega) (IsPoly_add _ _ hf (IsPoly_neg g hg))

theorem IsPoly_pow (f : Int → Int) (hf : IsPoly f) : ∀ n : Nat, IsPoly (fun x => f x ^ n) := by
  intro n
  induction n with
  | zero => exact IsPoly_ext _ _ (fun x => by simp) (IsPoly_const 1)
  | succ n ih => exact IsPoly_ext _ _ (fun x => (Int.pow_succ _ _).symm) (IsPoly_mul _ _ ih hf)

theorem IsPoly_ite (p : Prop) [Decidable p] (f g : Int → Int) (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun x => if p then f x else g x) := by
  by_cases h : p
  · exact IsPoly_ext _ _ (fun x => by simp [h]) hf
  · exact IsPoly_ext _ _ (fun x => by simp [h]) hg

theorem IsPoly_sumTo : ∀ (m : Nat) (g : Nat → Int → Int), (∀ k, k < m → IsPoly (g k)) →
    IsPoly (fun x => sumTo m (fun k => g k x)) := by
  intro m
  induction m with
  | zero => intro g _; exact IsPoly_const 0
  | succ m ih =>
    intro g h
    exact IsPoly_add _ _ (ih g (fun k hk => h k (by omega))) (h m (by omega))

theorem IsPoly_vanish (f : Int → Int) (hf : IsPoly f) (T : Int) (h : ∀ x, T ≤ x → f x = 0) (x : Int) :
    f x = 0 := by
  obtain ⟨d, hd⟩ := hf
  exact PolyD_vanish d f hd T h x

/-- the determinant of a matrix of polynomial functions is a polynomial function -/
theorem IsPoly_det : ∀ (n : Nat) (M : Int → Nat → Nat → Int),
    (∀ r c, r < n → c < n → IsPoly (fun x => M x r c)) → IsPoly (fun x => det n (M x)) := by
  intro n
  induction n with
  | zero => intro M _; exact IsPoly_const 1
  | succ n ih =>
    intro M h
    show IsPoly (fun x => sumTo (n + 1) (fun k => (-1) ^ k * M x k 0 * det n (minor (M x) k)))
    apply IsPoly_sumTo
    intro k hk
    apply IsPoly_mul
    · exact IsPoly_mul _ _ (IsPoly_const _) (h k 0 hk (by omega))
    · exact ih (fun x => minor (M x) k) (fun r c hr hc => h _ _ (by split <;> omega) (by omega))

/-! Congruences. -/

theorem dvd_sumTo (q : Int) : ∀ (m : Nat) (f : Nat → Int), (∀ k, k < m → q ∣ f k) → q ∣ sumTo m f := by
  intro m
  induction m with
  | zero => intro f _; exact ⟨0, by simp [sumTo]⟩
  | succ m ih =>
    intro f h
    obtain ⟨u, hu⟩ := ih f (fun k hk => h k (by omega))
    obtain ⟨v, hv⟩ := h m (by omega)
    exact ⟨u + v, by simp only [sumTo]; rw [hu, hv, Int.mul_add]⟩

theorem sumTo_sub (n : Nat) (f g : Nat → Int) :
    sumTo n f - sumTo n g = sumTo n (fun k => f k - g k) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo]; rw [← ih]; omega

/-- entrywise congruent matrices have congruent determinants -/
theorem det_modeq : ∀ (n : Nat) (M M' : Nat → Nat → Int) (q : Int),
    (∀ r c, r < n → c < n → q ∣ M r c - M' r c) → q ∣ det n M - det n M' := by
  intro n
  induction n with
  | zero => intro M M' q _; exact ⟨0, by simp [det]⟩
  | succ n ih =>
    intro M M' q h
    simp only [det]
    rw [sumTo_sub]
    apply dvd_sumTo
    intro k hk
    obtain ⟨u, hu⟩ := h k 0 hk (by omega)
    obtain ⟨v, hv⟩ := ih (minor M k) (minor M' k) q
      (fun r c hr hc => h _ _ (by split <;> omega) (by omega))
    have e1 : M k 0 = M' k 0 + q * u := by omega
    have e2 : det n (minor M k) = det n (minor M' k) + q * v := by omega
    refine ⟨(-1) ^ k * u * det n (minor M k) + (-1) ^ k * M' k 0 * v, ?_⟩
    rw [e1, e2]
    generalize det n (minor M' k) = D
    generalize M' k 0 = a
    generalize (-1 : Int) ^ k = s
    grind

theorem ne_zero_of_dvd_sub_one (v q : Int) (hq : 2 ≤ q) (h : q ∣ v - 1) : v ≠ 0 := by
  intro hv
  subst hv
  have h1 : q ∣ 1 := by
    obtain ⟨u, hu⟩ := h
    exact ⟨-u, by rw [Int.mul_neg, ← hu]; rfl⟩
  have := Int.le_of_dvd (by decide) h1
  omega

/-- along the line `x ↦ B + x * (A - B)`, an entry differs from the base `B` by a multiple of `x` -/
theorem dvd_line (x a b : Int) : x ∣ (b + x * (a - b)) - b := ⟨a - b, by omega⟩

end SubresLib
