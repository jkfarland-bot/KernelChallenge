module

public import SubresLib.Gap

@[expose] public section

/-!
# SubresLib.Defect: the first step of a defective subresultant chain

Index the subresultants of `(F, G)` (formal degrees `p + δ` and `p`, any `p`) by their number `a`
of `F` rows: `sres a (a + δ) F G = S_(p-a)`. So `S_p = sres 0 δ`, `S_(p-1) = sres 1 (1+δ)`, and
for `R = prem(F, G)` with exactly `k` leading zeros (actual degree `d = p - 1 - k`),
`S_d = sres (k+1) (k+1+δ)` and `S_(d-1) = sres (k+2) (k+2+δ)`.

`defect_top` (the general fundamental theorem at the top index `i = p`, any gaps `δ` and `k`):
if `lc(G) ≠ 0` (so `s_p = lc(G)^δ ≠ 0`) and `R` has `k` leading zeros, then
* `S_(p-1) = (-1)^(δ+1) R`;
* `S_t = 0` for `d < t < p - 1`;
* `s_p^k S_d = lc(S_(p-1))^k S_(p-1)↓` (`↓`: the actual-degree coefficients, `P↓ c = P (c + k)`);
* if `R_k ≠ 0`: `s_p^(k+2) S_(d-1) = (-1)^k prem(S_p, S_(p-1)↓)`.
All statements are for coefficient functions (no truncation assumed). Tools: `sres_expandF`
(an `F` row whose leading entry is the only one in column 0), `premG_scale` (homogeneity).
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubresLib

/-- expansion along the first column when the second polynomial starts with a zero -/
theorem sres_expandF (a b : Nat) (R G : Nat → Int) (i : Nat) (hG : G 0 = 0) (hab : 1 ≤ a + b) :
    sres (a + 1) b R G i = R 0 * sres a b R (fun c => G (c + 1)) i := by
  unfold sres
  rw [show a + 1 + b = (a + b) + 1 by omega]
  have h0 : cm (a + b + 1) i 0 = 0 := by unfold cm; rw [if_pos (by omega)]
  rw [det_col_single (a + b) 0 _ (by omega) (fun r hr hr0 => by
    simp only [mat, sylRows, h0]
    by_cases h : r < a + 1
    · simp only [h, if_true, sh]; rw [if_neg (by omega)]
    · simp only [h, if_false, sh]; split
      · rw [show 0 - (r - (a + 1)) = 0 by omega]; exact hG
      · rfl)]
  have e1 : mat (sylRows (a + 1) R G) (a + b + 1) i 0 0 = R 0 := by simp [mat, sylRows, h0, sh]
  rw [e1, Int.pow_zero, Int.one_mul]
  congr 1
  apply det_congr
  intro r c hr hc
  simp only [minor, mat, sylRows, show ¬ (r < 0) by omega, if_false]
  rw [cm_add1]
  generalize cm (a + b) i c = x
  by_cases h : r < a
  · simp only [h, show r + 1 < a + 1 by omega, if_true, sh]
    by_cases h2 : r ≤ x
    · rw [if_pos (by omega), if_pos h2, show x + 1 - (r + 1) = x - r by omega]
    · rw [if_neg (by omega), if_neg h2]
  · simp only [h, show ¬ (r + 1 < a + 1) by omega, if_false, sh]
    by_cases h2 : r - a ≤ x
    · rw [if_pos (by omega), if_pos h2, show x + 1 - (r + 1 - (a + 1)) = x - (r - a) + 1 by omega]
    · by_cases h3 : r - a = x + 1
      · rw [if_pos (by omega), if_neg h2, show x + 1 - (r + 1 - (a + 1)) = 0 by omega, hG]
      · rw [if_neg (by omega), if_neg h2]

theorem sres_expandF_iter (a b : Nat) (R : Nat → Int) (i : Nat) (hab : 1 ≤ a + b) :
    ∀ (e : Nat) (G : Nat → Int), (∀ c, c < e → G c = 0) →
    sres (a + e) b R G i = R 0 ^ e * sres a b R (fun c => G (c + e)) i := by
  intro e
  induction e with
  | zero => intro G _; simp
  | succ e ih =>
    intro G hG
    rw [show a + (e + 1) = (a + e) + 1 by omega,
      sres_expandF (a + e) b R G i (hG 0 (by omega)) (by omega),
      ih (fun c => G (c + 1)) (fun c hc => hG (c + 1) (by omega)), Int.pow_succ]
    have : (fun c => (fun c => G (c + 1)) (c + e)) = (fun c => G (c + (e + 1))) := by
      funext c; exact congrArg G (by omega)
    rw [this]
    generalize sres a b R (fun c => G (c + (e + 1))) i = X
    generalize R 0 ^ e = Y
    grind

theorem pelim_scale (A B : Nat → Int) (l m : Int) : ∀ t c,
    pelim (fun c => m * B c) t (fun c => l * A c) c = m ^ t * l * pelim B t A c := by
  intro t
  induction t with
  | zero => intro c; simp [pelim]
  | succ t ih =>
    intro c
    show m * B 0 * pelim _ t _ c - pelim _ t _ t * sh t (fun c => m * B c) c = _
    rw [ih c, ih t]
    show _ = m ^ (t + 1) * l * (B 0 * pelim B t A c - pelim B t A t * sh t B c)
    have hs : sh t (fun c => m * B c) c = m * sh t B c := by unfold sh; split <;> simp
    rw [hs, Int.pow_succ]
    generalize pelim B t A c = X
    generalize pelim B t A t = Y
    generalize sh t B c = Z
    generalize m ^ t = u
    grind

/-- homogeneity of the pseudo-remainder -/
theorem premG_scale (e : Nat) (A B : Nat → Int) (l m : Int) (c : Nat) :
    premG e (fun c => l * A c) (fun c => m * B c) c = l * m ^ (e + 1) * premG e A B c := by
  unfold premG
  rw [pelim_scale]
  grind

theorem neg_one_pow_add_two (n : Nat) : (-1 : Int) ^ (n + 2) = (-1) ^ n := by
  rw [Int.pow_succ, Int.pow_succ]; grind

/-- the first step of a (possibly defective) subresultant chain, any gaps -/
theorem defect_top (e k : Nat) (F G : Nat → Int) (hG : G 0 ≠ 0)
    (hR : ∀ c, c < k → premG (e + 1) F G c = 0) :
    -- `S_(p-1) = (-1)^(δ+1) prem(F, G)`, `δ = e + 1`
    (∀ c, sres 1 (1 + (e + 1)) F G c = (-1) ^ (e + 2) * premG (e + 1) F G c) ∧
    -- vanishing between `d` and `p - 1`
    (∀ a c, 2 ≤ a → a ≤ k → sres a (a + (e + 1)) F G c = 0) ∧
    -- `s_p^k S_d = lc(S_(p-1))^k S_(p-1)↓`
    (∀ c, (G 0 ^ (e + 1)) ^ k * sres (k + 1) (k + 1 + (e + 1)) F G c
      = (sres 1 (1 + (e + 1)) F G k) ^ k * sres 1 (1 + (e + 1)) F G (c + k)) ∧
    -- `s_p^(k+2) S_(d-1) = (-1)^k prem(S_p, S_(p-1)↓)` when `R_k ≠ 0`
    (premG (e + 1) F G k ≠ 0 → ∀ c, (G 0 ^ (e + 1)) ^ (k + 2) * sres (k + 2) (k + 2 + (e + 1)) F G c
      = (-1) ^ k * premG (k + 1) (fun c => sres 0 (e + 1) F G c)
          (fun c => sres 1 (1 + (e + 1)) F G (c + k)) c) := by
  -- notation
  generalize hRd : premG (e + 1) F G = R at hR ⊢
  have hg : ∀ n : Nat, G 0 ^ n ≠ 0 := pow_ne _ hG
  -- the structure lemma at `a`, then the `F`-row expansions of `sres a (a+1) G R`
  have gap : ∀ a c, (G 0 ^ (a + 1)) ^ (e + 1 + 1) * sres (a + 1) (a + 1 + (e + 1)) F G c
      = ((-1) ^ (a + 1) * G 0) ^ (e + 1 + 1) * sres a (a + 1) G R c := by
    intro a c; rw [← hRd]; exact sres_gap (e + 1) a F G c
  have expd : ∀ a c, a ≤ k → sres a (a + 1) G R c = G 0 ^ a * (R a) ^ a * R (c + a) := by
    intro a c ha
    have h := sres_expandF_iter 0 (a + 1) G c (by omega) a R (fun c hc => hR c (by omega))
    rw [Nat.zero_add] at h
    rw [h, sres_top a]
    simp only [Nat.zero_add]; grind
  -- (T1)
  have T1 : ∀ c, sres 1 (1 + (e + 1)) F G c = (-1) ^ (e + 2) * R c := by
    intro c
    have h := gap 0 c
    rw [expd 0 c (by omega)] at h
    simp only [Nat.zero_add, Int.pow_one, Int.pow_zero, Int.one_mul, Int.mul_one, Nat.add_zero] at h
    apply Int.eq_of_mul_eq_mul_left (hg (e + 1 + 1))
    rw [show (1 : Nat) + (e + 1) = 0 + 1 + (e + 1) by omega, h, Int.mul_pow]
    grind
  refine ⟨T1, ?_, ?_, ?_⟩
  · -- (A)
    intro a c ha hak
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have h := gap b c
    rw [expd b c (by omega), hR b (by omega), Int.zero_pow (by omega)] at h
    simp only [Int.mul_zero, Int.zero_mul] at h
    exact (Int.mul_eq_zero.mp h).resolve_left (pow_ne _ (hg (b + 1)) (e + 1 + 1))
  · -- (B)
    intro c
    have h := gap k c
    rw [expd k c (Nat.le_refl k)] at h
    rw [T1 k, T1 (c + k)]
    apply Int.eq_of_mul_eq_mul_left (hg (e + 1 + 1 + k))
    have p1 : G 0 ^ (e + 1 + 1 + k) * (G 0 ^ (e + 1)) ^ k = (G 0 ^ (k + 1)) ^ (e + 1 + 1) := by
      rw [← Int.pow_mul, ← Int.pow_mul, ← Int.pow_add]; congr 1; grind
    rw [← Int.mul_assoc, p1, h, Int.mul_pow, Int.mul_pow, pow_swap (-1 : Int) (k + 1) (e + 1 + 1),
      show e + 1 + 1 = e + 2 by omega, Int.pow_add (G 0) (e + 2) k]
    generalize ((-1 : Int) ^ (e + 2)) = s
    generalize R k = r
    generalize R (c + k) = r'
    rw [Int.pow_succ s k]
    grind
  · -- (C)
    intro hRk c
    -- the pair `(G, R↓)`: the structure lemma with gap `k + 1` at `a = 0`
    have g2 := sres_gap (k + 1) 0 G (fun c => R (c + k)) c
    simp only [Nat.zero_add, Int.pow_one] at g2
    rw [show (0 : Nat) = 0 from rfl, sres_top 0] at g2
    simp only [Int.pow_zero, Int.one_mul] at g2
    -- `sres (k+1) (k+2) G R = G0^k * sres 1 (k+2) G R↓`
    have ex := sres_expandF_iter 1 (k + 2) G c (by omega) k R (fun c hc => hR c hc)
    rw [show 1 + k = k + 1 by omega] at ex
    have h := gap (k + 1) c
    rw [show k + 1 + 1 = k + 2 by omega, ex] at h
    -- `sres 1 (k+2) G R↓ = (-1)^k * prem(G, R↓)`
    have c0 : sres 1 (k + 2) G (fun c => R (c + k)) c = (-1) ^ k * premG (k + 1) G (fun c => R (c + k)) c := by
      apply Int.eq_of_mul_eq_mul_left (pow_ne _ hRk (k + 1 + 1))
      rw [show 1 + (k + 1) = k + 2 by omega] at g2
      rw [g2, Int.mul_pow, show k + 1 + 1 = k + 2 by omega, neg_one_pow_add_two]
      grind
    rw [c0] at h
    -- the right side: `S_p = G0^e G`, `S_(p-1)↓ = (-1)^(e+2) R↓`
    have hp : premG (k + 1) (fun c => sres 0 (e + 1) F G c) (fun c => sres 1 (1 + (e + 1)) F G (c + k)) c
        = G 0 ^ e * ((-1) ^ (e + 2)) ^ (k + 2) * premG (k + 1) G (fun c => R (c + k)) c := by
      have e1 : (fun c => sres 0 (e + 1) F G c) = (fun c => G 0 ^ e * G c) := by
        funext c; exact sres_top e F G c
      have e2 : (fun c => sres 1 (1 + (e + 1)) F G (c + k)) = (fun c => (-1) ^ (e + 2) * R (c + k)) := by
        funext c; exact T1 (c + k)
      rw [e1, e2, premG_scale]
    rw [hp]
    apply Int.eq_of_mul_eq_mul_left (hg (k + 2))
    have p1 : G 0 ^ (k + 2) * (G 0 ^ (e + 1)) ^ (k + 2) = (G 0 ^ (k + 2)) ^ (e + 1 + 1) := by
      rw [← Int.pow_mul, ← Int.pow_mul, ← Int.pow_add]; congr 1; grind
    rw [← Int.mul_assoc, p1, h]
    rw [Int.mul_pow, pow_swap (-1 : Int) (k + 2) (e + 1 + 1), show e + 1 + 1 = e + 2 by omega]
    have q1 : G 0 ^ (e + 2) * G 0 ^ k = G 0 ^ (k + 2) * G 0 ^ e := by
      rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
    generalize premG (k + 1) G (fun c => R (c + k)) c = X
    generalize ((-1 : Int) ^ (e + 2)) ^ (k + 2) = s
    have q2 : (-1 : Int) ^ k * (-1) ^ k = 1 := neg_one_sq k
    generalize (-1 : Int) ^ k = t at q2 ⊢
    generalize G 0 ^ (e + 2) = A at q1 ⊢
    generalize G 0 ^ k = B at q1 ⊢
    generalize G 0 ^ (k + 2) = C at q1 ⊢
    generalize G 0 ^ e = D at q1 ⊢
    calc s * A * (B * (t * X)) = s * (A * B) * t * X := by grind
      _ = s * (C * D) * t * X := by rw [q1]
      _ = C * (t * (D * s * X)) := by grind

/-! The general index: reduction to the top step along the chain. -/

/-- the conclusions of the structure theorem at a regular index, for a chain `S j` (`S 0` regular,
`S 1` with `k` leading zeros): vanishing, proportionality, and the pseudo-remainder step -/
def DefConcl (S : Nat → Nat → Int) (k : Nat) : Prop :=
  (∀ j c, 2 ≤ j → j ≤ k → S j c = 0) ∧
  (∀ c, (S 0 0) ^ k * S (k + 1) c = (S 1 k) ^ k * S 1 (c + k)) ∧
  (S 1 k ≠ 0 → ∀ c, (S 0 0) ^ (k + 2) * S (k + 2) c
      = (-1) ^ k * premG (k + 1) (S 0) (fun c => S 1 (c + k)) c)

theorem premG_congr (e : Nat) (A A' B B' : Nat → Int) (hA : ∀ c, A c = A' c) (hB : ∀ c, B c = B' c)
    (c : Nat) : premG e A B c = premG e A' B' c := by
  have h1 : A = A' := funext hA
  have h2 : B = B' := funext hB
  subst h1; subst h2; rfl

/-- the conclusions transfer along a geometric rescaling of the chain -/
theorem defConcl_transfer (S S' : Nat → Nat → Int) (k : Nat) (x y z w : Int)
    (hx : x ≠ 0) (hy : y ≠ 0) (rel : ∀ j c, x * y ^ j * S j c = z * w ^ j * S' j c)
    (h : DefConcl S' k) : DefConcl S k := by
  obtain ⟨hA, hB, hC⟩ := h
  have hu : ∀ j, x * y ^ j ≠ 0 := fun j => Int.mul_ne_zero hx (pow_ne _ hy j)
  have r0 : x * S 0 0 = z * S' 0 0 := by have := rel 0 0; simpa using this
  have r1 : ∀ c, x * y * S 1 c = z * w * S' 1 c := fun c => by
    have := rel 1 c; rw [Int.pow_one, Int.pow_one] at this; exact this
  refine ⟨?_, ?_, ?_⟩
  · intro j c h1 h2
    have := rel j c
    rw [hA j c h1 h2, Int.mul_zero] at this
    exact (Int.mul_eq_zero.mp this).resolve_left (hu j)
  · intro c
    have rk := rel (k + 1) c
    have eB := hB c
    apply Int.eq_of_mul_eq_mul_left
      (Int.mul_ne_zero (Int.mul_ne_zero (pow_ne _ hx k) (hu (k + 1))) (pow_ne _ (Int.mul_ne_zero hx hy) (k + 1)))
    have e0 : x ^ k * S 0 0 ^ k = z ^ k * S' 0 0 ^ k := by rw [← Int.mul_pow, ← Int.mul_pow, r0]
    have e1 : (x * y) ^ k * S 1 k ^ k = (z * w) ^ k * S' 1 k ^ k := by
      rw [← Int.mul_pow, ← Int.mul_pow, r1]
    have e2 := r1 (c + k)
    calc x ^ k * (x * y ^ (k + 1)) * (x * y) ^ (k + 1) * (S 0 0 ^ k * S (k + 1) c)
        = (x * y) ^ (k + 1) * (x ^ k * S 0 0 ^ k) * (x * y ^ (k + 1) * S (k + 1) c) := by grind
      _ = (x * y) ^ (k + 1) * (z ^ k * S' 0 0 ^ k) * (z * w ^ (k + 1) * S' (k + 1) c) := by rw [e0, rk]
      _ = (x * y) ^ (k + 1) * z ^ k * z * w ^ (k + 1) * (S' 0 0 ^ k * S' (k + 1) c) := by grind
      _ = (x * y) ^ (k + 1) * z ^ k * z * w ^ (k + 1) * (S' 1 k ^ k * S' 1 (c + k)) := by rw [eB]
      _ = x ^ k * (x * y ^ (k + 1)) * ((z * w) ^ k * S' 1 k ^ k) * (z * w * S' 1 (c + k)) := by
          have m1 : (x * y) ^ (k + 1) = x ^ k * x * y ^ (k + 1) := by rw [Int.mul_pow, Int.pow_succ x]
          have m2 : (z * w) ^ k = z ^ k * w ^ k := by rw [Int.mul_pow]
          rw [m1, m2, Int.pow_succ w]; grind
      _ = x ^ k * (x * y ^ (k + 1)) * ((x * y) ^ k * S 1 k ^ k) * (x * y * S 1 (c + k)) := by
          rw [e1, e2]
      _ = x ^ k * (x * y ^ (k + 1)) * (x * y) ^ (k + 1) * (S 1 k ^ k * S 1 (c + k)) := by
          rw [Int.pow_succ (x * y)]; grind
  · intro hk c
    have hk' : S' 1 k ≠ 0 := by
      intro h0; apply hk
      have := r1 k
      rw [h0, Int.mul_zero] at this
      exact (Int.mul_eq_zero.mp this).resolve_left (Int.mul_ne_zero hx hy)
    have eC := hC hk' c
    have rk := rel (k + 2) c
    have pg : x * (x * y) ^ (k + 2) * premG (k + 1) (S 0) (fun c => S 1 (c + k)) c
        = z * (z * w) ^ (k + 2) * premG (k + 1) (S' 0) (fun c => S' 1 (c + k)) c := by
      rw [← premG_scale, ← premG_scale]
      exact premG_congr _ _ _ _ _ (fun c => by have := rel 0 c; simpa using this)
        (fun c => r1 (c + k)) c
    have e0 : x ^ (k + 2) * S 0 0 ^ (k + 2) = z ^ (k + 2) * S' 0 0 ^ (k + 2) := by
      rw [← Int.mul_pow, ← Int.mul_pow, r0]
    apply Int.eq_of_mul_eq_mul_left
      (Int.mul_ne_zero (Int.mul_ne_zero (pow_ne _ hx (k + 2)) (hu (k + 2)))
        (Int.mul_ne_zero hx (pow_ne _ (Int.mul_ne_zero hx hy) (k + 2))))
    generalize premG (k + 1) (S 0) (fun c => S 1 (c + k)) c = X at pg ⊢
    generalize premG (k + 1) (S' 0) (fun c => S' 1 (c + k)) c = X' at pg eC ⊢
    calc x ^ (k + 2) * (x * y ^ (k + 2)) * (x * (x * y) ^ (k + 2)) * (S 0 0 ^ (k + 2) * S (k + 2) c)
        = x * (x * y) ^ (k + 2) * (x ^ (k + 2) * S 0 0 ^ (k + 2)) * (x * y ^ (k + 2) * S (k + 2) c) := by
          grind
      _ = x * (x * y) ^ (k + 2) * (z ^ (k + 2) * S' 0 0 ^ (k + 2)) * (z * w ^ (k + 2) * S' (k + 2) c) := by
          rw [e0, rk]
      _ = x * (x * y) ^ (k + 2) * z ^ (k + 2) * z * w ^ (k + 2) * (S' 0 0 ^ (k + 2) * S' (k + 2) c) := by
          grind
      _ = x * (x * y) ^ (k + 2) * z ^ (k + 2) * z * w ^ (k + 2) * ((-1) ^ k * X') := by rw [eC]
      _ = x ^ (k + 2) * (x * y ^ (k + 2)) * (-1) ^ k * (z * (z * w) ^ (k + 2) * X') := by
          have m1 : (x * y) ^ (k + 2) = x ^ (k + 2) * y ^ (k + 2) := by rw [Int.mul_pow]
          have m2 : (z * w) ^ (k + 2) = z ^ (k + 2) * w ^ (k + 2) := by rw [Int.mul_pow]
          rw [m1, m2]; grind
      _ = x ^ (k + 2) * (x * y ^ (k + 2)) * (-1) ^ k * (x * (x * y) ^ (k + 2) * X) := by rw [pg]
      _ = x ^ (k + 2) * (x * y ^ (k + 2)) * (x * (x * y) ^ (k + 2)) * ((-1) ^ k * X) := by grind

/-- the subresultant with `a` rows of `F` (formal degrees `p + δ`, `p`, `δ = e + 1`): `S_(p-a)` -/
def Sg (e : Nat) (F G : Nat → Int) (a : Nat) : Nat → Int := fun c => sres a (a + (e + 1)) F G c

theorem least_nonzero (R : Nat → Int) : ∀ n, (∃ c, c < n ∧ R c ≠ 0) →
    ∃ k, k < n ∧ R k ≠ 0 ∧ ∀ c, c < k → R c = 0 := by
  intro n
  induction n with
  | zero => intro ⟨c, hc, _⟩; omega
  | succ n ih =>
    intro ⟨c, hc, hR⟩
    by_cases h : ∃ c, c < n ∧ R c ≠ 0
    · obtain ⟨k, hk, h1, h2⟩ := ih h
      exact ⟨k, by omega, h1, h2⟩
    · have hcn : c = n := by
        by_cases hcn : c < n
        · exact absurd ⟨c, hcn, hR⟩ h
        · omega
      subst hcn
      refine ⟨c, by omega, hR, fun c' hc' => ?_⟩
      by_cases h' : R c' = 0
      · exact h'
      · exact absurd ⟨c', hc', h'⟩ h

/-- the top step in `DefConcl` form -/
theorem defConcl_top (e k : Nat) (F G : Nat → Int) (hG : G 0 ≠ 0)
    (hk : ∀ c, c < k → Sg e F G 1 c = 0) : DefConcl (fun j => Sg e F G (0 + j)) k := by
  have T1 := (defect_top e 0 F G hG (fun c hc => by omega)).1
  have hR : ∀ c, c < k → premG (e + 1) F G c = 0 := by
    intro c hc
    have h := hk c hc
    simp only [Sg] at h
    rw [T1 c] at h
    have hs : ((-1 : Int) ^ (e + 2)) ≠ 0 := pow_ne _ (by decide) _
    exact (Int.mul_eq_zero.mp h).resolve_left hs
  obtain ⟨_, hA, hB, hC⟩ := defect_top e k F G hG hR
  have s0 : (fun c => Sg e F G (0 + 0) c) = (fun c => sres 0 (e + 1) F G c) := by
    funext c; simp only [Sg, Nat.zero_add]
  have lc0 : Sg e F G (0 + 0) 0 = G 0 ^ (e + 1) := by
    simp only [Sg, Nat.zero_add]; rw [sres_top e]; rw [Int.pow_succ]
  refine ⟨?_, ?_, ?_⟩
  · intro j c h1 h2
    show sres (0 + j) (0 + j + (e + 1)) F G c = 0
    rw [Nat.zero_add]; exact hA j c h1 h2
  · intro c
    show Sg e F G (0 + 0) 0 ^ k * sres (0 + (k + 1)) (0 + (k + 1) + (e + 1)) F G c
      = sres (0 + 1) (0 + 1 + (e + 1)) F G k ^ k * sres (0 + 1) (0 + 1 + (e + 1)) F G (c + k)
    rw [lc0]; simp only [Nat.zero_add]; exact hB c
  · intro hk1 c
    have h1 : premG (e + 1) F G k ≠ 0 := by
      intro h0; apply hk1
      show sres (0 + 1) (0 + 1 + (e + 1)) F G k = 0
      simp only [Nat.zero_add]; rw [T1 k, h0, Int.mul_zero]
    have e1 := hC h1 c
    show Sg e F G (0 + 0) 0 ^ (k + 2) * sres (0 + (k + 2)) (0 + (k + 2) + (e + 1)) F G c
      = (-1) ^ k * premG (k + 1) (fun c => Sg e F G (0 + 0) c)
          (fun c => sres (0 + 1) (0 + 1 + (e + 1)) F G (c + k)) c
    rw [lc0, s0]; simp only [Nat.zero_add]; exact e1

/-- the chain relation through `(G, prem(F, G)↓)` -/
theorem rel_gap (e a1 b1 kR : Nat) (F G : Nat → Int) (hab : a1 = b1 + kR)
    (hz : ∀ c, c < kR → premG (e + 1) F G c = 0) (j c : Nat) :
    (G 0 ^ (a1 + 1)) ^ (e + 2) * (G 0 ^ (e + 2)) ^ j * Sg e F G (a1 + 1 + j) c
      = ((-1) ^ (a1 + 1) * G 0) ^ (e + 2) * G 0 ^ kR * ((-1) ^ (e + 2)) ^ j
        * Sg kR G (fun c => premG (e + 1) F G (c + kR)) (b1 + j) c := by
  have g := sres_gap (e + 1) (a1 + j) F G c
  have ex := sres_expandF_iter (b1 + j) (b1 + j + kR + 1) G c (by omega) kR (premG (e + 1) F G) hz
  rw [show b1 + j + kR = a1 + j by omega] at ex
  rw [ex] at g
  simp only [Sg]
  rw [show a1 + 1 + j = a1 + j + 1 by omega, show b1 + j + (kR + 1) = a1 + j + 1 by omega]
  have p1 : (G 0 ^ (a1 + 1)) ^ (e + 2) * (G 0 ^ (e + 2)) ^ j = (G 0 ^ (a1 + j + 1)) ^ (e + 1 + 1) := by
    rw [pow_swap (G 0) (e + 2) j, ← Int.mul_pow, ← Int.pow_add]; congr 2; omega
  have p2 : ((-1) ^ (a1 + 1) * G 0) ^ (e + 2) * ((-1) ^ (e + 2)) ^ j
      = ((-1) ^ (a1 + j + 1) * G 0) ^ (e + 1 + 1) := by
    have q : (-1 : Int) ^ (a1 + 1) * G 0 * (-1) ^ j = (-1) ^ (a1 + j + 1) * G 0 := by
      rw [show a1 + j + 1 = (a1 + 1) + j by omega, Int.pow_add]; grind
    rw [pow_swap (-1 : Int) (e + 2) j, ← Int.mul_pow, q]
  rw [p1, g, ← p2]
  grind

/-- the structure theorem of subresultants at any regular index (general fundamental theorem):
`S j = Sg e F G (a0 + j)`; if `S 0` is regular (`s ≠ 0`) and `S 1` has `k` leading zeros, then
`S 2 .. S k` vanish, `s^k S (k+1) = lc(S 1)^k S 1↓`, and `s^(k+2) S (k+2) = (-1)^k prem(S 0, S 1↓)` -/
theorem defect_general : ∀ (N a0 e : Nat) (F G : Nat → Int) (k : Nat), a0 ≤ N →
    Sg e F G a0 0 ≠ 0 → (∀ c, c < k → Sg e F G (a0 + 1) c = 0) →
    DefConcl (fun j => Sg e F G (a0 + j)) k := by
  intro N
  induction N with
  | zero =>
    intro a0 e F G k ha hs hk
    have : a0 = 0 := by omega
    subst this
    have hG : G 0 ≠ 0 := by
      intro h0; apply hs; simp only [Sg, Nat.zero_add]; rw [sres_top e, h0]; simp
    exact defConcl_top e k F G hG hk
  | succ N ih =>
    intro a0 e F G k ha hs hk
    by_cases hG : G 0 = 0
    · -- defective `G`: drop its leading zero, the gap grows by one
      obtain ⟨a1, rfl⟩ : ∃ a1, a0 = a1 + 1 := by
        cases a0 with
        | zero => exfalso; apply hs; simp only [Sg, Nat.zero_add]; rw [sres_top e, hG]; simp
        | succ a1 => exact ⟨a1, rfl⟩
      have rel : ∀ j c, Sg e F G (a1 + 1 + j) c = F 0 * Sg (e + 1) F (fun c => G (c + 1)) (a1 + j) c := by
        intro j c
        simp only [Sg]
        rw [show a1 + 1 + j = (a1 + j) + 1 by omega,
          show a1 + j + 1 + (e + 1) = a1 + j + (e + 1 + 1) by omega]
        exact sres_expandF _ _ F G c hG (by omega)
      have hF : F 0 ≠ 0 := by
        intro h0; apply hs; have := rel 0 0; rw [Nat.add_zero] at this; rw [this, h0, Int.zero_mul]
      have hs' : Sg (e + 1) F (fun c => G (c + 1)) a1 0 ≠ 0 := by
        intro h0; apply hs; have := rel 0 0; simp only [Nat.add_zero] at this
        rw [this, h0, Int.mul_zero]
      have hk' : ∀ c, c < k → Sg (e + 1) F (fun c => G (c + 1)) (a1 + 1) c = 0 := by
        intro c hc
        have := rel 1 c
        rw [hk c hc] at this
        exact (Int.mul_eq_zero.mp this.symm).resolve_left hF
      have h := ih a1 (e + 1) F (fun c => G (c + 1)) k (by omega) hs' hk'
      exact defConcl_transfer _ _ k 1 1 (F 0) 1 (by decide) (by decide)
        (fun j c => by
          have := rel j c; simp only [Int.one_pow, Int.one_mul, Int.mul_one] at this ⊢; exact this) h
    · cases a0 with
      | zero => exact defConcl_top e k F G hG hk
      | succ a1 =>
        -- regular `G`: pass to `(G, prem(F, G)↓)`
        have T1 := (defect_top e 0 F G hG (fun c hc => by omega)).1
        have hex : ∃ c, c < a1 + 1 ∧ premG (e + 1) F G c ≠ 0 := by
          by_cases hc : ∃ c, c < a1 + 1 ∧ premG (e + 1) F G c ≠ 0
          · exact hc
          · exfalso
            have hz : ∀ c, c < a1 + 1 → premG (e + 1) F G c = 0 := by
              intro c h1
              by_cases h2 : premG (e + 1) F G c = 0
              · exact h2
              · exact absurd ⟨c, h1, h2⟩ hc
            apply hs
            cases a1 with
            | zero => simp only [Sg]; rw [T1 0, hz 0 (by omega), Int.mul_zero]
            | succ a2 =>
              exact (defect_top e (a2 + 2) F G hG hz).2.1 (a2 + 2) 0 (by omega) (by omega)
        obtain ⟨kR, hkR, hRk, hz⟩ := least_nonzero _ (a1 + 1) hex
        obtain ⟨b1, hb1⟩ : ∃ b1, a1 = b1 + kR := ⟨a1 - kR, by omega⟩
        have rel := rel_gap e a1 b1 kR F G hb1 hz
        have hx : (G 0 ^ (a1 + 1)) ^ (e + 2) ≠ 0 := pow_ne _ (pow_ne _ hG _) _
        have hz0 : ((-1) ^ (a1 + 1) * G 0) ^ (e + 2) * G 0 ^ kR ≠ 0 :=
          Int.mul_ne_zero (pow_ne _ (Int.mul_ne_zero (pow_ne _ (by decide) _) hG) _) (pow_ne _ hG _)
        have hw : ((-1 : Int) ^ (e + 2)) ≠ 0 := pow_ne _ (by decide) _
        have hs' : Sg kR G (fun c => premG (e + 1) F G (c + kR)) b1 0 ≠ 0 := by
          intro h0; apply hs
          have := rel 0 0
          simp only [Int.pow_zero, Int.mul_one, Nat.add_zero] at this
          rw [h0, Int.mul_zero] at this
          exact (Int.mul_eq_zero.mp this).resolve_left hx
        have hk' : ∀ c, c < k → Sg kR G (fun c => premG (e + 1) F G (c + kR)) (b1 + 1) c = 0 := by
          intro c hc
          have := rel 1 c
          rw [hk c hc, Int.mul_zero] at this
          exact (Int.mul_eq_zero.mp this.symm).resolve_left (Int.mul_ne_zero hz0 (pow_ne _ hw 1))
        have h := ih b1 kR G (fun c => premG (e + 1) F G (c + kR)) k (by omega) hs' hk'
        exact defConcl_transfer _ _ k _ _ _ _ hx (pow_ne _ hG _) (fun j c => rel j c) h

/-- the structure theorem in textbook indexing: `S_t = sres (p - t) (p + δ - t) F G` (formal degree
`t`) for `deg F = p + δ`, `deg G = p`, `δ ≥ 1`. If `s_i ≠ 0` and `S_(i-1)` has `k` leading zeros
(actual degree `d = i - 1 - k`), then `S_t = 0` for `d < t < i - 1`,
`s_i^k S_d = lc(S_(i-1))^k S_(i-1)↓`, and, when `d ≥ 1` and `lc(S_(i-1)) ≠ 0`,
`s_i^(k+2) S_(d-1) = (-1)^k prem(S_i, S_(i-1)↓)` (`prem` with gap `k + 1`) -/
theorem sres_structure (p δ i k : Nat) (F G : Nat → Int) (hδ : 1 ≤ δ) (hk : k + 1 ≤ i) (hip : i ≤ p)
    (hs : sres (p - i) (p + δ - i) F G 0 ≠ 0)
    (hz : ∀ c, c < k → sres (p - (i - 1)) (p + δ - (i - 1)) F G c = 0) :
    (∀ t c, i - 1 - k < t → t < i - 1 → sres (p - t) (p + δ - t) F G c = 0) ∧
    (∀ c, (sres (p - i) (p + δ - i) F G 0) ^ k * sres (p - (i - 1 - k)) (p + δ - (i - 1 - k)) F G c
      = (sres (p - (i - 1)) (p + δ - (i - 1)) F G k) ^ k
          * sres (p - (i - 1)) (p + δ - (i - 1)) F G (c + k)) ∧
    (k + 2 ≤ i → sres (p - (i - 1)) (p + δ - (i - 1)) F G k ≠ 0 → ∀ c,
      (sres (p - i) (p + δ - i) F G 0) ^ (k + 2) * sres (p - (i - 2 - k)) (p + δ - (i - 2 - k)) F G c
      = (-1) ^ k * premG (k + 1) (fun c => sres (p - i) (p + δ - i) F G c)
          (fun c => sres (p - (i - 1)) (p + δ - (i - 1)) F G (c + k)) c) := by
  obtain ⟨e, rfl⟩ : ∃ e, δ = e + 1 := ⟨δ - 1, by omega⟩
  obtain ⟨a0, rfl⟩ : ∃ a0, p = a0 + i := ⟨p - i, by omega⟩
  have key : ∀ t, t ≤ i → (fun c => sres (a0 + i - t) (a0 + i + (e + 1) - t) F G c)
      = Sg e F G (a0 + (i - t)) := by
    intro t ht; funext c; simp only [Sg]; congr 1 <;> omega
  have h := defect_general a0 a0 e F G k (Nat.le_refl _)
    (by have := congrFun (key i (Nat.le_refl _)) 0; simp only [Nat.sub_self, Nat.add_zero] at this
        rw [← this]; exact hs)
    (fun c hc => by
      have := congrFun (key (i - 1) (by omega)) c
      rw [show i - (i - 1) = 1 by omega] at this
      rw [← this]; exact hz c hc)
  obtain ⟨hA, hB, hC⟩ := h
  have k0 := key i (Nat.le_refl _); simp only [Nat.sub_self, Nat.add_zero] at k0
  have k1 := key (i - 1) (by omega); rw [show i - (i - 1) = 1 by omega] at k1
  have s0 : ∀ c, sres (a0 + i - i) (a0 + i + (e + 1) - i) F G c = Sg e F G (a0 + 0) c :=
    fun c => congrFun k0 c
  have s1 : ∀ c, sres (a0 + i - (i - 1)) (a0 + i + (e + 1) - (i - 1)) F G c = Sg e F G (a0 + 1) c :=
    fun c => congrFun k1 c
  refine ⟨?_, ?_, ?_⟩
  · intro t c h1 h2
    have := congrFun (key t (by omega)) c
    rw [show a0 + i - t = a0 + i - t from rfl] at this
    rw [show sres (a0 + i - t) (a0 + i + (e + 1) - t) F G c = Sg e F G (a0 + (i - t)) c from this]
    exact hA (i - t) c (by omega) (by omega)
  · intro c
    have kd : sres (a0 + i - (i - 1 - k)) (a0 + i + (e + 1) - (i - 1 - k)) F G c
        = Sg e F G (a0 + (i - (i - 1 - k))) c := congrFun (key (i - 1 - k) (by omega)) c
    rw [s0, s1, s1, kd, show i - (i - 1 - k) = k + 1 by omega]
    exact hB c
  · intro hk2 hlc c
    have kd : sres (a0 + i - (i - 2 - k)) (a0 + i + (e + 1) - (i - 2 - k)) F G c
        = Sg e F G (a0 + (i - (i - 2 - k))) c := congrFun (key (i - 2 - k) (by omega)) c
    rw [s1] at hlc
    rw [s0, kd, show i - (i - 2 - k) = k + 2 by omega]
    rw [premG_congr (k + 1) _ (Sg e F G (a0 + 0)) _ (fun c => Sg e F G (a0 + 1) (c + k)) s0
      (fun c => s1 (c + k))]
    exact hC hlc c

end SubresLib
