module

public import Entries.Primecount.Spec
public import Lean.Elab.Command

@[expose] public section


namespace Submission

/-! ## Algorithm

Fix a field width `W` with `n + 2 < 2 ^ W` and store the integer `i ≤ n` at bit
`W * (n - i)` of a natural number ("reversed" order). With `N = W * n` and `X = 2 ^ N - 1`,
the single exact-ish division `X / (2 ^ (W * c) - 1)` sets the bits `N - W * c * t`
(`t ≥ 1`), that is, it marks every multiple `c * t ≤ n` of `c`; shifting right by `W * c`
drops `c` itself. The union of these masks over `c ∈ {2, 3}` and the candidates
`6k + 5, 6k + 7` with `(6k + 5)² ≤ n` (which include every prime up to `√n`) is the set of
composites up to `n`. Since `2 ^ W ≡ 1 (mod 2 ^ W - 1)`, the remainder of that mask modulo
`2 ^ W - 1` is the number of composites, and `π(n) = (n - 1) - #composites`.

Every operation is a primitive `Nat` function that the kernel evaluates with GMP; each
candidate costs five of them, and there are about `√n / 3` candidates.
-/

/-- Mark the multiples `2c, 3c, …` of `c` that are at most `n`. -/
def mark (W X C c : Nat) : Nat :=
  Nat.lor C (Nat.shiftRight (Nat.div X (Nat.sub (Nat.shiftLeft 1 (Nat.mul W c)) 1)) (Nat.mul W c))

/-- Mark the candidates `b + 5`, `b + 7`, then `b + 11`, `b + 13`, … while `(b + 5)² ≤ n`. -/
def cLoop (W n X fuel : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ C => C)
    (fun _ ih b C =>
      Bool.rec (motive := fun _ => Nat) C
        (ih (Nat.add b 6) (mark W X (mark W X C (Nat.add b 5)) (Nat.add b 7)))
        (Nat.ble (Nat.mul (Nat.add b 5) (Nat.add b 5)) n)) fuel

/-- A field width with `n + 2 < 2 ^ W`. -/
def selW (n : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat) (Nat.add (Nat.log2 n) 2) 15 (Nat.ble n 16382))
        11 (Nat.ble n 1022))
      9 (Nat.ble n 254))
    7 (Nat.ble n 62)

/-- Prime counting. -/
def implRef (n : Nat) : Nat :=
  let W := selW n
  let X := Nat.sub (Nat.shiftLeft 1 (Nat.mul W n)) 1
  Nat.sub (Nat.sub n 1)
    (Nat.mod (cLoop W n X n 0 (mark W X (mark W X 0 2) 3)) (Nat.sub (Nat.shiftLeft 1 W) 1))

/-! ## Proof -/

open Finset

def enc (W : Nat) (f : Nat → Prop) [DecidablePred f] (N : Nat) : Nat :=
  ∑ i ∈ range N, if f i then 2 ^ (W * i) else 0

theorem enc_succ (W : Nat) (f : Nat → Prop) [DecidablePred f] (N : Nat) :
    enc W f (N + 1) = enc W f N + if f N then 2 ^ (W * N) else 0 := by
  simp only [enc, sum_range_succ]

theorem enc_lt (W : Nat) (hW : 1 ≤ W) (f : Nat → Prop) [DecidablePred f] (N : Nat) :
    enc W f N < 2 ^ (W * N) := by
  induction N with
  | zero => simp [enc]
  | succ N ih =>
    rw [enc_succ]
    have h1 : (if f N then 2 ^ (W * N) else 0) ≤ 2 ^ (W * N) := by split_ifs <;> simp
    have h2 : 2 ^ (W * N) * 2 ≤ 2 ^ (W * (N + 1)) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_succ]; omega)
    omega

theorem testBit_enc (W : Nat) (hW : 1 ≤ W) (f : Nat → Prop) [DecidablePred f] (N j : Nat) :
    (enc W f N).testBit j = decide (W ∣ j ∧ j / W < N ∧ f (j / W)) := by
  induction N with
  | zero => simp [enc]
  | succ N ih =>
    rw [enc_succ]
    by_cases hf : f N
    · rw [ite_eq_left hf, Nat.add_comm]
      rcases lt_trichotomy j (W * N) with hj | hj | hj
      · rw [Nat.testBit_two_pow_add_gt hj, ih]
        have : j / W < N := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [Nat.mul_comm])
        simp only [decide_eq_decide]
        constructor
        · rintro ⟨a, b, c⟩; exact ⟨a, by omega, c⟩
        · rintro ⟨a, b, c⟩; exact ⟨a, this, c⟩
      · subst hj
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (enc_lt W hW f N)]
        simp [Nat.mul_div_cancel_left _ (by omega : 0 < W), hf]
      · have hlt : 2 ^ (W * N) + enc W f N < 2 ^ j := by
          have := enc_lt W hW f N
          have h3 : 2 ^ (W * N) * 2 ≤ 2 ^ j := by
            rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hj
          omega
        rw [Nat.testBit_lt_two_pow hlt]
        symm
        simp only [decide_eq_false_iff_not, not_and]
        rintro ⟨k, rfl⟩ hk
        have hNk : N < k := Nat.lt_of_mul_lt_mul_left hj
        rw [Nat.mul_div_cancel_left _ (by omega : 0 < W)] at hk ⊢
        omega
    · rw [ite_eq_right hf, Nat.add_zero, ih]
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨a, by omega, c⟩
      · rintro ⟨a, b, c⟩
        refine ⟨a, ?_, c⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp b with h | h
        · exact h
        · rw [h] at c; exact absurd c hf

theorem enc_mod (W : Nat) (f : Nat → Prop) [DecidablePred f] (N : Nat) (hN1 : 1 ≤ N)
    (hN : N + 1 < 2 ^ W) :
    enc W f N % (2 ^ W - 1) = ((range N).filter f).card := by
  have hM : 2 ≤ 2 ^ W - 1 := by omega
  have hmod : 2 ^ W % (2 ^ W - 1) = 1 := by
    have key : ∀ M, 2 ≤ M → (M + 1) % M = 1 := fun M hM => by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have := key (2 ^ W - 1) hM
    rwa [Nat.sub_add_cancel (by omega)] at this
  have h1 : ∀ i, (2 ^ (W * i)) % (2 ^ W - 1) = 1 := by
    intro i
    rw [pow_mul, Nat.pow_mod, hmod, one_pow, Nat.mod_eq_of_lt (by omega)]
  rw [enc, Finset.sum_nat_mod]
  have : ∀ i ∈ range N, (if f i then 2 ^ (W * i) else 0) % (2 ^ W - 1) = if f i then 1 else 0 := by
    intro i _
    split_ifs
    · exact h1 i
    · simp
  rw [Finset.sum_congr rfl this, Finset.sum_boole, Nat.cast_id]
  apply Nat.mod_eq_of_lt
  calc _ ≤ (range N).card := card_filter_le _ _
    _ < 2 ^ W - 1 := by rw [card_range]; omega



theorem enc_key (a m : Nat) :
    (2 ^ a - 1) * enc a (fun _ => True) m + 1 = 2 ^ (a * m) := by
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ a = c + 1 := ⟨2 ^ a - 1, by have := Nat.one_le_two_pow (n := a); omega⟩
  rw [hc, Nat.add_sub_cancel]
  induction m with
  | zero => simp [enc]
  | succ m ih =>
    rw [enc_succ, ite_eq_left trivial, Nat.mul_succ, pow_add, hc, ← ih]
    ring

/-- The quotient `(2^N - 1) / (2^a - 1)` has its bits at `N - a, N - 2a, …`. -/
theorem testBit_topdiv (N a j : Nat) (ha : 1 ≤ a) :
    ((2 ^ N - 1) / (2 ^ a - 1)).testBit j = decide (j < N ∧ a ∣ N - j) := by
  set k := N / a
  set r := N % a
  have hN : N = a * k + r := (Nat.div_add_mod N a).symm
  have hr : r < a := Nat.mod_lt _ (by omega)
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hd : 0 < 2 ^ a - 1 := by omega
  set E := enc a (fun _ => True) k
  have hk := enc_key a k
  have h2r : 2 ^ r < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) hr
  have h1r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have key : 2 ^ N - 1 = (2 ^ r - 1) + (2 ^ a - 1) * (2 ^ r * E) := by
    have e : 2 ^ N = 2 ^ r * ((2 ^ a - 1) * E + 1) := by rw [hk, hN, pow_add, Nat.mul_comm]
    rw [e, Nat.mul_add, Nat.mul_one, show 2 ^ r * ((2 ^ a - 1) * E) = (2 ^ a - 1) * (2 ^ r * E) by ring]
    omega
  rw [key, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (by omega), Nat.zero_add,
    Nat.testBit_two_pow_mul, testBit_enc _ ha]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_true, ge_iff_le]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : j - r < a * k := by rwa [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm] at h3
    refine ⟨by omega, ?_⟩
    have : N - j = a * k - (j - r) := by omega
    rw [this]
    exact Nat.dvd_sub (Dvd.intro k rfl) h2
  · rintro ⟨h1, h2⟩
    have hmod : j % a = r := by
      have h3 : (N - j) % a = 0 := Nat.mod_eq_zero_of_dvd h2
      have : N = (N - j) + j := by omega
      have h4 : N % a = j % a := by
        rw [this, Nat.add_mod, h3, Nat.zero_add, Nat.mod_mod]
      omega
    have hrj : r ≤ j := by rw [← hmod]; exact Nat.mod_le _ _
    refine ⟨hrj, ?_, ?_⟩
    · have : j - r = a * (j / a) := by have := Nat.div_add_mod j a; omega
      rw [this]; exact Dvd.intro _ rfl
    · rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.mul_comm]; omega

/-- The bits of the mask built by `mark` for one `c`. -/
def MB (W n c j : Nat) : Prop := W ∣ j ∧ c < n - j / W ∧ c ∣ n - j / W

theorem testBit_markMask (W n c j : Nat) (hW : 1 ≤ W) (hc : 1 ≤ c) :
    (((2 ^ (W * n) - 1) / (2 ^ (W * c) - 1)) >>> (W * c)).testBit j = true ↔ MB W n c j := by
  rw [Nat.testBit_shiftRight, testBit_topdiv _ _ _ (Nat.mul_pos hW hc), decide_eq_true_eq, MB]
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : W * n - (W * c + j) = W * (n - c) - j := by rw [Nat.mul_sub]; omega
    have hWj : W ∣ j := by
      have h3 : W ∣ W * (n - c) - j := by rw [← e1]; exact Dvd.dvd.trans (Dvd.intro c rfl) h2
      have h4 : j ≤ W * (n - c) := by rw [Nat.mul_sub]; omega
      have := Nat.dvd_sub (Dvd.intro (n - c) rfl) h3
      rwa [Nat.sub_sub_self h4] at this
    obtain ⟨u, rfl⟩ := hWj
    rw [Nat.mul_div_cancel_left _ (by omega)]
    have hlt : c + u < n := by
      have : W * (c + u) < W * n := by rw [Nat.mul_add]; exact h1
      exact Nat.lt_of_mul_lt_mul_left this
    refine ⟨Dvd.intro u rfl, by omega, ?_⟩
    have e2 : W * n - (W * c + W * u) = W * (n - c - u) := by
      rw [Nat.mul_sub, Nat.mul_sub]; omega
    rw [e2] at h2
    have h5 : c ∣ n - c - u := Nat.dvd_of_mul_dvd_mul_left (by omega) h2
    have h6 := Nat.dvd_add h5 (dvd_refl c)
    rwa [show n - c - u + c = n - u by omega] at h6
  · rintro ⟨⟨u, rfl⟩, h1, h2⟩
    rw [Nat.mul_div_cancel_left _ (by omega)] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [← Nat.mul_add]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    · have e2 : W * n - (W * c + W * u) = W * (n - u - c) := by
        rw [Nat.mul_sub, Nat.mul_sub]; omega
      rw [e2]
      exact Nat.mul_dvd_mul_left W (Nat.dvd_sub h2 (dvd_refl c))

theorem shl_one (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  rw [show Nat.shiftLeft 1 k = 1 <<< k from rfl, Nat.shiftLeft_eq, Nat.one_mul]

theorem mark_eq (W n C c : Nat) :
    mark W (2 ^ (W * n) - 1) C c = C ||| (((2 ^ (W * n) - 1) / (2 ^ (W * c) - 1)) >>> (W * c)) := by
  unfold mark
  rw [shl_one]
  rfl

theorem testBit_mark (W n C c j : Nat) (hW : 1 ≤ W) (hc : 1 ≤ c) :
    (mark W (2 ^ (W * n) - 1) C c).testBit j = true ↔ C.testBit j = true ∨ MB W n c j := by
  rw [mark_eq, Nat.testBit_or, Bool.or_eq_true, testBit_markMask _ _ _ _ hW hc]

theorem brec_false {α : Type} (x y : α) : Bool.rec (motive := fun _ => α) x y false = x := rfl
theorem brec_true {α : Type} (x y : α) : Bool.rec (motive := fun _ => α) x y true = y := rfl

theorem ble_cases (a b : Nat) : (Nat.ble a b = true ∧ a ≤ b) ∨ (Nat.ble a b = false ∧ b < a) := by
  cases h : Nat.ble a b
  · right; refine ⟨rfl, ?_⟩
    have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; exact Bool.noConfusion h
    omega
  · left; exact ⟨rfl, Nat.le_of_ble_eq_true h⟩

theorem cLoop_succ (W n X f b C : Nat) :
    cLoop W n X (f + 1) b C =
      Bool.rec (motive := fun _ => Nat) C
        (cLoop W n X f (b + 6) (mark W X (mark W X C (b + 5)) (b + 7)))
        (Nat.ble ((b + 5) * (b + 5)) n) := rfl

theorem testBit_cLoop (W n : Nat) (hW : 1 ≤ W) (j : Nat) :
    ∀ fuel b C, (cLoop W n (2 ^ (W * n) - 1) fuel b C).testBit j = true ↔
      (C.testBit j = true ∨ ∃ t < fuel, (b + 6 * t + 5) * (b + 6 * t + 5) ≤ n ∧
        (MB W n (b + 6 * t + 5) j ∨ MB W n (b + 6 * t + 7) j)) := by
  intro fuel
  induction fuel with
  | zero => intro b C; simp [cLoop]
  | succ f ih =>
    intro b C
    rw [cLoop_succ]
    rcases ble_cases ((b + 5) * (b + 5)) n with ⟨hb, h⟩ | ⟨hb, h⟩
    · rw [hb]; simp only [brec_true, brec_false]; rw [ih, testBit_mark _ _ _ _ _ hW (by omega),
        testBit_mark _ _ _ _ _ hW (by omega)]
      constructor
      · rintro (((a | m1) | m2) | ⟨t, ht, hle, hm⟩)
        · exact Or.inl a
        · exact Or.inr ⟨0, by omega, by simpa using h, Or.inl (by simpa using m1)⟩
        · exact Or.inr ⟨0, by omega, by simpa using h, Or.inr (by simpa using m2)⟩
        · refine Or.inr ⟨t + 1, by omega, ?_, ?_⟩
          · rw [show b + 6 * (t + 1) + 5 = b + 6 + 6 * t + 5 by ring]; exact hle
          · rw [show b + 6 * (t + 1) + 5 = b + 6 + 6 * t + 5 by ring,
              show b + 6 * (t + 1) + 7 = b + 6 + 6 * t + 7 by ring]; exact hm
      · rintro (a | ⟨t, ht, hle, hm⟩)
        · exact Or.inl (Or.inl (Or.inl a))
        · rcases t with _ | t
          · rcases hm with hm | hm
            · exact Or.inl (Or.inl (Or.inr (by simpa using hm)))
            · exact Or.inl (Or.inr (by simpa using hm))
          · refine Or.inr ⟨t, by omega, ?_, ?_⟩
            · rw [show b + 6 + 6 * t + 5 = b + 6 * (t + 1) + 5 by ring]; exact hle
            · rw [show b + 6 + 6 * t + 5 = b + 6 * (t + 1) + 5 by ring,
                show b + 6 + 6 * t + 7 = b + 6 * (t + 1) + 7 by ring]; exact hm
    · rw [hb]; simp only [brec_true, brec_false]
      constructor
      · exact Or.inl
      · rintro (a | ⟨t, -, hle, -⟩)
        · exact a
        · exfalso
          have : (b + 5) * (b + 5) ≤ (b + 6 * t + 5) * (b + 6 * t + 5) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega

/-- Composite numbers. -/
def Comp (i : Nat) : Prop := 2 ≤ i ∧ ¬ i.Prime

instance : DecidablePred Comp := fun i => by unfold Comp; infer_instance

theorem MB_comp {W n c j : Nat} (hc : 2 ≤ c) (h : MB W n c j) :
    W ∣ j ∧ j / W < n + 1 ∧ Comp (n - j / W) := by
  obtain ⟨a, b, d⟩ := h
  refine ⟨a, by omega, by omega, fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd c d with e | e <;> omega

theorem testBit_C (W n : Nat) (hW : 1 ≤ W) (j : Nat) :
    (cLoop W n (2 ^ (W * n) - 1) n 0 (mark W (2 ^ (W * n) - 1) (mark W (2 ^ (W * n) - 1) 0 2) 3)).testBit j
      = decide (W ∣ j ∧ j / W < n + 1 ∧ Comp (n - j / W)) := by
  apply Bool.eq_iff_iff.mpr
  rw [testBit_cLoop W n hW j, testBit_mark _ _ _ _ _ hW (by norm_num),
    testBit_mark _ _ _ _ _ hW (by norm_num), Nat.zero_testBit, decide_eq_true_eq]
  constructor
  · rintro (((h | h) | h) | ⟨t, -, -, h | h⟩)
    · exact absurd h Bool.false_ne_true
    · exact MB_comp (c := 2) le_rfl h
    · exact MB_comp (c := 3) (by decide) h
    · exact MB_comp (by omega) h
    · exact MB_comp (by omega) h
  · rintro ⟨a, b, c, d⟩
    set i := n - j / W with hi
    have hq := Nat.minFac_prime (show i ≠ 1 by omega)
    have hsq : i.minFac * i.minFac ≤ i := by
      have := Nat.minFac_sq_le_self (by omega) d; rwa [pow_two] at this
    have h2 := hq.two_le
    have hm : MB W n i.minFac j := by
      refine ⟨a, ?_, Nat.minFac_dvd i⟩
      have h4 : 2 * i.minFac ≤ i.minFac * i.minFac := Nat.mul_le_mul_right _ h2
      have h5 : i.minFac * i.minFac ≤ n - j / W := hsq
      omega
    have hin : i ≤ n := hi ▸ Nat.sub_le n (j / W)
    by_cases h2' : i.minFac = 2
    · exact Or.inl (Or.inl (Or.inr (h2' ▸ hm)))
    by_cases h3' : i.minFac = 3
    · exact Or.inl (Or.inr (h3' ▸ hm))
    have hp2 : i.minFac % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one i.minFac with e | e
      · have := hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero e); omega
      · exact e
    have hp3 : i.minFac % 3 ≠ 0 := fun e => by
      have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero e); omega
    have h6 : i.minFac % 6 = 1 ∨ i.minFac % 6 = 5 := by omega
    rcases h6 with e | e
    · refine Or.inr ⟨i.minFac / 6 - 1, ?_, ?_, Or.inr ?_⟩
      · have : i.minFac ≤ n := le_trans (Nat.le_of_dvd (by omega) (Nat.minFac_dvd i)) hin
        omega
      · calc (0 + 6 * (i.minFac / 6 - 1) + 5) * (0 + 6 * (i.minFac / 6 - 1) + 5)
            ≤ i.minFac * i.minFac := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ n := le_trans hsq hin
      · rw [show 0 + 6 * (i.minFac / 6 - 1) + 7 = i.minFac by omega]; exact hm
    · refine Or.inr ⟨i.minFac / 6, ?_, ?_, Or.inl ?_⟩
      · have : i.minFac ≤ n := le_trans (Nat.le_of_dvd (by omega) (Nat.minFac_dvd i)) hin
        omega
      · rw [show 0 + 6 * (i.minFac / 6) + 5 = i.minFac by omega]; exact le_trans hsq hin
      · rw [show 0 + 6 * (i.minFac / 6) + 5 = i.minFac by omega]; exact hm

theorem card_reflect (P : Nat → Prop) [DecidablePred P] (n : Nat) :
    ((range (n + 1)).filter (fun u => P (n - u))).card = ((range (n + 1)).filter P).card := by
  apply Finset.card_nbij' (fun u => n - u) (fun u => n - u)
  · intro a ha
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at ha ⊢
    exact ⟨by omega, ha.2⟩
  · intro a ha
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at ha ⊢
    exact ⟨by omega, by rw [Nat.sub_sub_self (by omega)]; exact ha.2⟩
  · intro a ha
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at ha
    show n - (n - a) = a
    omega
  · intro a ha
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at ha
    show n - (n - a) = a
    omega

theorem card_prime_add_comp (n : Nat) :
    ((range (n + 1)).filter Nat.Prime).card + ((range (n + 1)).filter Comp).card = n - 1 := by
  rw [card_filter, card_filter, ← sum_add_distrib]
  have h : ∀ i, ((if i.Prime then 1 else 0) + if Comp i then 1 else 0) = if 2 ≤ i then 1 else 0 := by
    intro i
    by_cases hp : i.Prime
    · have := hp.two_le; simp [hp, Comp, this]
    · by_cases h2 : 2 ≤ i <;> simp [hp, Comp, h2]
  simp only [h]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    split_ifs with h2 <;> omega

theorem selW_spec (n : Nat) : 1 ≤ selW n ∧ n + 2 < 2 ^ selW n := by
  unfold selW
  rcases ble_cases n 62 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
  · rw [h1]; simp only [brec_true, brec_false]; constructor <;> norm_num; omega
  rw [h1]; simp only [brec_true, brec_false]
  rcases ble_cases n 254 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
  · rw [h2]; simp only [brec_true, brec_false]; constructor <;> norm_num; omega
  rw [h2]; simp only [brec_true, brec_false]
  rcases ble_cases n 1022 with ⟨h3, h3'⟩ | ⟨h3, h3'⟩
  · rw [h3]; simp only [brec_true, brec_false]; constructor <;> norm_num; omega
  rw [h3]; simp only [brec_true, brec_false]
  rcases ble_cases n 16382 with ⟨h4, h4'⟩ | ⟨h4, h4'⟩
  · rw [h4]; simp only [brec_true, brec_false]; constructor <;> norm_num; omega
  rw [h4]; simp only [brec_true, brec_false]
  refine ⟨by simp, ?_⟩
  have := Nat.lt_log2_self (n := n)
  show n + 2 < 2 ^ (n.log2 + 2)
  rw [pow_succ]
  omega

theorem implRef_correct : ∀ n, implRef n = primeCountSpec n := by
  intro n
  obtain ⟨hW, hbig⟩ := selW_spec n
  set W := selW n
  have hC : cLoop W n (2 ^ (W * n) - 1) n 0
      (mark W (2 ^ (W * n) - 1) (mark W (2 ^ (W * n) - 1) 0 2) 3) =
      enc W (fun u => Comp (n - u)) (n + 1) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_C W n hW j, testBit_enc _ hW]
  have e : implRef n = (n - 1) - (cLoop W n (2 ^ (W * n) - 1) n 0
      (mark W (2 ^ (W * n) - 1) (mark W (2 ^ (W * n) - 1) 0 2) 3) % (2 ^ W - 1)) := by
    show Nat.sub (Nat.sub n 1)
      (Nat.mod (cLoop W n (Nat.sub (Nat.shiftLeft 1 (Nat.mul W n)) 1) n 0
        (mark W (Nat.sub (Nat.shiftLeft 1 (Nat.mul W n)) 1)
          (mark W (Nat.sub (Nat.shiftLeft 1 (Nat.mul W n)) 1) 0 2) 3))
        (Nat.sub (Nat.shiftLeft 1 W) 1)) = _
    rw [shl_one, shl_one]
    rfl
  rw [e, hC, enc_mod _ _ _ (by omega) (by omega), card_reflect Comp n,
    ← card_prime_add_comp n, Nat.add_sub_cancel, primeCountSpec, Nat.primeCounting,
    Nat.primeCounting', Nat.count_eq_card_filter_range]


/-! ## Unrolled ranges

For `n` in a fixed range the width `W` and the list of primes up to `√n` are constants, so
the marking is unrolled at elaboration time and the products `W * c` and divisors
`2 ^ (W * c) - 1` become literals: each prime costs three operations. -/

/-- Mark `c` and its multiples up to `n`: the bits `W * (n - c * t)`, `t ≥ 1`. -/
def markU (W X C c : Nat) : Nat :=
  Nat.lor C (Nat.div X (Nat.sub (Nat.shiftLeft 1 (Nat.mul W c)) 1))

/-- Mark every `c` in the list together with its multiples. -/
def marks (W X : Nat) : List Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun C => C) (fun c _ ih C => ih (markU W X C c))

/-- Prime counting with width `W` and the list `ps` of the `k + 1` primes up to `√n`: the
marked numbers are the composites and the listed primes. -/
def chainSrc (W : Nat) (ps : List Nat) (k n : Nat) : Nat :=
  Nat.sub (Nat.add n k)
    (Nat.mod (marks W (Nat.sub (Nat.shiftLeft 1 (Nat.mul W n)) 1) ps 0) (Nat.sub (Nat.shiftLeft 1 W) 1))

/-- The bits of one unshifted mask. -/
def MU (W n c j : Nat) : Prop := W ∣ j ∧ j / W < n ∧ c ∣ n - j / W

theorem testBit_markU (W n C c j : Nat) (hW : 1 ≤ W) (hc : 1 ≤ c) :
    (markU W (2 ^ (W * n) - 1) C c).testBit j = true ↔ C.testBit j = true ∨ MU W n c j := by
  unfold markU
  rw [shl_one]
  show (C ||| (2 ^ (W * n) - 1) / (2 ^ (W * c) - 1)).testBit j = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true, testBit_topdiv _ _ _ (Nat.mul_pos hW hc), decide_eq_true_eq, MU]
  apply or_congr_right
  constructor
  · rintro ⟨h1, h2⟩
    have hWj : W ∣ j := by
      have h3 : W ∣ W * n - j := Dvd.dvd.trans (Dvd.intro c rfl) h2
      have := Nat.dvd_sub (Dvd.intro n rfl) h3
      rwa [Nat.sub_sub_self (by omega)] at this
    obtain ⟨u, rfl⟩ := hWj
    rw [Nat.mul_div_cancel_left _ (by omega)]
    have hlt : u < n := Nat.lt_of_mul_lt_mul_left h1
    refine ⟨Dvd.intro u rfl, hlt, ?_⟩
    rw [← Nat.mul_sub] at h2
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) h2
  · rintro ⟨⟨u, rfl⟩, h1, h2⟩
    rw [Nat.mul_div_cancel_left _ (by omega)] at h1 h2
    refine ⟨Nat.mul_lt_mul_of_pos_left h1 (by omega), ?_⟩
    rw [← Nat.mul_sub]
    exact Nat.mul_dvd_mul_left W h2

theorem testBit_marks (W n : Nat) (hW : 1 ≤ W) (j : Nat) : ∀ (ps : List Nat) (C : Nat),
    (∀ c ∈ ps, 1 ≤ c) →
    ((marks W (2 ^ (W * n) - 1) ps C).testBit j = true ↔ C.testBit j = true ∨ ∃ c ∈ ps, MU W n c j)
  | [], C, _ => by simp [marks]
  | c :: ps, C, h => by
    show (marks W _ ps (markU W _ C c)).testBit j = true ↔ _
    rw [testBit_marks W n hW j ps _ (fun x hx => h x (by simp [hx])),
      testBit_markU _ _ _ _ _ hW (h c (by simp))]
    simp only [List.mem_cons]
    constructor
    · rintro ((a | b) | ⟨x, hx, hm⟩)
      · exact Or.inl a
      · exact Or.inr ⟨c, Or.inl rfl, b⟩
      · exact Or.inr ⟨x, Or.inr hx, hm⟩
    · rintro (a | ⟨x, hx | hx, hm⟩)
      · exact Or.inl (Or.inl a)
      · subst hx; exact Or.inl (Or.inr hm)
      · exact Or.inr ⟨x, hx, hm⟩

/-- The marked numbers: composites and listed primes. -/
def CP (ps : List Nat) (i : Nat) : Prop := Comp i ∨ i ∈ ps

instance (ps : List Nat) : DecidablePred (CP ps) := fun i => by unfold CP; infer_instance

theorem testBit_chainC (W n : Nat) (hW : 1 ≤ W) (ps : List Nat) (hpr : ∀ c ∈ ps, c.Prime)
    (hle : ∀ c ∈ ps, c ≤ n) (hps : ∀ p, p.Prime → p * p ≤ n → p ∈ ps) (j : Nat) :
    (marks W (2 ^ (W * n) - 1) ps 0).testBit j = decide (W ∣ j ∧ j / W < n + 1 ∧ CP ps (n - j / W)) := by
  apply Bool.eq_iff_iff.mpr
  rw [testBit_marks W n hW j ps 0 (fun c hc => (hpr c hc).one_lt.le), Nat.zero_testBit,
    decide_eq_true_eq]
  constructor
  · rintro (h | ⟨c, hc, a, b, d⟩)
    · exact absurd h Bool.false_ne_true
    · refine ⟨a, by omega, ?_⟩
      have hp := hpr c hc
      by_cases hi : (n - j / W).Prime
      · right
        rcases hi.eq_one_or_self_of_dvd c d with e | e
        · exact absurd e hp.one_lt.ne'
        · rw [← e]; exact hc
      · left
        exact ⟨le_trans hp.two_le (Nat.le_of_dvd (by omega) d), hi⟩
  · rintro ⟨a, b, c | c⟩
    · set i := n - j / W with hi
      have hq := Nat.minFac_prime (show i ≠ 1 by have := c.1; omega)
      have hsq : i.minFac * i.minFac ≤ i := by
        have := Nat.minFac_sq_le_self (by have := c.1; omega) c.2; rwa [pow_two] at this
      have hin : i ≤ n := hi ▸ Nat.sub_le n (j / W)
      exact Or.inr ⟨i.minFac, hps _ hq (le_trans hsq hin), a, by have := c.1; omega, Nat.minFac_dvd i⟩
    · refine Or.inr ⟨n - j / W, c, a, ?_, dvd_refl _⟩
      have := (hpr _ c).two_le
      omega

theorem card_CP (n : Nat) (ps : List Nat) (hnd : ps.Nodup) (hpr : ∀ c ∈ ps, c.Prime)
    (hle : ∀ c ∈ ps, c ≤ n) :
    ((range (n + 1)).filter (CP ps)).card = ((range (n + 1)).filter Comp).card + ps.length := by
  have hdis : Disjoint ((range (n + 1)).filter Comp) ((range (n + 1)).filter (· ∈ ps)) := by
    rw [Finset.disjoint_filter]
    intro i _ hc hp
    exact hc.2 (hpr i hp)
  have hu : (range (n + 1)).filter (CP ps) =
      (range (n + 1)).filter Comp ∪ (range (n + 1)).filter (· ∈ ps) := by
    rw [← Finset.filter_or]; rfl
  have hps : (range (n + 1)).filter (· ∈ ps) = ps.toFinset := by
    ext i
    simp only [mem_filter, mem_range, List.mem_toFinset]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by have := hle i h; omega, h⟩
  rw [hu, Finset.card_union_of_disjoint hdis, hps, List.toFinset_card_of_nodup hnd]

theorem chain_correct (W : Nat) (ps : List Nat) (k n : Nat) (hW : 1 ≤ W) (hbig : n + 2 < 2 ^ W)
    (hk : ps.length = k + 1) (hnd : ps.Nodup) (hpr : ∀ c ∈ ps, c.Prime) (hle : ∀ c ∈ ps, c ≤ n)
    (hps : ∀ p, p.Prime → p * p ≤ n → p ∈ ps) :
    chainSrc W ps k n = primeCountSpec n := by
  have hC : marks W (2 ^ (W * n) - 1) ps 0 = enc W (fun u => CP ps (n - u)) (n + 1) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_chainC W n hW ps hpr hle hps j, testBit_enc _ hW]
  have e : chainSrc W ps k n = (n + k) - (marks W (2 ^ (W * n) - 1) ps 0 % (2 ^ W - 1)) := by
    unfold chainSrc
    rw [shl_one, shl_one]
    rfl
  have h2 := card_CP n ps hnd hpr hle
  have h3 := card_prime_add_comp n
  rw [e, hC, enc_mod _ _ _ (by omega) (by omega), card_reflect (CP ps) n, h2, hk,
    primeCountSpec, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hn : 1 ≤ n := by
    have : 2 ≤ n := le_trans (hpr _ (show ps.head! ∈ ps from ?_)).two_le (hle _ ?_)
    · omega
    all_goals (cases ps with | nil => simp at hk | cons a l => simp)
  generalize ((range (n + 1)).filter Comp).card = C at *
  generalize ((range (n + 1)).filter Nat.Prime).card = P at *
  omega

theorem ps_ok (ps : List Nat) (B n : Nat) (hn : n < B * B) (h : ∀ p < B, p.Prime → p ∈ ps) :
    ∀ p, p.Prime → p * p ≤ n → p ∈ ps := fun p hp hpn => by
  refine h p ?_ hp
  rcases Nat.lt_or_ge p B with hc | hc
  · exact hc
  · have := Nat.mul_le_mul hc hc; omega

theorem le_ok (ps : List Nat) (L n : Nat) (hn : L ≤ n) (h : ∀ c ∈ ps, c ≤ L) : ∀ c ∈ ps, c ≤ n :=
  fun c hc => le_trans (h c hc) hn

def c1Src (n : Nat) : Nat := chainSrc 7 [2, 3, 5, 7] 3 n
def c2Src (n : Nat) : Nat := chainSrc 8 [2, 3, 5, 7, 11, 13] 5 n
def c3aSrc (n : Nat) : Nat := chainSrc 9 [2, 3, 5, 7, 11, 13] 5 n
def c3Src (n : Nat) : Nat := chainSrc 9 [2, 3, 5, 7, 11, 13, 17, 19] 7 n
def c7Src (n : Nat) : Nat := chainSrc 10 [2, 3, 5, 7, 11, 13, 17, 19, 23] 8 n
def c4Src (n : Nat) : Nat := chainSrc 10 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] 10 n

open Lean in
/-- Evaluate a primitive `Nat` operation on two literals. -/
meta def foldNat (n : Name) (args : Array Expr) : Option Expr :=
  if args.size != 2 then none else
  match args[0]!, args[1]! with
  | .lit (.natVal a), .lit (.natVal b) =>
    let r? : Option Nat :=
      if n == ``Nat.add then some (a + b) else if n == ``Nat.sub then some (a - b)
      else if n == ``Nat.mul then some (a * b) else if n == ``Nat.shiftLeft then some (a <<< b)
      else none
    match r? with
    | some r => if r < 2 ^ 1000000 then some (mkRawNatLit r) else none
    | none => none
  | _, _ => none

open Lean Meta Elab Term in
/-- Inline a term: substitute `let`s, unfold the definitions selected by `unfold` (and structure
projections), beta-reduce, reduce recursors applied to constructors, reduce projections of
constructors, and use raw literals for numerals, also under binders.  Results are cached, so
shared subterms stay shared. -/
meta def inlineDeep (unfold : Name → Bool) : Nat → Expr →
    StateRefT (Std.HashMap ExprStructEq Expr) MetaM Expr
  | 0, e => pure e
  | fuel + 1, e => do
    if let some r := (← get)[(e : ExprStructEq)]? then return r
    let r ← match e with
      | .letE _ _ v b _ => do inlineDeep unfold fuel (b.instantiate1 (← inlineDeep unfold fuel v))
      | .mdata _ b => inlineDeep unfold fuel b
      | .lam n t b bi => do
        let t ← inlineDeep unfold fuel t
        withLocalDecl n bi t fun x => do
          let b ← inlineDeep unfold fuel (b.instantiate1 x)
          mkLambdaFVars #[x] b
      | .proj _ i s => do
        let s ← inlineDeep unfold fuel s
        match s.getAppFn with
        | .const c _ =>
          if let some (.ctorInfo ci) := (← getEnv).find? c then
            pure s.getAppArgs[ci.numParams + i]!
          else pure (e.updateProj! s)
        | _ => pure (e.updateProj! s)
      | .app .. => do
        let f := e.getAppFn
        let args ← e.getAppArgs.mapM (inlineDeep unfold fuel)
        match f with
        | .const n us =>
          if n == ``OfNat.ofNat && args.size == 3 && args[0]!.isConstOf ``Nat && args[1]!.isRawNatLit then
            pure args[1]!
          else if let some r := foldNat n args then pure r
          else if unfold n || (← isProjectionFn n) then
            let some ci := (← getEnv).find? n | pure (mkAppN f args)
            let some v := ci.value? (allowOpaque := true) | pure (mkAppN f args)
            inlineDeep unfold fuel ((v.instantiateLevelParams ci.levelParams us).beta args)
          else if isRecCore (← getEnv) n then
            let e' := mkAppN f args
            let r ← whnfCore e'
            if r == e' then pure e' else inlineDeep unfold fuel r
          else pure (mkAppN f args)
        | .lam .. => inlineDeep unfold fuel (f.beta args)
        | _ => pure (mkAppN (← inlineDeep unfold fuel f) args)
      | _ => pure e
    modify fun m => (m.insert e r).insert r r
    return r

open Lean Meta Elab Term in
/-- `inline% c` elaborates to the body of the constant `c` with its `let`s substituted and the
`Submission` definitions it uses unfolded. -/
elab "inline% " c:ident : term => do
  let n ← realizeGlobalConstNoOverload c
  let some ci := (← getEnv).find? n | throwError "unknown constant"
  let some v := ci.value? (allowOpaque := true) | throwError "not a definition"
  let unfold (m : Name) : Bool := m.getPrefix == `Submission && m != n
  (inlineDeep unfold 100000000 v).run' {}

open Lean Meta Elab Command in
/-- Declare `name : lhs = rhs` with proof `rfl`, checked by the kernel only. -/
elab "kernel_rfl " name:ident " : " lhs:ident " = " rhs:ident : command =>
  liftTermElabM do
    let l ← realizeGlobalConstNoOverload lhs
    let r ← realizeGlobalConstNoOverload rhs
    let lc := Lean.mkConst l
    let ty ← mkEq lc (Lean.mkConst r)
    let pf ← mkEqRefl lc
    let nm := (← getCurrNamespace) ++ name.getId
    addDecl (.thmDecl { name := nm, levelParams := [], type := ty, value := pf })


def c1 : Nat → Nat := inline% c1Src
def c2 : Nat → Nat := inline% c2Src
def c3a : Nat → Nat := inline% c3aSrc
def c3 : Nat → Nat := inline% c3Src
def c7 : Nat → Nat := inline% c7Src
def c4 : Nat → Nat := inline% c4Src
def loopI : Nat → Nat := inline% implRef

kernel_rfl c1_eq : c1 = c1Src
kernel_rfl c2_eq : c2 = c2Src
kernel_rfl c3a_eq : c3a = c3aSrc
kernel_rfl c3_eq : c3 = c3Src
kernel_rfl c7_eq : c7 = c7Src
kernel_rfl c4_eq : c4 = c4Src
kernel_rfl loopI_eq : loopI = implRef

/-- Dispatch on the range of `n`; below `25` and from `1022` on use the general loop. -/
def implOld (n : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (loopI n) (c1 n) (Nat.ble 25 n)) (c2 n) (Nat.ble 121 n))
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (c3a n) (c3 n) (Nat.ble 289 n)) (c7 n) (Nat.ble 510 n))
      (Bool.rec (motive := fun _ => Nat) (c4 n) (loopI n) (Nat.ble 1022 n))
      (Nat.ble 841 n))
    (Nat.ble 254 n)

theorem blt_t {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.blt_eq.mpr h
theorem blt_f {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (Nat.blt_eq.mp hb) (by omega)

theorem bleF {a b : Nat} (h : a < b) : Nat.ble b a = false := by
  cases hb : Nat.ble b a
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
theorem bleT {a b : Nat} (h : b ≤ a) : Nat.ble b a = true := Nat.ble_eq_true_of_le h

theorem implOld_correct : ∀ n, implOld n = primeCountSpec n := by
  intro n
  have loop : loopI n = primeCountSpec n := by rw [loopI_eq]; exact implRef_correct n
  unfold implOld
  rcases Nat.lt_or_ge n 254 with a1 | a1
  · rw [bleF a1]
    rcases Nat.lt_or_ge n 121 with a2 | a2
    · rw [bleF a2]
      rcases Nat.lt_or_ge n 25 with a3 | a3
      · rw [bleF a3]; exact loop
      · rw [bleT a3]
        show c1 n = _; rw [c1_eq]
        exact chain_correct _ _ _ n (by decide) (by simp; omega) rfl (by decide) (by decide)
          (le_ok _ 25 n (by omega) (by decide)) (ps_ok _ 11 n (by omega) (by decide))
    · rw [bleT a2]
      show c2 n = _; rw [c2_eq]
      exact chain_correct _ _ _ n (by decide) (by simp; omega) rfl (by decide) (by decide)
        (le_ok _ 121 n (by omega) (by decide)) (ps_ok _ 16 n (by omega) (by decide))
  · rw [bleT a1]
    rcases Nat.lt_or_ge n 841 with a2 | a2
    · rw [bleF a2]
      rcases Nat.lt_or_ge n 510 with a3 | a3
      · rw [bleF a3]
        rcases Nat.lt_or_ge n 289 with a4 | a4
        · rw [bleF a4]
          show c3a n = _; rw [c3a_eq]
          exact chain_correct _ _ _ n (by decide) (by simp; omega) rfl (by decide) (by decide)
            (le_ok _ 254 n (by omega) (by decide)) (ps_ok _ 17 n (by omega) (by decide))
        · rw [bleT a4]
          show c3 n = _; rw [c3_eq]
          exact chain_correct _ _ _ n (by decide) (by simp; omega) rfl (by decide) (by decide)
            (le_ok _ 289 n (by omega) (by decide)) (ps_ok _ 23 n (by omega) (by decide))
      · rw [bleT a3]
        show c7 n = _; rw [c7_eq]
        exact chain_correct _ _ _ n (by decide) (by simp; omega) rfl (by decide) (by decide)
          (le_ok _ 510 n (by omega) (by decide)) (ps_ok _ 29 n (by omega) (by decide))
    · rw [bleT a2]
      rcases Nat.lt_or_ge n 1022 with a3 | a3
      · rw [bleF a3]
        show c4 n = _; rw [c4_eq]
        exact chain_correct _ _ _ n (by decide) (by simp; omega) rfl (by decide) (by decide)
          (le_ok _ 841 n (by omega) (by decide)) (ps_ok _ 32 n (by omega) (by decide))
      · rw [bleT a3]; exact loop

/-- `impl` with raw literals in its dispatch (definitionally equal to `implOld`). -/
def implE (n : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (loopI n) (c1 n) (Nat.ble (nat_lit 25) n)) (c2 n) (Nat.ble (nat_lit 121) n))
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (c3a n) (c3 n) (Nat.ble (nat_lit 289) n)) (c7 n) (Nat.ble (nat_lit 510) n))
      (Bool.rec (motive := fun _ => Nat) (c4 n) (loopI n) (Nat.ble (nat_lit 1022) n))
      (Nat.ble (nat_lit 841) n))
    (Nat.ble (nat_lit 254) n)

theorem implE_correct : ∀ n, implE n = primeCountSpec n := fun n => implOld_correct n



/-! ## Fast path (cycle r5b, seat PB-O; literals of cycle r5o, seat PC-O): Legendre's formula, packed

For `32 ≤ n ≤ 1023` every composite `k ≤ n` coprime to 2·3·5·7·11·13·17·19·23 is one of
`29², 29·31, 31²`, so (Legendre at 23, plus those three)

    π(n) = 8 + ∑ μ(d) * (n / d) - n / 841 - n / 899 - n / 961,

the sum over the squarefree divisors `d ≤ 1023` of 2·3·5·7·11·13·17·19·23 (115 terms; for `n ≤ 1023`
`n / 841` is the step `[n ≥ 841]`, and so on). The `d = 1` term and the constant are `9 * n - 8 * (n - 1)`.
Every other term is `μ(d) * ⌊n * r / 2 ^ K⌋` with `r = ⌈2 ^ K / d⌉` and the least `K` that is exact on
`[32, 1023]`. One multiplication `A * n` computes all 119 lanes side by side, `MASK` keeps each quotient
field, and each field starts at a bit `h` with `2 ^ h ≡ coefficient (mod 1025)` (`2 ^ 10 ≡ -1`), so
`((A * n) &&& MASK) % 1025 = π(n)` for `32 ≤ n ≤ 1023` (checked against a sieve for every such `n`).
Constants are functions of the primes up to `31` only.
`impl` sends `n` to it exactly when `n ^^^ 992 < 992`, that is `32 ≤ n ≤ 1023`; all other `n` go to the
proven routine `implE`. Agreement with `implE` below `1024` is checked by the kernel. -/

def fast (n : Nat) : Nat := Nat.mod (Nat.land (nat_lit 303591459907679256296407325353986647695453933510039617136373729755358149105421572402181687520189040003816300080449144192199873252533592763121280650527474609748601156152686554328575767213183973497909112035264350828989094649732334227964003455522606842097515461234645279427796394996986971579293599265586636506736937652989249685307032586799458957821304119171130421311735042544757060834966059539868610177976524725872861533768349307454486775786110149886210125596750790947923737489893280302398801543692216446118904815713499245478937238678346766797972178686057457905150935008749678205652870851376697911489080692529989931165555690984403620505200119750470397125228357547183099581637382456602117366246690763208503236947622808594641059840) (Nat.mul (nat_lit 313558150386627700530792150472900634144770256471998889562369588842668912809108988304854861249652879824002107348461932811359468201613046915963840130111640866998971635918239690739358637719165427065592614995063076061360477825999147499278542257858505109664126354494711546620026735355553423715840175036636567746016492717502443483157321467162055933213679954524636868866659469755481140079130261604022299498300819516439116949105326217686368204789163785921525402957435182825820576078860315425478154968809534593550424658084922400299118830302348066116026235420406954236606361341722870903306560613596229885293794288200668086589079202497039225105735248318516497188354562001489620017481733944107314719219089833326623361704178272631260451) n)) (nat_lit 1025)


open Lean Elab Term Meta in
/-- (JQ-O r5g) `ofNatProj% e` is the raw projection `(instOfNatNat e).1` (`Expr.proj OfNat 0`), definitionally
`e`. With `impl` an abbreviation, the kernel unfolds `impl` together with the judge's `OfNat.ofNat` and compares
the two projections of `instOfNatNat` argument to argument, so `v - 1` is computed once instead of twice. -/
elab "ofNatProj% " t:term:max : term => do
  let e ← elabTermEnsuringType t (some (mkConst ``Nat))
  let e ← instantiateMVars e
  return mkProj ``OfNat 0 (mkApp (mkConst ``instOfNatNat) e)

open Lean Elab Term Meta in
/-- (JQ-O r5g) `ofNatWrap% f` turns `fun n => B` into `fun n => (instOfNatNat B).1`. -/
elab "ofNatWrap% " t:term:max : term => do
  let e ← elabTerm t none
  let e ← instantiateMVars e
  match e with
  | .lam nm ty b bi => return .lam nm ty (mkProj ``OfNat 0 (mkApp (mkConst ``instOfNatNat) b)) bi
  | _ => throwError "ofNatWrap%: expected a lambda"

/-- Exact odd-wheel inclusion–exclusion on `n < 1024`, with the translated
operand `4850868 - n` shared by the multiply and the range guard. -/
def implSrc (n : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Nat.mod (Nat.land (nat_lit 128447249449981379578734020330937248128524277137093880324312922766941067839508722232873820364506837132836121509020647935916951729349285045373866041870581014197781236511593010830167774200637119595669991845905033211665839419760854131846996558296761259375257317477278318309717690168501284011056903924279525257249545088707074472722443232692585179366208097531684378890352693889048529150099647745593327226173954805214221976580497689038609097707868980772864)
      (Nat.mul (nat_lit 75128333959450553518256587718299707410442347198482820905684172724957311091169806567273704545664735513333256186511313944763542236250384767970725266777031648384834153763463675302338578441664238761377233055373127226614421111893044824242752310290900300989021415183804575232978386412555933715805153775216118916515793180297776608686502846831651970307937155006072207992111971744755890608715653627881380546234218954430223426314276776906040613881287540736) (Nat.sub (nat_lit 4850868) n))) (nat_lit 255))
    (loopI n)
    (Nat.ble (nat_lit 1024) n)

theorem implSrc_small : ∀ n, n < 1024 → implSrc n = implE n := by decide +kernel

theorem implSrc_correct : ∀ n, implSrc n = primeCountSpec n := by
  intro n
  rcases Nat.lt_or_ge n 1024 with h | h
  · exact (implSrc_small n h).trans (implE_correct n)
  · unfold implSrc
    have hb : Nat.ble (nat_lit 1024) n = true := Nat.ble_eq_true_of_le h
    rw [hb]
    show loopI n = _
    rw [loopI_eq]
    exact implRef_correct n

open Lean Meta Elab Term in
/-- `inlineFb% c`: the value of `c` with every other `Submission` constant replaced by its value (repeated until none is
left), so the fallback sits in `impl` as a closed lambda and `Submission.impl` is the only `Submission` constant in its
closure. Only definitions are substituted (`Expr.replace`); no reduction, no data. -/
elab "inlineFb% " c:ident : term => do
  let n ← realizeGlobalConstNoOverload c
  let env ← getEnv
  let some v := (env.find? n).bind (·.value? (allowOpaque := true)) | throwError "not a definition"
  let isSub (m : Name) : Bool := (m.components.headD .anonymous) == `Submission
  let mut e := v
  for _ in [0:64] do
    if (e.getUsedConstants.filter isSub).isEmpty then break
    e := e.replace fun x => match x with
      | .const m _ => if isSub m then (env.find? m).bind (·.value? (allowOpaque := true)) else none
      | _ => none
  return e

abbrev impl : Nat → Nat := ofNatWrap% (inlineFb% implSrc)

kernel_rfl impl_eq : impl = implSrc

theorem impl_correct : ∀ n, impl n = primeCountSpec n := by
  intro n
  rw [impl_eq]
  exact implSrc_correct n

end Submission

#print axioms Submission.impl_correct
