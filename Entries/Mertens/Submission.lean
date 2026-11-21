module

public import Entries.Mertens.Spec
public import Lean.Elab.Command

@[expose] public section


namespace Submission
open Finset

/-- Newton step towards `√n`. -/
def nstep (n x : Nat) : Nat := Nat.div (Nat.add x (Nat.div n x)) 2

/-- A field width with `n + 2 < 2 ^ W`. -/
def selW (n : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat) (Nat.add (Nat.log2 n) 2) 15 (Nat.ble n 16382))
        11 (Nat.ble n 1022))
      9 (Nat.ble n 254))
    7 (Nat.ble n 62)

/-- A starting guess for `√n`. -/
def selG (n : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) (Nat.shiftLeft 1 (Nat.add (Nat.div (Nat.log2 n) 2) 1)) 32
        (Nat.ble n 1023))
      16 (Nat.ble n 255))
    8 (Nat.ble n 63)

/-- `∑ f(s) · #{p prime : T < p ≤ n / s}` over `s = s₀, s₀ - 1, …`, two values per step. -/
def sLoop (W n Pm m msk fuel : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ acc => acc)
    (fun _ ih s F acc =>
      ih (Nat.sub s 2) (Nat.shiftRight F (Nat.add W W))
        (Nat.add (Nat.add acc
            (Nat.mul (Nat.land F msk)
              (Nat.mod (Nat.shiftRight Pm (Nat.mul W (Nat.sub n (Nat.div n s)))) m)))
          (Nat.mul (Nat.land (Nat.shiftRight F W) msk)
            (Nat.mod (Nat.shiftRight Pm (Nat.mul W (Nat.sub n (Nat.div n (Nat.sub s 1))))) m))))
      fuel

/-- Assemble the result from the composite mask `C`, the parity mask `O` and the
non-squarefree mask `Z`. -/
def fin (W n N X T m C O Z : Nat) : Int :=
  let G := Nat.div X m
  let sh := Nat.mul W (Nat.sub n T)
  let Pm := Nat.land (Nat.xor G (Nat.lor C (Nat.shiftLeft 1 (Nat.sub N W))))
    (Nat.sub (Nat.shiftLeft 1 sh) 1)
  let SF := Nat.xor G Z
  let Od := Nat.land SF O
  let Ev := Nat.xor SF Od
  let K := Nat.shiftLeft 1 (Nat.mul W T)
  let S := sLoop W n Pm m (Nat.add 1 K) (Nat.div (Nat.add T 1) 2) T
    (Nat.add (Nat.shiftRight Ev sh) (Nat.mul (Nat.shiftRight Od sh) K)) 0
  let pos := Nat.add (Nat.mod Ev m) (Nat.mul 2 (Nat.div S K))
  let neg := Nat.add (Nat.mod Od m) (Nat.mul 2 (Nat.mod S K))
  Bool.rec (motive := fun _ => Int) (Int.negSucc (Nat.sub (Nat.sub neg pos) 1))
    (Int.ofNat (Nat.sub pos neg)) (Nat.ble neg pos)

/-- Process the candidate `c` (when `c ≤ T`), then continue with `k`. -/
def cand (W n N X T c : Nat) (k : Nat → Nat → Nat → Int) (C O Z : Nat) : Int :=
  let a := Nat.mul W c
  let Mc := Nat.div X (Nat.sub (Nat.shiftLeft 1 a) 1)
  let t := Nat.ble c T
  k (Bool.rec (motive := fun _ => Nat) C (Nat.lor C (Nat.shiftRight Mc a)) t)
    (Bool.rec (motive := fun _ => Nat) O
      (Bool.rec (motive := fun _ => Nat) (Nat.xor O Mc) O
        (Nat.beq (Nat.land (Nat.shiftRight C (Nat.sub N a)) 1) 1)) t)
    (Bool.rec (motive := fun _ => Nat) Z
      (Nat.lor Z (Nat.div X (Nat.sub (Nat.shiftLeft 1 (Nat.mul a c)) 1))) t)

/-- The candidates `b + 5`, `b + 7`, `b + 11`, … while `b + 5 ≤ T`. -/
def cLoop (W n N X T m fuel : Nat) : Nat → Nat → Nat → Nat → Int :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Int)
    (fun _ C O Z => fin W n N X T m C O Z)
    (fun _ ih b C O Z =>
      Bool.rec (motive := fun _ => Int) (fin W n N X T m C O Z)
        (cand W n N X T (Nat.add b 5) (cand W n N X T (Nat.add b 7) (ih (Nat.add b 6))) C O Z)
        (Nat.ble (Nat.add b 5) T)) fuel

/-- The Mertens function. -/
def implRef (n : Nat) : Int :=
  let W := selW n
  let T := nstep n (nstep n (selG n))
  let N := Nat.mul W n
  let X := Nat.sub (Nat.shiftLeft 1 N) 1
  cand W n N X T 2 (cand W n N X T 3 (cLoop W n N X T (Nat.sub (Nat.shiftLeft 1 W) 1) (Nat.add T 1) 0))
    0 0 0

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

theorem shl_one (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  rw [show Nat.shiftLeft 1 k = 1 <<< k from rfl, Nat.shiftLeft_eq, Nat.one_mul]

theorem brec_false {α : Type} (x y : α) : Bool.rec (motive := fun _ => α) x y false = x := rfl
theorem brec_true {α : Type} (x y : α) : Bool.rec (motive := fun _ => α) x y true = y := rfl

theorem ble_cases (a b : Nat) : (Nat.ble a b = true ∧ a ≤ b) ∨ (Nat.ble a b = false ∧ b < a) := by
  cases h : Nat.ble a b
  · right; refine ⟨rfl, ?_⟩
    have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; exact Bool.noConfusion h
    omega
  · left; exact ⟨rfl, Nat.le_of_ble_eq_true h⟩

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


/-! ### Reversed encodings: `i ≤ n` sits at bit `W * (n - i)`. -/

/-- The mask of `{i ≤ n | S i}` in reversed order. -/
def renc (W n : Nat) (S : Nat → Prop) [DecidablePred S] : Nat := enc W (fun u => S (n - u)) (n + 1)

section
variable {W : Nat} (hW : 1 ≤ W)
include hW

theorem testBit_renc (n : Nat) (S : Nat → Prop) [DecidablePred S] (j : Nat) :
    (renc W n S).testBit j = decide (W ∣ j ∧ j / W < n + 1 ∧ S (n - j / W)) :=
  testBit_enc W hW _ _ j

theorem renc_ext (n : Nat) (S : Nat → Prop) [DecidablePred S] (x : Nat)
    (h : ∀ j, x.testBit j = true ↔ (W ∣ j ∧ j / W < n + 1 ∧ S (n - j / W))) : x = renc W n S := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_renc hW]
  apply Bool.eq_iff_iff.mpr
  rw [h, decide_eq_true_eq]

theorem renc_mod (n : Nat) (S : Nat → Prop) [DecidablePred S] (hn : n + 2 < 2 ^ W) :
    renc W n S % (2 ^ W - 1) = ((range (n + 1)).filter S).card := by
  rw [renc, enc_mod _ _ _ (by omega) (by omega), card_reflect]

theorem renc_xor (n : Nat) (S S' : Nat → Prop) [DecidablePred S] [DecidablePred S'] :
    renc W n S ^^^ renc W n S' = renc W n (fun i => ¬ (S i ↔ S' i)) := by
  apply renc_ext hW
  intro j
  rw [Nat.testBit_xor, testBit_renc hW, testBit_renc hW]
  by_cases h1 : W ∣ j ∧ j / W < n + 1
  · by_cases h2 : S (n - j / W) <;> by_cases h3 : S' (n - j / W) <;> simp [h1, h2, h3]
  · have : ∀ P : Prop, ¬ (W ∣ j ∧ j / W < n + 1 ∧ P) := fun P h => h1 ⟨h.1, h.2.1⟩
    simp only [decide_eq_false (this _), Bool.xor_false, Bool.false_eq_true, false_iff]
    exact this _

theorem renc_and (n : Nat) (S S' : Nat → Prop) [DecidablePred S] [DecidablePred S'] :
    renc W n S &&& renc W n S' = renc W n (fun i => S i ∧ S' i) := by
  apply renc_ext hW
  intro j
  rw [Nat.testBit_and, testBit_renc hW, testBit_renc hW]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  tauto

theorem renc_or (n : Nat) (S S' : Nat → Prop) [DecidablePred S] [DecidablePred S'] :
    renc W n S ||| renc W n S' = renc W n (fun i => S i ∨ S' i) := by
  apply renc_ext hW
  intro j
  rw [Nat.testBit_or, testBit_renc hW, testBit_renc hW]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  tauto

theorem renc_congr (n : Nat) (S S' : Nat → Prop) [DecidablePred S] [DecidablePred S']
    (h : ∀ i ≤ n, S i ↔ S' i) : renc W n S = renc W n S' := by
  apply renc_ext hW
  intro j
  rw [testBit_renc hW, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, b, (h _ (Nat.sub_le _ _)).1 c⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, b, (h _ (Nat.sub_le _ _)).2 c⟩

/-- Keep the entries `i > T`. -/
theorem renc_low (n T : Nat) (S : Nat → Prop) [DecidablePred S] :
    renc W n S &&& (2 ^ (W * (n - T)) - 1) = renc W n (fun i => S i ∧ T < i) := by
  apply renc_ext hW
  intro j
  rw [Nat.testBit_and, testBit_renc hW, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨u, rfl⟩, b, c⟩, d⟩
    rw [Nat.mul_div_cancel_left _ (by omega)] at b c ⊢
    have : u < n - T := Nat.lt_of_mul_lt_mul_left d
    exact ⟨⟨u, rfl⟩, b, c, by omega⟩
  · rintro ⟨⟨u, rfl⟩, b, c, d⟩
    rw [Nat.mul_div_cancel_left _ (by omega)] at b c d ⊢
    exact ⟨⟨⟨u, rfl⟩, b, c⟩, Nat.mul_lt_mul_of_pos_left (by omega) (by omega)⟩

/-- Restrict to the entries `i ≤ y`. -/
theorem renc_shift (n y : Nat) (hy : y ≤ n) (S : Nat → Prop) [DecidablePred S] :
    renc W n S >>> (W * (n - y)) = renc W y S := by
  apply renc_ext hW
  intro j
  rw [Nat.testBit_shiftRight, testBit_renc hW, decide_eq_true_eq]
  have e : (W * (n - y) + j) / W = (n - y) + j / W := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.add_comm]
  rw [e]
  have h1 : W ∣ W * (n - y) + j ↔ W ∣ j := (Nat.dvd_add_right (Dvd.intro _ rfl))
  rw [h1, show n - (n - y + j / W) = y - j / W by omega]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, by omega, c⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, by omega, c⟩

/-- Multiples of `c`. -/
theorem multMask (n c : Nat) (hc : 1 ≤ c) :
    (2 ^ (W * n) - 1) / (2 ^ (W * c) - 1) = renc W n (fun i => 1 ≤ i ∧ c ∣ i) := by
  apply renc_ext hW
  intro j
  rw [testBit_topdiv _ _ _ (Nat.mul_pos hW hc), decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hWj : W ∣ j := by
      have h3 : W ∣ W * n - j := Dvd.dvd.trans (Dvd.intro c rfl) h2
      have := Nat.dvd_sub (Dvd.intro n rfl) h3
      rwa [Nat.sub_sub_self (by omega)] at this
    obtain ⟨u, rfl⟩ := hWj
    rw [Nat.mul_div_cancel_left _ (by omega)]
    have hlt : u < n := Nat.lt_of_mul_lt_mul_left h1
    refine ⟨Dvd.intro u rfl, by omega, by omega, ?_⟩
    rw [← Nat.mul_sub] at h2
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) h2
  · rintro ⟨⟨u, rfl⟩, h1, h2, h3⟩
    rw [Nat.mul_div_cancel_left _ (by omega)] at h1 h2 h3
    refine ⟨Nat.mul_lt_mul_of_pos_left (by omega) (by omega), ?_⟩
    rw [← Nat.mul_sub]
    exact Nat.mul_dvd_mul_left W h3

/-- Multiples `2c, 3c, …` of `c`. -/
theorem markMask (n c : Nat) (hc : 1 ≤ c) :
    ((2 ^ (W * n) - 1) / (2 ^ (W * c) - 1)) >>> (W * c) = renc W n (fun i => c < i ∧ c ∣ i) := by
  apply renc_ext hW
  intro j
  rw [Nat.testBit_shiftRight, testBit_topdiv _ _ _ (Nat.mul_pos hW hc), decide_eq_true_eq]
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
    refine ⟨Dvd.intro u rfl, by omega, by omega, ?_⟩
    have e2 : W * n - (W * c + W * u) = W * (n - c - u) := by
      rw [Nat.mul_sub, Nat.mul_sub]; omega
    rw [e2] at h2
    have h5 : c ∣ n - c - u := Nat.dvd_of_mul_dvd_mul_left (by omega) h2
    have h6 := Nat.dvd_add h5 (dvd_refl c)
    rwa [show n - c - u + c = n - u by omega] at h6
  · rintro ⟨⟨u, rfl⟩, -, h1, h2⟩
    rw [Nat.mul_div_cancel_left _ (by omega)] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [← Nat.mul_add]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    · have e2 : W * n - (W * c + W * u) = W * (n - u - c) := by
        rw [Nat.mul_sub, Nat.mul_sub]; omega
      rw [e2]
      exact Nat.mul_dvd_mul_left W (Nat.dvd_sub h2 (dvd_refl c))

/-- The entry `i = 1`. -/
theorem oneMask (n : Nat) (hn : 1 ≤ n) : 2 ^ (W * n - W) = renc W n (fun i => i = 1) := by
  apply renc_ext hW
  intro j
  rw [Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro rfl
    rw [show W * n - W = W * (n - 1) by rw [Nat.mul_sub, Nat.mul_one],
      Nat.mul_div_cancel_left _ (by omega)]
    exact ⟨Dvd.intro _ rfl, by omega, by omega⟩
  · rintro ⟨⟨u, rfl⟩, h1, h2⟩
    rw [Nat.mul_div_cancel_left _ (by omega)] at h1 h2
    rw [show u = n - 1 by omega, Nat.mul_sub, Nat.mul_one]

/-- Reading the entry `c`. -/
theorem renc_bit (n c : Nat) (hc : c ≤ n) (S : Nat → Prop) [DecidablePred S] :
    (renc W n S).testBit (W * n - W * c) = decide (S c) := by
  rw [testBit_renc hW, ← Nat.mul_sub, Nat.mul_div_cancel_left _ (by omega),
    Nat.sub_sub_self hc]
  simp [Dvd.intro (n - c) rfl, show n - c < n + 1 by omega]

end

theorem beq_land_one (C k : Nat) : Nat.beq (Nat.land (Nat.shiftRight C k) 1) 1 = C.testBit k := by
  have h1 : Nat.land (Nat.shiftRight C k) 1 = (C >>> k) % 2 := Nat.and_one_is_mod _
  have h2 : C.testBit k = (1 &&& (C >>> k) != 0) := rfl
  rw [h1, h2, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (C >>> k) with h | h <;> rw [h] <;> rfl



/-! ### The candidate loop -/

/-- The candidates `2, 3` and `6k ± 1 ≥ 5`; every prime is one. -/
def IsCand (c : Nat) : Prop := c = 2 ∨ c = 3 ∨ (5 ≤ c ∧ (c % 6 = 1 ∨ c % 6 = 5))

theorem prime_cand {p : Nat} (hp : p.Prime) : IsCand p := by
  have h2 := hp.two_le
  by_cases e2 : p = 2
  · exact Or.inl e2
  by_cases e3 : p = 3
  · exact Or.inr (Or.inl e3)
  right; right
  have hp2 : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with e | e
    · have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero e); omega
    · exact e
  have hp3 : p % 3 ≠ 0 := fun e => by
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero e); omega
  have h4 : p ≠ 4 := by omega
  exact ⟨by omega, by omega⟩

theorem cand_two_le {c : Nat} (h : IsCand c) : 2 ≤ c := by
  rcases h with h | h | ⟨h, -⟩ <;> omega

section
variable (T L : Nat)

/-- Composites marked by the candidates `< L` (and `≤ T`). -/
def CP (i : Nat) : Prop := ∃ c, IsCand c ∧ c < L ∧ c ≤ T ∧ c < i ∧ c ∣ i
/-- Odd number of prime factors among the primes `< L` (and `≤ T`). -/
def OP (i : Nat) : Prop :=
  1 ≤ i ∧ Odd ((range L).filter (fun p => p ≤ T ∧ p.Prime ∧ p ∣ i)).card
/-- Divisible by the square of a candidate `< L` (and `≤ T`). -/
def ZP (i : Nat) : Prop := 1 ≤ i ∧ ∃ c, IsCand c ∧ c < L ∧ c ≤ T ∧ c * c ∣ i

end

open Classical in
noncomputable instance (T L : Nat) : DecidablePred (CP T L) := fun _ => Classical.propDecidable _
open Classical in
noncomputable instance (T L : Nat) : DecidablePred (OP T L) := fun _ => Classical.propDecidable _
open Classical in
noncomputable instance (T L : Nat) : DecidablePred (ZP T L) := fun _ => Classical.propDecidable _

section
variable {T L c : Nat} (hc : IsCand c) (hLc : L ≤ c) (hgap : ∀ x, L ≤ x → x < c → ¬ IsCand x)
include hc hLc hgap

theorem lt_succ_cand {c' : Nat} (h1 : IsCand c') (h2 : c' < c + 1) : c' < L ∨ c' = c := by
  by_contra h
  push Not at h
  exact hgap c' h.1 (by omega) h1

theorem CP_succ (i : Nat) : CP T (c + 1) i ↔ CP T L i ∨ (c ≤ T ∧ c < i ∧ c ∣ i) := by
  constructor
  · rintro ⟨c', h1, h2, h3, h4, h5⟩
    rcases lt_succ_cand hc hLc hgap h1 h2 with h | rfl
    · exact Or.inl ⟨c', h1, h, h3, h4, h5⟩
    · exact Or.inr ⟨h3, h4, h5⟩
  · rintro (⟨c', h1, h2, h3, h4, h5⟩ | ⟨h3, h4, h5⟩)
    · exact ⟨c', h1, by omega, h3, h4, h5⟩
    · exact ⟨c, hc, by omega, h3, h4, h5⟩

theorem ZP_succ (i : Nat) : ZP T (c + 1) i ↔ ZP T L i ∨ (c ≤ T ∧ 1 ≤ i ∧ c * c ∣ i) := by
  constructor
  · rintro ⟨hi, c', h1, h2, h3, h5⟩
    rcases lt_succ_cand hc hLc hgap h1 h2 with h | rfl
    · exact Or.inl ⟨hi, c', h1, h, h3, h5⟩
    · exact Or.inr ⟨h3, hi, h5⟩
  · rintro (⟨hi, c', h1, h2, h3, h5⟩ | ⟨h3, hi, h5⟩)
    · exact ⟨hi, c', h1, by omega, h3, h5⟩
    · exact ⟨hi, c, hc, by omega, h3, h5⟩

theorem filter_succ (i : Nat) :
    (range (c + 1)).filter (fun p => p ≤ T ∧ p.Prime ∧ p ∣ i) =
      if c ≤ T ∧ c.Prime ∧ c ∣ i then insert c ((range L).filter (fun p => p ≤ T ∧ p.Prime ∧ p ∣ i))
      else (range L).filter (fun p => p ≤ T ∧ p.Prime ∧ p ∣ i) := by
  ext p
  have key : p < c + 1 ∧ (p ≤ T ∧ p.Prime ∧ p ∣ i) ↔
      (p < L ∧ (p ≤ T ∧ p.Prime ∧ p ∣ i)) ∨ (p = c ∧ (c ≤ T ∧ c.Prime ∧ c ∣ i)) := by
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_succ_cand hc hLc hgap (prime_cand h2.2.1) h1 with h | rfl
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨rfl, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h2⟩
  split_ifs with h
  · simp only [mem_filter, mem_range, mem_insert]
    rw [key]
    constructor
    · rintro (h' | ⟨rfl, -⟩)
      · exact Or.inr h'
      · exact Or.inl rfl
    · rintro (rfl | h')
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl h'
  · simp only [mem_filter, mem_range]
    rw [key]
    constructor
    · rintro (h' | ⟨rfl, h'⟩)
      · exact h'
      · exact absurd h' h
    · exact Or.inl

theorem OP_succ (i : Nat) :
    OP T (c + 1) i ↔ ¬ (OP T L i ↔ (c ≤ T ∧ c.Prime ∧ 1 ≤ i ∧ c ∣ i)) := by
  unfold OP
  rw [filter_succ hc hLc hgap]
  by_cases h : c ≤ T ∧ c.Prime ∧ c ∣ i
  · rw [ite_eq_left h, card_insert_of_notMem (by simp only [mem_filter, mem_range]; omega), Nat.odd_add_one]
    by_cases hi : 1 ≤ i <;> simp [hi, h]
  · rw [ite_eq_right h]
    have : ¬ (c ≤ T ∧ c.Prime ∧ 1 ≤ i ∧ c ∣ i) := fun h' => h ⟨h'.1, h'.2.1, h'.2.2.2⟩
    simp only [this, iff_false, not_not]

end

section
variable {W : Nat} (hW : 1 ≤ W)
include hW

theorem renc_zero (n : Nat) (S : Nat → Prop) [DecidablePred S] (h : ∀ i ≤ n, ¬ S i) :
    renc W n S = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_renc hW, Nat.zero_testBit, decide_eq_false]
  rintro ⟨-, -, h'⟩
  exact h _ (Nat.sub_le _ _) h'

theorem cand_eq (n N X T c : Nat) (k : Nat → Nat → Nat → Int) (C O Z : Nat) :
    cand W n N X T c k C O Z =
      k (Bool.rec (motive := fun _ => Nat) C (C ||| ((X / (2 ^ (W * c) - 1)) >>> (W * c)))
          (Nat.ble c T))
        (Bool.rec (motive := fun _ => Nat) O
          (Bool.rec (motive := fun _ => Nat) (O ^^^ (X / (2 ^ (W * c) - 1))) O
            (C.testBit (N - W * c))) (Nat.ble c T))
        (Bool.rec (motive := fun _ => Nat) Z (Z ||| (X / (2 ^ (W * c * c) - 1))) (Nat.ble c T)) := by
  unfold cand
  dsimp only
  rw [shl_one, shl_one, beq_land_one]
  rfl

theorem cand_spec (n T L c : Nat) (hc : IsCand c) (hLc : L ≤ c)
    (hgap : ∀ x, L ≤ x → x < c → ¬ IsCand x) (k : Nat → Nat → Nat → Int) :
    cand W n (W * n) (2 ^ (W * n) - 1) T c k (renc W n (CP T L)) (renc W n (OP T L))
        (renc W n (ZP T L)) =
      k (renc W n (CP T (c + 1))) (renc W n (OP T (c + 1))) (renc W n (ZP T (c + 1))) := by
  have hc1 : 1 ≤ c := by have := cand_two_le hc; omega
  rw [cand_eq hW]
  rcases ble_cases c T with ⟨hb, hcT⟩ | ⟨hb, hcT⟩
  · rw [hb]
    simp only [brec_true]
    congr 1
    · rw [markMask hW _ _ hc1, renc_or hW]
      apply renc_congr hW
      intro i _
      rw [CP_succ hc hLc hgap]
      simp [hcT]
    · by_cases hcn : c ≤ n
      · rw [renc_bit hW _ _ hcn]
        have hcp : CP T L c ↔ ¬ c.Prime := by
          constructor
          · rintro ⟨c', h1, -, -, h4, h5⟩ hp
            rcases hp.eq_one_or_self_of_dvd c' h5 with e | e
            · have := cand_two_le h1; omega
            · omega
          · intro hnp
            have h2 := cand_two_le hc
            have hm := Nat.minFac_prime (show c ≠ 1 by omega)
            have hlt : c.minFac < c := by
              rcases Nat.lt_or_ge c.minFac c with h | h
              · exact h
              · have h' := Nat.minFac_le (show 0 < c by omega)
                have e : c.minFac = c := by omega
                rw [e] at hm
                exact absurd hm hnp
            have hL : c.minFac < L := by
              by_contra h
              exact hgap _ (by omega) hlt (prime_cand hm)
            exact ⟨c.minFac, prime_cand hm, hL, by omega, hlt, Nat.minFac_dvd c⟩
        by_cases hp : c.Prime
        · have : ¬ CP T L c := fun h => hcp.1 h hp
          rw [decide_eq_false this]
          simp only [brec_false]
          rw [multMask hW _ _ hc1, renc_xor hW]
          apply renc_congr hW
          intro i _
          rw [OP_succ hc hLc hgap]
          simp [hcT, hp]
        · have : CP T L c := hcp.2 hp
          rw [decide_eq_true this]
          simp only [brec_true]
          apply renc_congr hW
          intro i _
          rw [OP_succ hc hLc hgap]
          simp [hp]
      · have hM : (2 ^ (W * n) - 1) / (2 ^ (W * c) - 1) = 0 := by
          rw [multMask hW _ _ hc1]
          apply renc_zero hW
          rintro i hi ⟨h1, h2⟩
          have := Nat.le_of_dvd (by omega) h2
          omega
        have hO : (renc W n (OP T (c + 1))) = renc W n (OP T L) := by
          apply renc_congr hW
          intro i hi
          rw [OP_succ hc hLc hgap]
          have : ¬ (c ≤ T ∧ c.Prime ∧ 1 ≤ i ∧ c ∣ i) := by
            rintro ⟨-, -, h1, h2⟩
            have := Nat.le_of_dvd (by omega) h2
            omega
          simp only [this, iff_false, not_not]
        rw [hM, Nat.xor_zero, hO]
        cases (renc W n (CP T L)).testBit (W * n - W * c) <;> rfl
    · rw [show W * c * c = W * (c * c) by ring, multMask hW _ _ (Nat.mul_pos hc1 hc1), renc_or hW]
      apply renc_congr hW
      intro i _
      rw [ZP_succ hc hLc hgap]
      simp [hcT]
  · rw [hb]
    simp only [brec_false]
    have hCP : ∀ i, CP T (c + 1) i ↔ CP T L i := fun i => by
      rw [CP_succ hc hLc hgap]; simp [show ¬ c ≤ T by omega]
    have hZP : ∀ i, ZP T (c + 1) i ↔ ZP T L i := fun i => by
      rw [ZP_succ hc hLc hgap]; simp [show ¬ c ≤ T by omega]
    have hOP : ∀ i, OP T (c + 1) i ↔ OP T L i := fun i => by
      rw [OP_succ hc hLc hgap]; simp [show ¬ c ≤ T by omega]
    rw [renc_congr hW n _ _ (fun i _ => hCP i), renc_congr hW n _ _ (fun i _ => hOP i),
      renc_congr hW n _ _ (fun i _ => hZP i)]

end

section PartE
open Classical
theorem moebius_sq (i : Nat) (hi : 1 ≤ i) (hsf : Squarefree i) :
    (ArithmeticFunction.moebius i : Int) = (-1) ^ i.primeFactors.card := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsf,
    ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree (by omega)).2 hsf,
    ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

/-- No square of a prime `≤ T` divides `i`. -/
def SqT (T i : Nat) : Prop := ∀ p, p.Prime → p ≤ T → ¬ p * p ∣ i

/-- The number of primes `≤ T` dividing `i`. -/
def wT (T i : Nat) : Nat := ((range (T + 1)).filter (fun p => p.Prime ∧ p ∣ i)).card

/-- `i` has a prime factor `> T`. -/
def Rough (T i : Nat) : Prop := ∃ q, q.Prime ∧ T < q ∧ q ∣ i

/-- The Möbius function of the `T`-smooth part. -/
noncomputable def aT (T i : Nat) : Int := if SqT T i then (-1) ^ wT T i else 0

/-- The number of primes `p` with `T < p ≤ x`. -/
def cnt (T x : Nat) : Nat := ((range (x + 1)).filter (fun p => p.Prime ∧ T < p)).card

section
variable {n T : Nat}

theorem two_rough (hT : n < (T + 1) * (T + 1)) {i q q' : Nat} (hi : 1 ≤ i) (hin : i ≤ n)
    (hq : q.Prime) (hTq : T < q) (hqi : q ∣ i) (hq' : q'.Prime) (hTq' : T < q') (hqi' : q' ∣ i) :
    q = q' := by
  by_contra hne
  have hcop : Nat.Coprime q q' := (Nat.coprime_primes hq hq').2 hne
  have hd : q * q' ∣ i := hcop.mul_dvd_of_dvd_of_dvd hqi hqi'
  have h1 := Nat.le_of_dvd (by omega) hd
  have h2 : (T + 1) * (T + 1) ≤ q * q' := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem sqT_iff (hT : n < (T + 1) * (T + 1)) {i : Nat} (hi : 1 ≤ i) (hin : i ≤ n) :
    SqT T i ↔ Squarefree i := by
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p hp hpp
    by_cases hpT : p ≤ T
    · exact h p hp hpT hpp
    · have h1 := Nat.le_of_dvd (by omega) hpp
      have h2 : (T + 1) * (T + 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
      omega
  · intro h p hp _ hpp
    exact h p hp hpp

theorem moebius_eq_aT (hT : n < (T + 1) * (T + 1)) {i : Nat} (hi : 1 ≤ i) (hin : i ≤ n) :
    (ArithmeticFunction.moebius i : Int) = if Rough T i then - aT T i else aT T i := by
  classical
  by_cases hs : SqT T i
  · have hsf := (sqT_iff hT hi hin).1 hs
    rw [moebius_sq i hi hsf]
    have hsplit : i.primeFactors = (range (T + 1)).filter (fun p => p.Prime ∧ p ∣ i) ∪
        i.primeFactors.filter (fun q => T < q) := by
      ext p
      simp only [mem_union, mem_filter, mem_range, Nat.mem_primeFactors]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases hp : p < T + 1
        · exact Or.inl ⟨hp, h1, h2⟩
        · exact Or.inr ⟨⟨h1, h2, h3⟩, by omega⟩
      · rintro (⟨-, h1, h2⟩ | ⟨h, -⟩)
        · exact ⟨h1, h2, by omega⟩
        · exact h
    have hdisj : Disjoint ((range (T + 1)).filter (fun p => p.Prime ∧ p ∣ i))
        (i.primeFactors.filter (fun q => T < q)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [mem_filter, mem_range] at h1 h2
      omega
    rw [hsplit, card_union_of_disjoint hdisj]
    have hB : (i.primeFactors.filter (fun q => T < q)).card = if Rough T i then 1 else 0 := by
      split_ifs with hr
      · obtain ⟨q, hq, hTq, hqi⟩ := hr
        rw [Finset.card_eq_one]
        refine ⟨q, ?_⟩
        ext q'
        simp only [mem_filter, Nat.mem_primeFactors, mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2, -⟩, h3⟩
          exact (two_rough hT hi hin hq hTq hqi h1 h3 h2).symm
        · rintro rfl; exact ⟨⟨hq, hqi, by omega⟩, hTq⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro q hq hTq
        rw [Nat.mem_primeFactors] at hq
        exact hr ⟨q, hq.1, hTq, hq.2.1⟩
    rw [hB]; unfold aT; rw [ite_eq_left hs, wT]
    split_ifs <;> ring
  · have hsf : ¬ Squarefree i := fun h => hs ((sqT_iff hT hi hin).2 h)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; unfold aT; rw [ite_eq_right hs]
    simp

theorem aT_mul {s q : Nat} (hq : q.Prime) (hTq : T < q) : aT T (s * q) = aT T s := by
  classical
  have hcop : ∀ p, p.Prime → p ≤ T → Nat.Coprime p q := fun p hp hpT =>
    (Nat.coprime_primes hp hq).2 (by omega)
  have h1 : SqT T (s * q) ↔ SqT T s := by
    unfold SqT
    refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpT => ?_
    have : Nat.Coprime (p * p) q := Nat.Coprime.mul_left (hcop p hp hpT) (hcop p hp hpT)
    exact not_congr ⟨fun h => this.dvd_of_dvd_mul_right h, fun h => Dvd.dvd.mul_right h q⟩
  have h2 : wT T (s * q) = wT T s := by
    unfold wT
    congr 1
    apply Finset.filter_congr
    intro p hp
    rw [mem_range] at hp
    refine and_congr_right fun hpp => ⟨fun h => (hcop p hpp (by omega)).dvd_of_dvd_mul_right h,
      fun h => Dvd.dvd.mul_right h q⟩
  unfold aT
  rw [h2]
  by_cases h : SqT T s
  · rw [ite_eq_left h, ite_eq_left (h1.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (h1.1 h'))]

theorem rough_sum (hT : n < (T + 1) * (T + 1)) :
    ∑ i ∈ (Icc 1 n).filter (Rough T), aT T i = ∑ s ∈ Icc 1 T, aT T s * (cnt T (n / s) : Int) := by
  classical
  have hR : ∀ s ∈ Icc 1 T, aT T s * (cnt T (n / s) : Int) =
      ∑ q ∈ (range (n / s + 1)).filter (fun p => p.Prime ∧ T < p), aT T s := by
    intro s _
    rw [sum_const, cnt, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl hR, sum_sigma']
  symm
  apply Finset.sum_bij (fun x _ => x.1 * x.2)
  · rintro ⟨s, q⟩ hx
    simp only [mem_sigma, mem_Icc, mem_filter, mem_range] at hx ⊢
    obtain ⟨⟨hs1, hsT⟩, hqn, hq, hTq⟩ := hx
    have hsq : s * q ≤ n := by
      have := (Nat.le_div_iff_mul_le (by omega)).1 (by omega : q ≤ n / s)
      linarith [this]
    refine ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) hq.ne_zero), hsq⟩,
      q, hq, hTq, Dvd.intro_left s rfl⟩
  · rintro ⟨s, q⟩ hx ⟨s', q'⟩ hx' h
    simp only [mem_sigma, mem_Icc, mem_filter, mem_range] at hx hx'
    simp only at h
    obtain ⟨⟨hs1, hsT⟩, hqn, hq, hTq⟩ := hx
    obtain ⟨⟨hs1', hsT'⟩, hqn', hq', hTq'⟩ := hx'
    have hqq : q = q' := by
      have hd : q ∣ s' * q' := ⟨s, by rw [← h]; ring⟩
      rcases (Nat.Prime.dvd_mul hq).1 hd with h1 | h1
      · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
      · exact (Nat.prime_dvd_prime_iff_eq hq hq').1 h1
    subst hqq
    have : s = s' := Nat.eq_of_mul_eq_mul_right hq.pos h
    subst this
    rfl
  · intro i hi
    simp only [mem_filter, mem_Icc] at hi
    obtain ⟨⟨hi1, hin⟩, q, hq, hTq, hqi⟩ := hi
    obtain ⟨s, rfl⟩ := hqi
    have hs1 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h; simp at hi1
      · exact h
    refine ⟨⟨s, q⟩, ?_, Nat.mul_comm s q⟩
    simp only [mem_sigma, mem_Icc, mem_filter, mem_range]
    have hsT : s ≤ T := by
      by_contra h
      have : (T + 1) * (T + 1) ≤ q * s := Nat.mul_le_mul (by omega) (by omega)
      omega
    refine ⟨⟨hs1, hsT⟩, ?_, hq, hTq⟩
    have : q ≤ n / s := (Nat.le_div_iff_mul_le (by omega)).2 hin
    omega
  · rintro ⟨s, q⟩ hx
    simp only [mem_sigma, mem_Icc, mem_filter, mem_range] at hx
    simp only
    rw [aT_mul hx.2.2.1 hx.2.2.2]

theorem mertens_split (hT : n < (T + 1) * (T + 1)) :
    ∑ k ∈ range (n + 1), (ArithmeticFunction.moebius k : Int) =
      ∑ i ∈ Icc 1 n, aT T i - 2 * ∑ s ∈ Icc 1 T, aT T s * (cnt T (n / s) : Int) := by
  classical
  rw [← rough_sum hT]
  have h0 : ∑ k ∈ range (n + 1), (ArithmeticFunction.moebius k : Int) =
      ∑ k ∈ Icc 1 n, (ArithmeticFunction.moebius k : Int) := by
    symm
    apply Finset.sum_subset
    · intro x hx; rw [mem_Icc] at hx; rw [mem_range]; omega
    · intro x hx hx'
      have : x = 0 := by rw [mem_Icc] at hx'; rw [mem_range] at hx; omega
      subst this; simp
  rw [h0]
  have h1 : ∀ i ∈ Icc 1 n, (ArithmeticFunction.moebius i : Int) =
      aT T i - 2 * (if Rough T i then aT T i else 0) := by
    intro i hi
    rw [mem_Icc] at hi
    rw [moebius_eq_aT hT hi.1 hi.2]
    split_ifs <;> ring
  rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, sum_ite, sum_const_zero, add_zero]

end
end PartE

theorem stop_CP {T L : Nat} (hs : ∀ x, L ≤ x → x ≤ T → ¬ IsCand x) (i : Nat) :
    CP T L i ↔ CP T (T + 1) i := by
  constructor
  · rintro ⟨c, h1, -, h3, h4, h5⟩; exact ⟨c, h1, by omega, h3, h4, h5⟩
  · rintro ⟨c, h1, -, h3, h4, h5⟩
    refine ⟨c, h1, ?_, h3, h4, h5⟩
    by_contra h; exact hs c (by omega) h3 h1

theorem stop_ZP {T L : Nat} (hs : ∀ x, L ≤ x → x ≤ T → ¬ IsCand x) (i : Nat) :
    ZP T L i ↔ ZP T (T + 1) i := by
  constructor
  · rintro ⟨hi, c, h1, -, h3, h5⟩; exact ⟨hi, c, h1, by omega, h3, h5⟩
  · rintro ⟨hi, c, h1, -, h3, h5⟩
    refine ⟨hi, c, h1, ?_, h3, h5⟩
    by_contra h; exact hs c (by omega) h3 h1

theorem stop_OP {T L : Nat} (hs : ∀ x, L ≤ x → x ≤ T → ¬ IsCand x) (i : Nat) :
    OP T L i ↔ OP T (T + 1) i := by
  unfold OP
  have : (range L).filter (fun p => p ≤ T ∧ p.Prime ∧ p ∣ i) =
      (range (T + 1)).filter (fun p => p ≤ T ∧ p.Prime ∧ p ∣ i) := by
    ext p
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, h⟩; exact ⟨by omega, h⟩
    · rintro ⟨-, h⟩
      refine ⟨?_, h⟩
      by_contra h'; exact hs p (by omega) h.1 (prime_cand h.2.1)
  rw [this]

theorem cLoop_succ (W n N X T m f b C O Z : Nat) :
    cLoop W n N X T m (f + 1) b C O Z =
      Bool.rec (motive := fun _ => Int) (fin W n N X T m C O Z)
        (cand W n N X T (b + 5) (cand W n N X T (b + 7) (cLoop W n N X T m f (b + 6))) C O Z)
        (Nat.ble (b + 5) T) := rfl

theorem cLoop_spec {W : Nat} (hW : 1 ≤ W) (n T m : Nat) :
    ∀ fuel b L, b % 6 = 0 → L ≤ b + 5 → (∀ x, L ≤ x → x < b + 5 → ¬ IsCand x) →
      T < b + 5 + 6 * fuel →
      cLoop W n (W * n) (2 ^ (W * n) - 1) T m fuel b (renc W n (CP T L)) (renc W n (OP T L))
          (renc W n (ZP T L)) =
        fin W n (W * n) (2 ^ (W * n) - 1) T m (renc W n (CP T (T + 1))) (renc W n (OP T (T + 1)))
          (renc W n (ZP T (T + 1))) := by
  have hstop : ∀ L b, (∀ x, L ≤ x → x < b + 5 → ¬ IsCand x) → T < b + 5 →
      fin W n (W * n) (2 ^ (W * n) - 1) T m (renc W n (CP T L)) (renc W n (OP T L))
          (renc W n (ZP T L)) =
        fin W n (W * n) (2 ^ (W * n) - 1) T m (renc W n (CP T (T + 1))) (renc W n (OP T (T + 1)))
          (renc W n (ZP T (T + 1))) := by
    intro L b hg hT
    have hs : ∀ x, L ≤ x → x ≤ T → ¬ IsCand x := fun x h1 h2 => hg x h1 (by omega)
    rw [renc_congr hW n _ _ (fun i _ => stop_CP hs i), renc_congr hW n _ _ (fun i _ => stop_OP hs i),
      renc_congr hW n _ _ (fun i _ => stop_ZP hs i)]
  intro fuel
  induction fuel with
  | zero =>
    intro b L _ _ hg hT
    exact hstop L b hg (by omega)
  | succ f ih =>
    intro b L hb hL hg hT
    rw [cLoop_succ]
    rcases ble_cases (b + 5) T with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h]
      simp only [brec_true]
      have c5 : IsCand (b + 5) := Or.inr (Or.inr ⟨by omega, by omega⟩)
      have c7 : IsCand (b + 7) := Or.inr (Or.inr ⟨by omega, by omega⟩)
      rw [cand_spec hW n T L (b + 5) c5 hL hg]
      rw [cand_spec hW n T (b + 5 + 1) (b + 7) c7 (by omega) (by
        intro x h1 h2 hx
        have : x = b + 6 := by omega
        subst this
        rcases hx with h | h | ⟨-, h⟩ <;> omega)]
      apply ih (b + 6) (b + 7 + 1) (by omega) (by omega) _ (by omega)
      intro x h1 h2 hx
      rcases hx with h | h | ⟨-, h⟩ <;> omega
    · rw [h]
      simp only [brec_false]
      exact hstop L b hg h'

theorem CP_fin {n T : Nat} (hT : n < (T + 1) * (T + 1)) {i : Nat} (hi : i ≤ n) :
    CP T (T + 1) i ↔ 2 ≤ i ∧ ¬ i.Prime := by
  constructor
  · rintro ⟨c, h1, -, -, h4, h5⟩
    have h2 := cand_two_le h1
    refine ⟨by omega, fun hp => ?_⟩
    rcases hp.eq_one_or_self_of_dvd c h5 with e | e <;> omega
  · rintro ⟨h2, hnp⟩
    have hm := Nat.minFac_prime (show i ≠ 1 by omega)
    have hsq : i.minFac * i.minFac ≤ i := by
      have := Nat.minFac_sq_le_self (by omega) hnp; rwa [pow_two] at this
    have hmT : i.minFac ≤ T := by
      by_contra h
      have : (T + 1) * (T + 1) ≤ i.minFac * i.minFac := Nat.mul_le_mul (by omega) (by omega)
      omega
    have h22 := hm.two_le
    have h4 : 2 * i.minFac ≤ i.minFac * i.minFac := Nat.mul_le_mul_right _ h22
    exact ⟨i.minFac, prime_cand hm, by omega, hmT, by omega, Nat.minFac_dvd i⟩

theorem OP_fin {T : Nat} (i : Nat) : OP T (T + 1) i ↔ 1 ≤ i ∧ Odd (wT T i) := by
  unfold OP wT
  have : (range (T + 1)).filter (fun p => p ≤ T ∧ p.Prime ∧ p ∣ i) =
      (range (T + 1)).filter (fun p => p.Prime ∧ p ∣ i) := by
    apply Finset.filter_congr
    intro p hp
    rw [mem_range] at hp
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [this]

theorem ZP_fin {T : Nat} (i : Nat) : ZP T (T + 1) i ↔ 1 ≤ i ∧ ¬ SqT T i := by
  unfold ZP SqT
  push Not
  constructor
  · rintro ⟨hi, c, h1, -, h3, h5⟩
    have h2 := cand_two_le h1
    have hm := Nat.minFac_prime (show c ≠ 1 by omega)
    refine ⟨hi, c.minFac, hm, le_trans (Nat.minFac_le (by omega)) h3, ?_⟩
    exact Dvd.dvd.trans (Nat.mul_dvd_mul (Nat.minFac_dvd c) (Nat.minFac_dvd c)) h5
  · rintro ⟨hi, p, hp, hpT, hpp⟩
    exact ⟨hi, p, prime_cand hp, by omega, hpT, hpp⟩


/-! ### The final stage -/

/-- `a - b` as an integer, built from its constructors. -/
def resInt (a b : Nat) : Int :=
  Bool.rec (motive := fun _ => Int) (Int.negSucc (b - a - 1)) (Int.ofNat (a - b)) (Nat.ble b a)

theorem resInt_eq (a b : Nat) : resInt a b = (a : Int) - b := by
  unfold resInt
  rcases ble_cases b a with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h]; simp only [brec_true]; show ((a - b : Nat) : Int) = _; omega
  · rw [h]; simp only [brec_false]; rw [Int.negSucc_eq]; omega

/-- One term of `sLoop`. -/
def term (W n Pm m msk s F : Nat) : Nat := (F &&& msk) * ((Pm >>> (W * (n - n / s))) % m)

theorem sLoop_succ (W n Pm m msk f s F acc : Nat) :
    sLoop W n Pm m msk (f + 1) s F acc =
      sLoop W n Pm m msk f (s - 2) (F >>> (W + W))
        (acc + term W n Pm m msk s F + term W n Pm m msk (s - 1) (F >>> W)) := rfl

theorem sLoop_sum (W n Pm m msk : Nat) : ∀ f s F acc,
    sLoop W n Pm m msk f s F acc =
      acc + ∑ k ∈ range (2 * f), term W n Pm m msk (s - k) (F >>> (W * k)) := by
  intro f
  induction f with
  | zero => intro s F acc; rfl
  | succ f ih =>
    intro s F acc
    rw [sLoop_succ, ih, show 2 * (f + 1) = 2 * f + 1 + 1 by ring, sum_range_succ', sum_range_succ']
    have e : ∀ k ∈ range (2 * f), term W n Pm m msk (s - 2 - k) (F >>> (W + W) >>> (W * k)) =
        term W n Pm m msk (s - (k + 1 + 1)) (F >>> (W * (k + 1 + 1))) := by
      intro k _
      rw [← Nat.shiftRight_add, show s - 2 - k = s - (k + 1 + 1) by omega,
        show W + W + W * k = W * (k + 1 + 1) by ring]
    rw [sum_congr rfl e, Nat.mul_one, Nat.mul_zero, Nat.shiftRight_zero, Nat.sub_zero,
      show 0 + 1 = 1 from rfl]
    ring

/-- The final stage, in ordinary notation. -/
def finCore (W n T m Ev Od Pm : Nat) : Int :=
  resInt (Ev % m + 2 * (sLoop W n Pm m (1 + 2 ^ (W * T)) ((T + 1) / 2) T
      ((Ev >>> (W * (n - T))) + (Od >>> (W * (n - T))) * 2 ^ (W * T)) 0 / 2 ^ (W * T)))
    (Od % m + 2 * (sLoop W n Pm m (1 + 2 ^ (W * T)) ((T + 1) / 2) T
      ((Ev >>> (W * (n - T))) + (Od >>> (W * (n - T))) * 2 ^ (W * T)) 0 % 2 ^ (W * T)))

theorem fin_eq (W n N X T m C O Z : Nat) :
    fin W n N X T m C O Z =
      finCore W n T m ((X / m ^^^ Z) ^^^ ((X / m ^^^ Z) &&& O)) ((X / m ^^^ Z) &&& O)
        ((X / m ^^^ (C ||| 2 ^ (N - W))) &&& (2 ^ (W * (n - T)) - 1)) := by
  unfold fin finCore resInt
  dsimp only
  simp only [shl_one]
  rfl

/-- `1` when `P` holds. -/
def bitOf (P : Prop) [Decidable P] : Nat := if P then 1 else 0

theorem testBit_bitOf (P : Prop) [Decidable P] (j : Nat) :
    (bitOf P).testBit j = decide (P ∧ j = 0) := by
  unfold bitOf
  split_ifs with h
  · rw [Bool.eq_iff_iff, Nat.testBit_one_eq_true_iff_self_eq_zero]; simp [h]
  · simp [h]

theorem bitOf_lt (P : Prop) [Decidable P] : bitOf P < 2 := by
  unfold bitOf; split_ifs <;> omega

theorem pow_bound (n : Nat) : ∀ T, 1 ≤ T → T * (n + 1) < (n + 2) ^ T := by
  intro T hT
  induction T with
  | zero => omega
  | succ T ih =>
    rcases Nat.eq_zero_or_pos T with h | h
    · subst h; simp
    · have := ih h
      rw [pow_succ]
      have h2 : (T * (n + 1) + 1) * (n + 2) ≤ (n + 2) ^ T * (n + 2) := Nat.mul_le_mul_right _ this
      have h3 : (T * (n + 1) + 1) * (n + 2) = (T + 1) * (n + 1) + (T * (n + 1) * (n + 1) + 1) := by
        ring
      omega

section
variable {W : Nat} (hW : 1 ≤ W)
include hW

theorem renc_lt_top (T : Nat) (S : Nat → Prop) [DecidablePred S] (h0 : ¬ S 0) :
    renc W T S < 2 ^ (W * T) := by
  unfold renc
  rw [enc_succ, ite_eq_right (by simpa using h0), Nat.add_zero]
  exact enc_lt W hW _ T

/-- Reading the packed pair of fields. -/
theorem field_read (n T k : Nat) (hTn : T ≤ n) (hk : k < T) (EvP OdP : Nat → Prop)
    [DecidablePred EvP] [DecidablePred OdP] (h0 : ¬ EvP 0) :
    (((renc W n EvP >>> (W * (n - T))) + (renc W n OdP >>> (W * (n - T))) * 2 ^ (W * T)) >>> (W * k))
        &&& (1 + 2 ^ (W * T)) = bitOf (EvP (T - k)) + 2 ^ (W * T) * bitOf (OdP (T - k)) := by
  rw [renc_shift hW _ _ hTn, renc_shift hW _ _ hTn]
  have hE := renc_lt_top hW T EvP h0
  have hWT : 1 ≤ W * T := Nat.mul_pos hW (by omega)
  have hWk : W * k < W * T := Nat.mul_lt_mul_of_pos_left hk (by omega)
  have h1 : (1 : Nat) < 2 ^ (W * T) := Nat.one_lt_two_pow (by omega)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_shiftRight,
    show renc W T EvP + renc W T OdP * 2 ^ (W * T) = 2 ^ (W * T) * renc W T OdP + renc W T EvP by ring,
    Nat.testBit_two_pow_mul_add _ hE,
    show 1 + 2 ^ (W * T) = 2 ^ (W * T) * 1 + 1 by ring, Nat.testBit_two_pow_mul_add _ h1,
    show bitOf (EvP (T - k)) + 2 ^ (W * T) * bitOf (OdP (T - k)) =
      2 ^ (W * T) * bitOf (OdP (T - k)) + bitOf (EvP (T - k)) by ring,
    Nat.testBit_two_pow_mul_add _ (lt_of_lt_of_le (bitOf_lt _) (by omega : 2 ≤ 2 ^ (W * T)))]
  have one_bit : ∀ x, x ≠ 0 → (1 : Nat).testBit x = false := by
    intro x hx
    cases h : (1 : Nat).testBit x
    · rfl
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [ite_eq_left (by omega : W * k + 0 < W * T), ite_eq_left (by omega : 0 < W * T),
      ite_eq_left (by omega : 0 < W * T), testBit_bitOf, testBit_renc hW, Nat.add_zero,
      Nat.mul_div_cancel_left _ (by omega), Nat.testBit_one_zero]
    simp [show k < T + 1 by omega]
  by_cases hj' : j = W * T
  · subst hj'
    rw [ite_eq_right (by omega : ¬ W * k + W * T < W * T), ite_eq_right (by omega : ¬ W * T < W * T),
      ite_eq_right (by omega : ¬ W * T < W * T), testBit_bitOf, Nat.sub_self, Nat.testBit_one_zero,
      Bool.and_true, show W * k + W * T - W * T = W * k by omega, testBit_renc hW,
      Nat.mul_div_cancel_left _ (by omega)]
    simp [show k < T + 1 by omega]
  · by_cases hj : j < W * T
    · rw [ite_eq_left hj, ite_eq_left hj, one_bit j (by omega), Bool.and_false, testBit_bitOf]
      simp [show j ≠ 0 by omega]
    · rw [ite_eq_right hj, ite_eq_right hj, one_bit (j - W * T) (by omega), Bool.and_false, testBit_bitOf]
      simp [show j - W * T ≠ 0 by omega]
end


/-! ### Assembly -/

/-- Squarefree (w.r.t. primes `≤ T`) with an even number of prime factors `≤ T`. -/
def EvP (T i : Nat) : Prop := 1 ≤ i ∧ SqT T i ∧ ¬ Odd (wT T i)
/-- Squarefree (w.r.t. primes `≤ T`) with an odd number of prime factors `≤ T`. -/
def OdP (T i : Nat) : Prop := 1 ≤ i ∧ SqT T i ∧ Odd (wT T i)
/-- Squarefree w.r.t. primes `≤ T`. -/
def SFP (T i : Nat) : Prop := 1 ≤ i ∧ SqT T i

open Classical in
noncomputable instance (T : Nat) : DecidablePred (EvP T) := fun _ => Classical.propDecidable _
open Classical in
noncomputable instance (T : Nat) : DecidablePred (OdP T) := fun _ => Classical.propDecidable _
open Classical in
noncomputable instance (T : Nat) : DecidablePred (SFP T) := fun _ => Classical.propDecidable _

section
variable {W : Nat} (hW : 1 ≤ W)
include hW

theorem term_eval (n T k : Nat) (hbig : n + 2 < 2 ^ W) (hk : k < T) :
    term W n (renc W n (fun i => i.Prime ∧ T < i)) (2 ^ W - 1) (1 + 2 ^ (W * T)) (T - k)
        ((((renc W n (EvP T) >>> (W * (n - T))) + (renc W n (OdP T) >>> (W * (n - T))) * 2 ^ (W * T)))
          >>> (W * k)) =
      (bitOf (EvP T (T - k)) + 2 ^ (W * T) * bitOf (OdP T (T - k))) * cnt T (n / (T - k)) := by
  unfold term
  have hd : n / (T - k) ≤ n := Nat.div_le_self _ _
  have hc : (renc W n (fun i => i.Prime ∧ T < i) >>> (W * (n - n / (T - k)))) % (2 ^ W - 1) =
      cnt T (n / (T - k)) := by
    rw [renc_shift hW _ _ hd, renc_mod hW _ _ (by omega)]
    rfl
  rw [hc]
  by_cases hz : cnt T (n / (T - k)) = 0
  · rw [hz, Nat.mul_zero, Nat.mul_zero]
  · have hTn : T ≤ n := by
      obtain ⟨p, hp⟩ := Finset.card_ne_zero.1 hz
      simp only [mem_filter, mem_range] at hp
      omega
    rw [field_read hW n T k hTn hk (EvP T) (OdP T) (fun h => by have := h.1; omega)]

theorem S_eval (n T : Nat) (hbig : n + 2 < 2 ^ W) :
    sLoop W n (renc W n (fun i => i.Prime ∧ T < i)) (2 ^ W - 1) (1 + 2 ^ (W * T)) ((T + 1) / 2) T
        ((renc W n (EvP T) >>> (W * (n - T))) + (renc W n (OdP T) >>> (W * (n - T))) * 2 ^ (W * T)) 0 =
      (∑ k ∈ range T, bitOf (EvP T (T - k)) * cnt T (n / (T - k))) +
        2 ^ (W * T) * ∑ k ∈ range T, bitOf (OdP T (T - k)) * cnt T (n / (T - k)) := by
  rw [sLoop_sum, Nat.zero_add]
  have hsum : ∑ k ∈ range T, term W n (renc W n (fun i => i.Prime ∧ T < i)) (2 ^ W - 1)
      (1 + 2 ^ (W * T)) (T - k)
      ((((renc W n (EvP T) >>> (W * (n - T))) + (renc W n (OdP T) >>> (W * (n - T))) * 2 ^ (W * T)))
        >>> (W * k)) =
      (∑ k ∈ range T, bitOf (EvP T (T - k)) * cnt T (n / (T - k))) +
        2 ^ (W * T) * ∑ k ∈ range T, bitOf (OdP T (T - k)) * cnt T (n / (T - k)) := by
    rw [sum_congr rfl (fun k hk => term_eval hW n T k hbig (mem_range.1 hk)), mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rcases (show 2 * ((T + 1) / 2) = T ∨ 2 * ((T + 1) / 2) = T + 1 by omega) with h | h
  · rw [h, hsum]
  · rw [h, sum_range_succ, hsum]
    have hz : term W n (renc W n (fun i => i.Prime ∧ T < i)) (2 ^ W - 1) (1 + 2 ^ (W * T)) (T - T)
        ((((renc W n (EvP T) >>> (W * (n - T))) + (renc W n (OdP T) >>> (W * (n - T))) * 2 ^ (W * T)))
          >>> (W * T)) = 0 := by
      unfold term
      rw [Nat.sub_self, Nat.div_zero, Nat.sub_zero, show W * n = W * (n - 0) by rw [Nat.sub_zero],
        renc_shift hW _ _ (Nat.zero_le _), renc_mod hW _ _ (by omega)]
      simp [Nat.not_prime_zero]
    rw [hz, Nat.add_zero]

theorem fin_spec (n T : Nat) (hn : 1 ≤ n) (hbig : n + 2 < 2 ^ W) (hT : n < (T + 1) * (T + 1))
    (hT1 : 1 ≤ T) :
    fin W n (W * n) (2 ^ (W * n) - 1) T (2 ^ W - 1) (renc W n (CP T (T + 1))) (renc W n (OP T (T + 1)))
      (renc W n (ZP T (T + 1))) = mertensSpec n := by
  have hG : (2 ^ (W * n) - 1) / (2 ^ W - 1) = renc W n (fun i => 1 ≤ i) := by
    have := multMask hW n 1 le_rfl
    rw [Nat.mul_one] at this
    rw [this]
    apply renc_congr hW
    intro i _
    simp
  have hSF : renc W n (fun i => 1 ≤ i) ^^^ renc W n (ZP T (T + 1)) = renc W n (SFP T) := by
    rw [renc_xor hW]
    apply renc_congr hW
    intro i _
    rw [ZP_fin]
    unfold SFP
    by_cases h : 1 ≤ i <;> by_cases h' : SqT T i <;> simp [h, h']
  have hOd : renc W n (SFP T) &&& renc W n (OP T (T + 1)) = renc W n (OdP T) := by
    rw [renc_and hW]
    apply renc_congr hW
    intro i _
    rw [OP_fin]
    unfold SFP OdP
    tauto
  have hEv : renc W n (SFP T) ^^^ renc W n (OdP T) = renc W n (EvP T) := by
    rw [renc_xor hW]
    apply renc_congr hW
    intro i _
    unfold SFP OdP EvP
    by_cases h : 1 ≤ i <;> by_cases h' : SqT T i <;> by_cases h'' : Odd (wT T i) <;> simp [h, h', h'']
  have hPm : (renc W n (fun i => 1 ≤ i) ^^^ (renc W n (CP T (T + 1)) ||| 2 ^ (W * n - W))) &&&
      (2 ^ (W * (n - T)) - 1) = renc W n (fun i => i.Prime ∧ T < i) := by
    rw [oneMask hW n hn, renc_or hW, renc_xor hW, renc_low hW]
    apply renc_congr hW
    intro i hi
    rw [CP_fin hT hi]
    by_cases hp : i.Prime
    · have := hp.two_le
      simp [hp, show 1 ≤ i by omega, show i ≠ 1 by omega]
    · by_cases h1 : i = 1
      · subst h1; simp [hp]
      · by_cases h2 : 2 ≤ i
        · simp [hp, h2, h1]; omega
        · simp [hp, h2, h1, show ¬ 1 ≤ i by omega]
  rw [fin_eq, hG, hSF, hOd, hEv, hPm]
  unfold finCore
  rw [S_eval hW n T hbig]
  set SE := ∑ k ∈ range T, bitOf (EvP T (T - k)) * cnt T (n / (T - k))
  set SO := ∑ k ∈ range T, bitOf (OdP T (T - k)) * cnt T (n / (T - k))
  have hSE : SE < 2 ^ (W * T) := by
    have h1 : SE ≤ ∑ k ∈ range T, (n + 1) := by
      apply sum_le_sum
      intro k _
      have hb : bitOf (EvP T (T - k)) ≤ 1 := by have := bitOf_lt (EvP T (T - k)); omega
      have hc : cnt T (n / (T - k)) ≤ n + 1 := by
        unfold cnt
        have := card_filter_le (range (n / (T - k) + 1)) (fun p => p.Prime ∧ T < p)
        rw [card_range] at this
        have := Nat.div_le_self n (T - k)
        omega
      calc bitOf (EvP T (T - k)) * cnt T (n / (T - k)) ≤ 1 * (n + 1) := Nat.mul_le_mul hb hc
        _ = n + 1 := Nat.one_mul _
    rw [sum_const, card_range, smul_eq_mul] at h1
    have h2 := pow_bound n T hT1
    have h3 : (n + 2) ^ T ≤ 2 ^ (W * T) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) T
    omega
  have hK : 0 < 2 ^ (W * T) := Nat.two_pow_pos _
  rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hSE, Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hSE, renc_mod hW _ _ hbig, renc_mod hW _ _ hbig, resInt_eq, mertensSpec,
    mertens_split hT]
  -- the two sums of Part E
  have hA : ∑ i ∈ Icc 1 n, aT T i =
      (((range (n + 1)).filter (EvP T)).card : Int) - ((range (n + 1)).filter (OdP T)).card := by
    rw [card_filter, card_filter]
    push_cast
    rw [← sum_sub_distrib]
    symm
    rw [← sum_subset (show Icc 1 n ⊆ range (n + 1) by intro x hx; rw [mem_Icc] at hx; rw [mem_range]; omega)]
    · apply sum_congr rfl
      intro i hi
      rw [mem_Icc] at hi
      unfold aT EvP OdP
      by_cases h : SqT T i
      · rw [ite_eq_left h]
        rcases Nat.even_or_odd (wT T i) with he | ho
        · rw [he.neg_one_pow]
          simp [h, Nat.not_odd_iff_even.2 he, show 1 ≤ i by omega]
        · rw [ho.neg_one_pow]
          simp [h, ho, show 1 ≤ i by omega]
      · rw [ite_eq_right h]; simp [h]
    · intro x hx hx'
      have : x = 0 := by rw [mem_Icc] at hx'; rw [mem_range] at hx; omega
      subst this
      unfold EvP OdP
      simp
  have hB : ∑ s ∈ Icc 1 T, aT T s * (cnt T (n / s) : Int) = (SE : Int) - SO := by
    have hre : ∑ s ∈ Icc 1 T, aT T s * (cnt T (n / s) : Int) =
        ∑ k ∈ range T, aT T (T - k) * (cnt T (n / (T - k)) : Int) := by
      apply Finset.sum_nbij' (fun s => T - s) (fun k => T - k)
      · intro a ha; simp only [mem_Icc, mem_range] at ha ⊢; omega
      · intro a ha; simp only [mem_Icc, mem_range] at ha ⊢; omega
      · intro a ha; simp only [mem_Icc] at ha; show T - (T - a) = a; omega
      · intro a ha; simp only [mem_range] at ha; show T - (T - a) = a; omega
      · intro a ha
        simp only [mem_Icc] at ha
        rw [show T - (T - a) = a by omega]
    rw [hre]
    simp only [SE, SO]
    push_cast
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    unfold aT bitOf EvP OdP
    by_cases h : SqT T (T - k)
    · rw [ite_eq_left h]
      rcases Nat.even_or_odd (wT T (T - k)) with he | ho
      · rw [he.neg_one_pow]
        simp [h, Nat.not_odd_iff_even.2 he, show 1 ≤ T - k by omega]
      · rw [ho.neg_one_pow]
        simp [h, ho, show 1 ≤ T - k by omega]
    · rw [ite_eq_right h]; simp [h]
  rw [hA, hB]
  push_cast
  ring

end

theorem nstep_spec (n x : Nat) (hx : 1 ≤ x) : n < (nstep n x + 1) * (nstep n x + 1) := by
  show n < ((x + n / x) / 2 + 1) * ((x + n / x) / 2 + 1)
  have h1 : n < x * (n / x + 1) := Nat.lt_mul_div_succ n (by omega)
  set q := n / x
  set y := (x + q) / 2
  have h2 : x + q ≤ 2 * y + 1 := by omega
  have h3 : 4 * (x * (q + 1)) ≤ (x + q + 1) * (x + q + 1) := by
    zify; nlinarith [sq_nonneg ((x : Int) - q - 1)]
  have h4 : (x + q + 1) * (x + q + 1) ≤ (2 * y + 2) * (2 * y + 2) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem selW_spec (n : Nat) : 1 ≤ selW n ∧ n + 2 < 2 ^ selW n := by
  unfold selW
  rcases ble_cases n 62 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
  · rw [h1]; simp only [brec_true]; constructor <;> norm_num; omega
  rw [h1]; simp only [brec_false]
  rcases ble_cases n 254 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
  · rw [h2]; simp only [brec_true]; constructor <;> norm_num; omega
  rw [h2]; simp only [brec_false]
  rcases ble_cases n 1022 with ⟨h3, h3'⟩ | ⟨h3, h3'⟩
  · rw [h3]; simp only [brec_true]; constructor <;> norm_num; omega
  rw [h3]; simp only [brec_false]
  rcases ble_cases n 16382 with ⟨h4, h4'⟩ | ⟨h4, h4'⟩
  · rw [h4]; simp only [brec_true]; constructor <;> norm_num; omega
  rw [h4]; simp only [brec_false]
  refine ⟨by simp, ?_⟩
  have := Nat.lt_log2_self (n := n)
  show n + 2 < 2 ^ (n.log2 + 2)
  rw [pow_succ]
  omega

theorem selG_pos (n : Nat) : 1 ≤ selG n := by
  unfold selG
  rcases ble_cases n 63 with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1]; simp only [brec_true]; norm_num
  rw [h1]; simp only [brec_false]
  rcases ble_cases n 255 with ⟨h2, -⟩ | ⟨h2, -⟩
  · rw [h2]; simp only [brec_true]; norm_num
  rw [h2]; simp only [brec_false]
  rcases ble_cases n 1023 with ⟨h3, -⟩ | ⟨h3, -⟩
  · rw [h3]; simp only [brec_true]; norm_num
  rw [h3]; simp only [brec_false]
  rw [shl_one]
  exact Nat.one_le_two_pow

theorem impl_eq (n : Nat) :
    implRef n = cand (selW n) n (selW n * n) (2 ^ (selW n * n) - 1) (nstep n (nstep n (selG n))) 2
      (cand (selW n) n (selW n * n) (2 ^ (selW n * n) - 1) (nstep n (nstep n (selG n))) 3
        (cLoop (selW n) n (selW n * n) (2 ^ (selW n * n) - 1) (nstep n (nstep n (selG n)))
          (2 ^ selW n - 1) (nstep n (nstep n (selG n)) + 1) 0)) 0 0 0 := by
  unfold implRef
  dsimp only
  simp only [shl_one]
  rfl

theorem implRef_correct : ∀ n, implRef n = mertensSpec n := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show implRef 0 = 0 by decide]
    simp [mertensSpec]
  obtain ⟨hW, hbig⟩ := selW_spec n
  have hy1 := nstep_spec n (selG n) (selG_pos n)
  have hy1' : 1 ≤ nstep n (selG n) := by
    by_contra h
    have : nstep n (selG n) = 0 := by omega
    rw [this] at hy1
    omega
  have hT := nstep_spec n _ hy1'
  have hT1 : 1 ≤ nstep n (nstep n (selG n)) := by
    by_contra h
    have : nstep n (nstep n (selG n)) = 0 := by omega
    rw [this] at hT
    omega
  rw [impl_eq]
  set W := selW n
  set T := nstep n (nstep n (selG n))
  have e0 : ∀ L, L ≤ 2 → renc W n (CP T L) = 0 ∧ renc W n (OP T L) = 0 ∧ renc W n (ZP T L) = 0 := by
    intro L hL
    refine ⟨renc_zero hW n _ ?_, renc_zero hW n _ ?_, renc_zero hW n _ ?_⟩
    · rintro i - ⟨c, h1, h2, -⟩; have := cand_two_le h1; omega
    · rintro i - ⟨-, h⟩
      have : (range L).filter (fun p => p ≤ T ∧ p.Prime ∧ p ∣ i) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro p hp h'
        rw [mem_range] at hp
        have := h'.2.1.two_le
        omega
      rw [this, card_empty] at h
      exact absurd h (by decide)
    · rintro i - ⟨-, c, h1, h2, -⟩; have := cand_two_le h1; omega
  obtain ⟨h0C, h0O, h0Z⟩ := e0 0 (by omega)
  have c2 : IsCand 2 := Or.inl rfl
  have c3 : IsCand 3 := Or.inr (Or.inl rfl)
  have key : cand W n (W * n) (2 ^ (W * n) - 1) T 2
      (cand W n (W * n) (2 ^ (W * n) - 1) T 3
        (cLoop W n (W * n) (2 ^ (W * n) - 1) T (2 ^ W - 1) (T + 1) 0))
      (renc W n (CP T 0)) (renc W n (OP T 0)) (renc W n (ZP T 0)) = mertensSpec n := by
    rw [cand_spec hW n T 0 2 c2 (by omega) (fun x _ h2 hx => by have := cand_two_le hx; omega),
      cand_spec hW n T (2 + 1) 3 c3 le_rfl (fun x h1 h2 _ => by omega),
      cLoop_spec hW n T (2 ^ W - 1) (T + 1) 0 (3 + 1) (by norm_num) (by norm_num)
        (fun x h1 h2 hx => by rcases hx with h | h | ⟨h, -⟩ <;> omega) (by omega)]
    exact fin_spec hW n T hn hbig hT hT1
  rw [h0C, h0O, h0Z] at key
  exact key


/-! ## Unrolled ranges

For `n` in a fixed range the width `W` and the bound `T` (with `n < (T + 1)²`) are
constants, and the candidates up to `T` are the primes `2, 3, 5, …`. The candidate updates
and the loop over `s` are unrolled at elaboration time; a prime candidate needs no
compositeness test. -/

/-- A prime candidate `c ≤ T`: mark its multiples, flip the parity of its multiples, and mark
the multiples of `c²`. -/
def candP (W n N X T c : Nat) (k : Nat → Nat → Nat → Int) (C O Z : Nat) : Int :=
  let a := Nat.mul W c
  let Mc := Nat.div X (Nat.sub (Nat.shiftLeft 1 a) 1)
  k (Nat.lor C (Nat.shiftRight Mc a)) (Nat.xor O Mc)
    (Nat.lor Z (Nat.div X (Nat.sub (Nat.shiftLeft 1 (Nat.mul a c)) 1)))

/-- The prime candidates of the list, in order, then `k`. -/
def candsL (W n N X T : Nat) : List Nat → (Nat → Nat → Nat → Int) → Nat → Nat → Nat → Int :=
  List.rec (motive := fun _ => (Nat → Nat → Nat → Int) → Nat → Nat → Nat → Int) (fun k => k)
    (fun c _ ih k => candP W n N X T c (ih k))

/-- `pos - neg` as an integer.  (Kept as a separate constant by the inliner, so that the
kernel compares the unrolled term with its source argument by argument.) -/
def sel (pos neg : Nat) : Int :=
  Nat.rec (motive := fun _ => Int)
    (Nat.rec (motive := fun _ => Int) (Int.ofNat 0)
      (fun p _ => Int.ofNat (@OfNat.ofNat Nat p (instOfNatNat p))) (Nat.succ (Nat.sub pos neg)))
    (fun p _ => Int.negSucc (@OfNat.ofNat Nat p (instOfNatNat p))) (Nat.sub neg pos)

/-- `fin` with its last step through `sel`. -/
def fin2 (W n N X T m C O Z : Nat) : Int :=
  let G := Nat.div X m
  let sh := Nat.mul W (Nat.sub n T)
  let Pm := Nat.land (Nat.xor G (Nat.lor C (Nat.shiftLeft 1 (Nat.sub N W))))
    (Nat.sub (Nat.shiftLeft 1 sh) 1)
  let SF := Nat.xor G Z
  let Od := Nat.land SF O
  let Ev := Nat.xor SF Od
  let K := Nat.shiftLeft 1 (Nat.mul W T)
  let S := sLoop W n Pm m (Nat.add 1 K) (Nat.div (Nat.add T 1) 2) T
    (Nat.add (Nat.shiftRight Ev sh) (Nat.mul (Nat.shiftRight Od sh) K)) 0
  sel (Nat.add (Nat.mod Ev m) (Nat.mul 2 (Nat.div S K))) (Nat.add (Nat.mod Od m) (Nat.mul 2 (Nat.mod S K)))

theorem sel_resInt : sel = resInt := by
  funext a b
  rw [resInt_eq]
  unfold sel
  rcases h : Nat.sub b a with _ | p
  · show ((a - b : Nat) : Int) = _
    have : b - a = 0 := h
    omega
  · show Int.negSucc p = _
    have : b - a = p + 1 := h
    rw [Int.negSucc_eq]; omega

theorem fin2_eq (W n N X T m C O Z : Nat) : fin2 W n N X T m C O Z = fin W n N X T m C O Z := by
  unfold fin2; rw [sel_resInt]; rfl

/-- The Mertens function with width `W`, bound `T` and the candidate list `ps`. -/
def mSrc (W T : Nat) (ps : List Nat) (n : Nat) : Int :=
  let N := Nat.mul W n
  let X := Nat.sub (Nat.shiftLeft 1 N) 1
  candsL W n N X T ps (fun C O Z => fin2 W n N X T (Nat.sub (Nat.shiftLeft 1 W) 1) C O Z) 0 0 0

instance : DecidablePred IsCand := fun c => by unfold IsCand; infer_instance

/-- `ps` lists, in increasing order, the candidates from `L` to `T`, and they are prime. -/
def Good (T : Nat) : Nat → List Nat → Prop
  | L, [] => ∀ x < T + 1, L ≤ x → ¬ IsCand x
  | L, c :: cs => IsCand c ∧ c.Prime ∧ c ≤ T ∧ L ≤ c ∧ (∀ x < c, L ≤ x → ¬ IsCand x) ∧ Good T (c + 1) cs

instance decGood (T : Nat) : ∀ L ps, Decidable (Good T L ps)
  | L, [] => by unfold Good; infer_instance
  | L, c :: cs => by unfold Good; have := decGood T (c + 1) cs; infer_instance

section
variable {W : Nat} (hW : 1 ≤ W)
include hW

theorem candP_spec (n T L c : Nat) (hc : IsCand c) (hp : c.Prime) (hcT : c ≤ T) (hLc : L ≤ c)
    (hgap : ∀ x, L ≤ x → x < c → ¬ IsCand x) (k : Nat → Nat → Nat → Int) :
    candP W n (W * n) (2 ^ (W * n) - 1) T c k (renc W n (CP T L)) (renc W n (OP T L))
        (renc W n (ZP T L)) =
      k (renc W n (CP T (c + 1))) (renc W n (OP T (c + 1))) (renc W n (ZP T (c + 1))) := by
  rw [← cand_spec hW n T L c hc hLc hgap k, cand_eq hW, Nat.ble_eq_true_of_le hcT]
  simp only [brec_true]
  unfold candP
  dsimp only
  rw [shl_one, shl_one]
  show k (renc W n (CP T L) ||| ((2 ^ (W * n) - 1) / (2 ^ (W * c) - 1)) >>> (W * c))
      (renc W n (OP T L) ^^^ (2 ^ (W * n) - 1) / (2 ^ (W * c) - 1))
      (renc W n (ZP T L) ||| (2 ^ (W * n) - 1) / (2 ^ (W * c * c) - 1)) = _
  have hc1 : 1 ≤ c := by have := cand_two_le hc; omega
  by_cases hcn : c ≤ n
  · rw [renc_bit hW _ _ hcn]
    have hnot : ¬ CP T L c := by
      rintro ⟨c', h1, -, -, h4, h5⟩
      rcases hp.eq_one_or_self_of_dvd c' h5 with e | e
      · have := cand_two_le h1; omega
      · omega
    rw [decide_eq_false hnot]
  · have hM : (2 ^ (W * n) - 1) / (2 ^ (W * c) - 1) = 0 := by
      rw [multMask hW _ _ hc1]
      apply renc_zero hW
      rintro i hi ⟨h1, h2⟩
      have := Nat.le_of_dvd (by omega) h2
      omega
    rw [hM, Nat.xor_zero]
    cases (renc W n (CP T L)).testBit (W * n - W * c) <;> rfl

theorem candsL_spec (n T : Nat) (k : Nat → Nat → Nat → Int) : ∀ (ps : List Nat) (L : Nat), Good T L ps →
    candsL W n (W * n) (2 ^ (W * n) - 1) T ps k (renc W n (CP T L)) (renc W n (OP T L))
        (renc W n (ZP T L)) =
      k (renc W n (CP T (T + 1))) (renc W n (OP T (T + 1))) (renc W n (ZP T (T + 1)))
  | [], L, h => by
    have hs : ∀ x, L ≤ x → x ≤ T → ¬ IsCand x := fun x h1 h2 => h x (by omega) h1
    show k _ _ _ = _
    rw [renc_congr hW n _ _ (fun i _ => stop_CP hs i), renc_congr hW n _ _ (fun i _ => stop_OP hs i),
      renc_congr hW n _ _ (fun i _ => stop_ZP hs i)]
  | c :: cs, L, h => by
    obtain ⟨hc, hp, hcT, hLc, hgap, hrest⟩ := h
    show candP W n (W * n) (2 ^ (W * n) - 1) T c (candsL W n (W * n) (2 ^ (W * n) - 1) T cs k) _ _ _ = _
    rw [candP_spec hW n T L c hc hp hcT hLc (fun x h1 h2 => hgap x h2 h1)]
    exact candsL_spec n T k cs (c + 1) hrest

end

theorem mSrc_correct (W T : Nat) (ps : List Nat) (n : Nat) (hW : 1 ≤ W) (hn : 1 ≤ n)
    (hbig : n + 2 < 2 ^ W) (hT : n < (T + 1) * (T + 1)) (hT1 : 1 ≤ T) (hg : Good T 0 ps) :
    mSrc W T ps n = mertensSpec n := by
  have e : mSrc W T ps n = candsL W n (W * n) (2 ^ (W * n) - 1) T ps
      (fun C O Z => fin2 W n (W * n) (2 ^ (W * n) - 1) T (2 ^ W - 1) C O Z) 0 0 0 := by
    unfold mSrc
    dsimp only
    simp only [shl_one]
    rfl
  rw [e]
  have h0C : renc W n (CP T 0) = 0 := renc_zero hW n _ (by rintro i - ⟨c, h1, h2, -⟩; omega)
  have h0O : renc W n (OP T 0) = 0 := renc_zero hW n _ (by rintro i - ⟨-, h⟩; simp at h)
  have h0Z : renc W n (ZP T 0) = 0 := renc_zero hW n _ (by rintro i - ⟨-, c, h1, h2, -⟩; omega)
  have := candsL_spec hW n T (fun C O Z => fin2 W n (W * n) (2 ^ (W * n) - 1) T (2 ^ W - 1) C O Z) ps 0 hg
  rw [h0C, h0O, h0Z] at this
  rw [this, fin2_eq]
  exact fin_spec hW n T hn hbig hT hT1


/-! ## Squarefree-only rough part with prefix counts -/

/-- `a + ∑_{p ∈ ps} X / (2^(W p) - 1)`: each lane counts the primes of the list dividing its entry. -/
def sumMarksI (W X a : Nat) : List Nat → Nat :=
  List.rec a (fun p _ ih => Nat.add ih (Nat.div X (Nat.sub (Nat.shiftLeft 1 (Nat.mul W p)) 1)))

/-- `a ⋁ ⋁_{p ∈ ps} X / (2^(W p²) - 1)`: the entries divisible by the square of a listed prime. -/
def orSqI (W X a : Nat) : List Nat → Nat :=
  List.rec a (fun p _ ih => Nat.lor ih (Nat.div X (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul W p) p)) 1)))

/-- `a + ∑_{s ∈ ss} (PC >>> (Wt - W * (n / s)))`: the low lane is `a + ∑ cnt(T, n / s)`. -/
def sumSh (W Wt n PC a : Nat) : List Nat → Nat :=
  List.rec a (fun s _ ih => Nat.add ih (Nat.shiftRight PC (Nat.sub Wt (Nat.mul W (Nat.div n s)))))

/-- The Mertens function on a band: `p0 :: ps` are the primes up to `T`; `sp`, `s0 :: sn` the
squarefree `s ≤ T` that matter, with `μ(s) = 1` and `μ(s) = -1`. -/
def mS4 (W T p0 : Nat) (ps qs sp : List Nat) (s0 : Nat) (sn : List Nat) (n : Nat) : Int :=
  let N := Nat.mul W n
  let X := Nat.sub (Nat.shiftLeft 1 N) 1
  let m := Nat.sub (Nat.shiftLeft 1 W) 1
  let A := sumMarksI W X (Nat.div X (Nat.sub (Nat.shiftLeft 1 (Nat.mul W p0)) 1)) ps
  let Z := orSqI W X (Nat.div X (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul W p0) p0)) 1)) qs
  let ones := Nat.div X m
  let par := Nat.land A ones
  let nz := Nat.land (Nat.shiftRight (Nat.add A (Nat.mul ones (Nat.sub (Nat.shiftLeft 1 (Nat.sub W 1)) 1)))
    (Nat.sub W 1)) ones
  let sf := Nat.xor ones Z
  let od := Nat.land sf par
  let ev := Nat.xor sf od
  let P := Nat.xor (Nat.xor ones nz) (Nat.shiftRight (Nat.shiftLeft 1 N) W)
  let PC := Nat.mul P ones
  let Wt := Nat.sub (Nat.add N N) W
  let tot := Nat.mod P m
  let SP := Nat.land (sumSh W Wt n PC tot sp) m
  let SN := Nat.land (sumSh W Wt n PC (Nat.shiftRight PC (Nat.sub Wt (Nat.mul W (Nat.div n s0)))) sn) m
  sel (Nat.add (Nat.mod ev m) (Nat.mul 2 SN)) (Nat.add (Nat.mod od m) (Nat.mul 2 SP))

def q1Src (n : Nat) : Int := mS4 6 5 2 [3, 5] [3, 5] [] 2 [3, 5] n
def q2Src (n : Nat) : Int := mS4 7 7 2 [3, 5, 7] [3, 5, 7] [] 2 [3, 5] n
def q3Src (n : Nat) : Int := mS4 7 9 2 [3, 5, 7] [3, 5, 7] [6] 2 [3, 5, 7] n
def q4Src (n : Nat) : Int := mS4 8 12 2 [3, 5, 7, 11] [3, 5, 7, 11] [6, 10] 2 [3, 5, 7, 11] n
def q6Src (n : Nat) : Int := mS4 9 18 2 [3, 5, 7, 11, 13, 17] [3, 5, 7, 11, 13, 17] [6, 10, 14, 15] 2 [3, 5, 7, 11, 13, 17] n
def q7Src (n : Nat) : Int := mS4 10 23 2 [3, 5, 7, 11, 13, 17, 19, 23] [3, 5, 7, 11, 13, 17, 19] [6, 10, 14, 15] 2 [3, 5, 7, 11, 13, 17, 19] n

def m1Src (n : Nat) : Int := mSrc 6 5 [2, 3, 5] n
def m2Src (n : Nat) : Int := mSrc 7 7 [2, 3, 5, 7] n
def m3Src (n : Nat) : Int := mSrc 7 9 [2, 3, 5, 7] n
def m4Src (n : Nat) : Int := mSrc 8 12 [2, 3, 5, 7, 11] n
def m5Src (n : Nat) : Int := mSrc 9 15 [2, 3, 5, 7, 11, 13] n
def m6Src (n : Nat) : Int := mSrc 9 18 [2, 3, 5, 7, 11, 13, 17] n
def m7Src (n : Nat) : Int := mSrc 10 23 [2, 3, 5, 7, 11, 13, 17, 19, 23] n

open Lean in
/-- Evaluate a primitive `Nat` operation on two literals. -/
meta def foldNat (n : Name) (args : Array Expr) : Option Expr :=
  if args.size != 2 then none else
  match args[0]!, args[1]! with
  | .lit (.natVal a), .lit (.natVal b) =>
    if n == ``Nat.ble then some (toExpr (Nat.ble a b)) else
    let r? : Option Nat :=
      if n == ``Nat.add then some (a + b) else if n == ``Nat.sub then some (a - b)
      else if n == ``Nat.mul then some (a * b) else if n == ``Nat.div then some (a / b)
      else if n == ``Nat.shiftLeft then some (a <<< b)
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
  let unfold (m : Name) : Bool := m.getPrefix == `Submission && m != n && m != ``sel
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


set_option maxRecDepth 100000

def m1 : Nat → Int := inline% q1Src
def m2 : Nat → Int := inline% q2Src
def m3 : Nat → Int := inline% q3Src
def m4 : Nat → Int := inline% q4Src
def m6 : Nat → Int := inline% q6Src
def m7 : Nat → Int := inline% q7Src
def loopI : Nat → Int := inline% implRef

kernel_rfl m1_eq : m1 = q1Src
kernel_rfl m2_eq : m2 = q2Src
kernel_rfl m3_eq : m3 = q3Src
kernel_rfl m4_eq : m4 = q4Src
kernel_rfl m6_eq : m6 = q6Src
kernel_rfl m7_eq : m7 = q7Src
kernel_rfl loopI_eq : loopI = implRef

/-- Dispatch on the range of `n` (the judged windows; `169 ≤ n < 361` share one band); from `529` on use the general loop. -/
def implOld (n : Nat) : Int :=
  Bool.rec (motive := fun _ => Int)
    (Bool.rec (motive := fun _ => Int) (m1 n) (Bool.rec (motive := fun _ => Int) (m2 n) (m3 n) (Nat.ble 64 n)) (Nat.ble 36 n))
    (Bool.rec (motive := fun _ => Int)
      (Bool.rec (motive := fun _ => Int) (m4 n) (m6 n) (Nat.ble 169 n))
      (Bool.rec (motive := fun _ => Int) (m7 n) (loopI n) (Nat.ble 529 n))
      (Nat.ble 361 n))
    (Nat.ble 100 n)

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

/-! ### Lanes with values -/

def encV (W : Nat) (f : Nat → Nat) (N : Nat) : Nat := ∑ i ∈ range N, f i * 2 ^ (W * i)

theorem encV_succ (W : Nat) (f : Nat → Nat) (N : Nat) :
    encV W f (N + 1) = encV W f N + f N * 2 ^ (W * N) := by
  simp only [encV, sum_range_succ]

theorem encV_lt (W : Nat) (f : Nat → Nat) (N : Nat) (hf : ∀ i < N, f i < 2 ^ W) :
    encV W f N < 2 ^ (W * N) := by
  induction N with
  | zero => simp [encV]
  | succ N ih =>
    rw [encV_succ]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f N + 1 ≤ 2 ^ W := hf N (by omega)
    have h3 : 2 ^ (W * (N + 1)) = 2 ^ (W * N) * 2 ^ W := by rw [Nat.mul_succ, Nat.pow_add]
    rw [h3]
    calc encV W f N + f N * 2 ^ (W * N) < 2 ^ (W * N) + f N * 2 ^ (W * N) := by omega
      _ = (f N + 1) * 2 ^ (W * N) := by ring
      _ ≤ 2 ^ W * 2 ^ (W * N) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (W * N) * 2 ^ W := Nat.mul_comm _ _

/-- Reading lane `u`. -/
theorem encV_read (W : Nat) (f : Nat → Nat) : ∀ (N : Nat), (∀ i < N, f i < 2 ^ W) → ∀ u < N,
    (encV W f N >>> (W * u)) % 2 ^ W = f u
  | 0, _, u, hu => by omega
  | N + 1, hf, u, hu => by
    rw [encV_succ, Nat.shiftRight_eq_div_pow]
    rcases Nat.lt_or_ge u N with h | h
    · have ih := encV_read W f N (fun i hi => hf i (by omega)) u h
      rw [Nat.shiftRight_eq_div_pow] at ih
      have e2 : 2 ^ (W * N) = 2 ^ (W * u) * (2 ^ W * 2 ^ (W * (N - u - 1))) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1
        have hN : N = u + 1 + (N - u - 1) := by omega
        conv_lhs => rw [hN]
        ring
      have e : f N * 2 ^ (W * N) = 2 ^ (W * u) * (2 ^ W * (f N * 2 ^ (W * (N - u - 1)))) := by
        rw [e2]; ring
      rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left, ih]
    · have hu' : u = N := by omega
      subst hu'
      have hlt := encV_lt W f u (fun i hi => hf i (by omega))
      rw [Nat.add_comm, Nat.mul_comm (f u), Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt,
        Nat.add_zero, Nat.mod_eq_of_lt (hf u (by omega))]

theorem testBit_encV (W : Nat) (f : Nat → Nat) (N : Nat) (hf : ∀ i < N, f i < 2 ^ W) (u j : Nat)
    (hu : u < N) (hj : j < W) : (encV W f N).testBit (W * u + j) = (f u).testBit j := by
  have h := encV_read W f N hf u hu
  rw [← h, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight]

theorem testBit_encV_high (W : Nat) (f : Nat → Nat) (N : Nat) (hf : ∀ i < N, f i < 2 ^ W) (k : Nat)
    (hk : W * N ≤ k) : (encV W f N).testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (encV_lt W f N hf) (Nat.pow_le_pow_right (by decide) hk))

theorem enc_eq_encV (W : Nat) (S : Nat → Prop) [DecidablePred S] (N : Nat) :
    enc W S N = encV W (fun i => if S i then 1 else 0) N := by
  unfold enc encV
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp_all

theorem encV_add (W : Nat) (f g : Nat → Nat) (N : Nat) :
    encV W f N + encV W g N = encV W (fun i => f i + g i) N := by
  unfold encV; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; ring

theorem encV_smul (W : Nat) (c : Nat) (f : Nat → Nat) (N : Nat) :
    encV W f N * c = encV W (fun i => f i * c) N := by
  unfold encV; rw [sum_mul]; apply sum_congr rfl; intro i _; ring

theorem encV_congr (W : Nat) (f g : Nat → Nat) (N : Nat) (h : ∀ i < N, f i = g i) :
    encV W f N = encV W g N := by
  unfold encV; apply sum_congr rfl; intro i hi; rw [h i (mem_range.1 hi)]

theorem encV_zero (W N : Nat) : encV W (fun _ => 0) N = 0 := by simp [encV]

theorem renc_eq_encV (W n : Nat) (S : Nat → Prop) [DecidablePred S] :
    renc W n S = encV W (fun u => if S (n - u) then 1 else 0) (n + 1) := enc_eq_encV _ _ _

/-- `x < 2^(k+1)`: bit `k` says `2^k ≤ x`. -/
theorem testBit_top (x k : Nat) (hx : x < 2 ^ (k + 1)) : x.testBit k = decide (2 ^ k ≤ x) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h2 : x / 2 ^ k < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; rw [Nat.pow_succ] at hx; omega
  have h3 : 2 ^ k ≤ x ↔ 1 ≤ x / 2 ^ k := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), Nat.one_mul]
  by_cases h : 2 ^ k ≤ x
  · have h4 : x / 2 ^ k = 1 := by have := h3.1 h; omega
    simp [h, h4]
  · have : x / 2 ^ k = 0 := by
      by_contra h'; exact h (h3.2 (Nat.pos_of_ne_zero h'))
    simp [h, this]

section
variable {W : Nat} (hW : 1 ≤ W)
include hW

/-- Parity bits of the lanes. -/
theorem encV_and_enc (f : Nat → Nat) (N : Nat) (hf : ∀ i < N, f i < 2 ^ W) (Q : Nat → Prop)
    [DecidablePred Q] : encV W f N &&& enc W Q N = enc W (fun u => Q u ∧ f u % 2 = 1) N := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, testBit_enc W hW, testBit_enc W hW]
  by_cases h : W ∣ j ∧ j / W < N
  · obtain ⟨⟨u, rfl⟩, hu⟩ := h
    rw [Nat.mul_div_cancel_left _ (by omega)] at hu ⊢
    have := testBit_encV W f N hf u 0 hu (by omega)
    rw [Nat.add_zero] at this
    rw [this, Nat.testBit_zero]
    by_cases hq : Q u <;> simp [hq, hu, Dvd.intro u rfl]
  · have e1 : ∀ P : Prop, ¬ (W ∣ j ∧ j / W < N ∧ P) := fun P h' => h ⟨h'.1, h'.2.1⟩
    simp only [decide_eq_false (e1 _), Bool.and_false]

/-- Nonzero lanes. -/
theorem nz_lanes (f : Nat → Nat) (N : Nat) (hf : ∀ i < N, f i ≤ 2 ^ (W - 1)) (Q : Nat → Prop)
    [DecidablePred Q] :
    ((encV W f N + encV W (fun u => (if Q u then 1 else 0) * (2 ^ (W - 1) - 1)) N) >>> (W - 1)) &&&
      enc W Q N = enc W (fun u => Q u ∧ 1 ≤ f u) N := by
  rw [encV_add]
  have hWW : 2 ^ W = 2 ^ (W - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  have hb : ∀ i < N, f i + (if Q i then 1 else 0) * (2 ^ (W - 1) - 1) < 2 ^ W := by
    intro i hi
    have := hf i hi
    have := Nat.one_le_two_pow (n := W - 1)
    split_ifs <;> omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_enc W hW, testBit_enc W hW]
  by_cases h : W ∣ j ∧ j / W < N
  · obtain ⟨⟨u, rfl⟩, hu⟩ := h
    rw [Nat.mul_div_cancel_left _ (by omega)] at hu ⊢
    rw [show W - 1 + W * u = W * u + (W - 1) by omega, testBit_encV W _ N hb u _ hu (by omega)]
    have hfu := hf u hu
    by_cases hq : Q u
    · simp only [hq, ite_true, Nat.one_mul]
      rw [testBit_top _ _ (by rw [Nat.sub_add_cancel hW]; have := hb u hu; simpa [hq] using this)]
      have := Nat.one_le_two_pow (n := W - 1)
      by_cases h1 : 1 ≤ f u
      · simp [h1, hu, Dvd.intro u rfl]; omega
      · simp [h1, hu]; omega
    · simp [hq]
  · have e1 : ∀ P : Prop, ¬ (W ∣ j ∧ j / W < N ∧ P) := fun P h' => h ⟨h'.1, h'.2.1⟩
    simp only [decide_eq_false (e1 _), Bool.and_false]

end

/-- Repunits split. -/
theorem ones_add (W a : Nat) : ∀ b, encV W (fun _ => 1) a + 2 ^ (W * a) * encV W (fun _ => 1) b =
    encV W (fun _ => 1) (a + b)
  | 0 => by simp [encV]
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 from rfl, encV_succ, encV_succ, ← ones_add W a b,
      Nat.mul_add W a b, Nat.pow_add]
    ring

/-- Prefix sums by a repunit product. -/
theorem prefix_mul (W : Nat) (g : Nat → Nat) (N : Nat) :
    encV W g N * encV W (fun _ => 1) N =
      encV W (fun L => ∑ u ∈ range (L + 1), g u) N +
        2 ^ (W * N) * ∑ u ∈ range N, g u * encV W (fun _ => 1) u := by
  have h1 : encV W g N * encV W (fun _ => 1) N =
      ∑ u ∈ range N, (g u * 2 ^ (W * u) * encV W (fun _ => 1) (N - u) +
        2 ^ (W * N) * (g u * encV W (fun _ => 1) u)) := by
    unfold encV; rw [sum_mul]
    apply sum_congr rfl; intro u hu
    have hu' := mem_range.1 hu
    have e := ones_add W (N - u) u
    unfold encV at e
    rw [show N - u + u = N by omega] at e
    rw [← e, show W * N = W * u + W * (N - u) by rw [← Nat.mul_add]; congr 1; omega, Nat.pow_add]
    ring
  have h2 : encV W (fun L => ∑ u ∈ range (L + 1), g u) N =
      ∑ u ∈ range N, g u * 2 ^ (W * u) * encV W (fun _ => 1) (N - u) := by
    unfold encV
    simp only [sum_mul]
    rw [Finset.sum_comm' (t' := range N) (s' := fun u => Ico u N)]
    · apply sum_congr rfl; intro u hu
      rw [Finset.sum_Ico_eq_sum_range, mul_sum]
      apply sum_congr rfl; intro k _
      rw [Nat.mul_add, Nat.pow_add]; ring
    · intro L u
      simp only [mem_range, mem_Ico]
      omega
  rw [h1, h2, sum_add_distrib, ← mul_sum]

/-- Reading a lane below a high part. -/
theorem read_low (W : Nat) (E Q N L : Nat) (hL : L < N) :
    ((E + 2 ^ (W * N) * Q) >>> (W * L)) % 2 ^ W = (E >>> (W * L)) % 2 ^ W := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have e : 2 ^ (W * N) * Q = 2 ^ (W * L) * (2 ^ W * (2 ^ (W * (N - L - 1)) * Q)) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    congr 2
    have : N = L + 1 + (N - L - 1) := by omega
    conv_lhs => rw [this]
    ring
  rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]

/-! ### Marks from the prime list -/

/-- The number of listed primes dividing `i ≥ 1`. -/
def cntL (i : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => cntL i ps + if 1 ≤ i ∧ p ∣ i then 1 else 0

theorem cntL_le (i : Nat) : ∀ ps : List Nat, cntL i ps ≤ ps.length
  | [] => le_rfl
  | p :: ps => by
    have := cntL_le i ps
    simp only [cntL, List.length_cons]; split_ifs <;> omega

theorem cntL_zero (ps : List Nat) : cntL 0 ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [cntL, ih]

section
variable {W : Nat} (hW : 1 ≤ W)
include hW

theorem sumMarksI_eq (n : Nat) (f : Nat → Nat) : ∀ ps : List Nat, (∀ p ∈ ps, 1 ≤ p) →
    sumMarksI W (2 ^ (W * n) - 1) (encV W f (n + 1)) ps = encV W (fun u => f u + cntL (n - u) ps) (n + 1)
  | [], _ => by
    show encV W f (n + 1) = _
    simp [cntL]
  | p :: ps, h => by
    show sumMarksI W (2 ^ (W * n) - 1) (encV W f (n + 1)) ps +
      (2 ^ (W * n) - 1) / (Nat.shiftLeft 1 (W * p) - 1) = _
    rw [shl_one, multMask hW n p (h p (by simp)), renc_eq_encV,
      sumMarksI_eq n f ps (fun q hq => h q (by simp [hq])), encV_add]
    apply encV_congr; intro i _; simp only [cntL]; ring

theorem orSqI_eq (n : Nat) (S : Nat → Prop) [DecidablePred S] : ∀ ps : List Nat, (∀ p ∈ ps, 1 ≤ p) →
    orSqI W (2 ^ (W * n) - 1) (renc W n S) ps = renc W n (fun i => S i ∨ (1 ≤ i ∧ ∃ p ∈ ps, p * p ∣ i))
  | [], _ => by
    show renc W n S = _
    apply renc_congr hW; intro i _; simp
  | p :: ps, h => by
    show orSqI W (2 ^ (W * n) - 1) (renc W n S) ps |||
      (2 ^ (W * n) - 1) / (Nat.shiftLeft 1 (W * p * p) - 1) = _
    have hp := h p (by simp)
    rw [shl_one, Nat.mul_assoc, multMask hW n (p * p) (Nat.mul_pos hp hp),
      orSqI_eq n S ps (fun q hq => h q (by simp [hq])), renc_or hW]
    apply renc_congr hW
    intro i _
    simp only [List.mem_cons, exists_eq_or_imp]
    by_cases hi : 1 ≤ i <;> by_cases hs : S i <;> simp [hi, hs, or_comm, or_left_comm]

theorem ones_eq (n : Nat) : (2 ^ (W * n) - 1) / (2 ^ W - 1) = renc W n (fun i => 1 ≤ i) := by
  have := multMask hW n 1 le_rfl
  rw [Nat.mul_one] at this
  rw [this]
  apply renc_congr hW
  intro i _
  simp

theorem ones_encV (n : Nat) : renc W n (fun i => 1 ≤ i) = encV W (fun _ => 1) n := by
  rw [renc_eq_encV, encV_succ, Nat.sub_self]
  simp only [show ¬ (1 ≤ 0) by omega, ite_false, Nat.zero_mul, Nat.add_zero]
  apply encV_congr
  intro i hi
  simp [show 1 ≤ n - i by omega]

theorem renc_encV_low (n : Nat) (S : Nat → Prop) [DecidablePred S] (h0 : ¬ S 0) :
    renc W n S = encV W (fun u => if S (n - u) then 1 else 0) n := by
  rw [renc_eq_encV, encV_succ, Nat.sub_self]
  simp [h0]

end

/-- `ps` is the list of the primes `≤ T`. -/
def PL (T : Nat) (ps : List Nat) : Prop :=
  ps.Nodup ∧ (∀ p ∈ ps, p < T + 1 ∧ p.Prime) ∧ ∀ p < T + 1, p.Prime → p ∈ ps

instance (T : Nat) (ps : List Nat) : Decidable (PL T ps) := by unfold PL; infer_instance

theorem cntL_card (i : Nat) (hi : 1 ≤ i) : ∀ ps : List Nat, ps.Nodup →
    cntL i ps = (ps.toFinset.filter (fun p => p ∣ i)).card
  | [], _ => rfl
  | p :: ps, h => by
    rw [List.nodup_cons] at h
    rw [cntL, cntL_card i hi ps h.2, List.toFinset_cons, filter_insert]
    have hn : p ∉ ps.toFinset.filter (fun p => p ∣ i) := by
      rw [mem_filter, List.mem_toFinset]; exact fun h' => h.1 h'.1
    by_cases hd : p ∣ i
    · rw [ite_eq_left hd, ite_eq_left ⟨hi, hd⟩, card_insert_of_notMem hn]
    · rw [ite_eq_right hd, ite_eq_right (fun h' => hd h'.2), Nat.add_zero]

theorem cntL_wT {T : Nat} {ps : List Nat} (hps : PL T ps) {i : Nat} (hi : 1 ≤ i) :
    cntL i ps = wT T i := by
  rw [cntL_card i hi ps hps.1, wT]
  congr 1
  ext p
  simp only [mem_filter, List.mem_toFinset, mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(hps.2.1 p h1).1, (hps.2.1 p h1).2, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨hps.2.2 p h1 h2, h3⟩

theorem sq_iff {T : Nat} {ps : List Nat} (hps : PL T ps) (i : Nat) :
    (∃ p ∈ ps, p * p ∣ i) ↔ ¬ SqT T i := by
  unfold SqT
  push Not
  constructor
  · rintro ⟨p, h1, h2⟩; exact ⟨p, (hps.2.1 p h1).2, by have := (hps.2.1 p h1).1; omega, h2⟩
  · rintro ⟨p, h1, h2, h3⟩; exact ⟨p, hps.2.2 p (by omega) h1, h3⟩

theorem wT_zero_iff {n T : Nat} (hT : n < (T + 1) * (T + 1)) (hT1 : 1 ≤ T) {i : Nat} (hi : i ≤ n)
    (hTi : T < i) : wT T i = 0 ↔ i.Prime := by
  unfold wT
  rw [card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h
    by_contra hnp
    have hm := Nat.minFac_prime (show i ≠ 1 by omega)
    have hsq : i.minFac * i.minFac ≤ i := by
      have := Nat.minFac_sq_le_self (by omega) hnp; rwa [pow_two] at this
    have hmT : i.minFac ≤ T := by
      by_contra h'
      have : (T + 1) * (T + 1) ≤ i.minFac * i.minFac := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact h (mem_range.2 (by omega)) ⟨hm, Nat.minFac_dvd i⟩
  · intro hp p hpr ⟨h1, h2⟩
    rw [mem_range] at hpr
    rcases hp.eq_one_or_self_of_dvd p h2 with e | e
    · exact h1.one_lt.ne' e
    · omega

/-! ### Prime counts -/

theorem cnt_succ (T x : Nat) : cnt T (x + 1) = cnt T x + if (x + 1).Prime ∧ T < x + 1 then 1 else 0 := by
  unfold cnt
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by rw [mem_filter, mem_range]; omega)]
  · simp

theorem cnt_le_zero (T x : Nat) (h : x ≤ T) : cnt T x = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p hp ⟨_, h2⟩
  rw [mem_range] at hp
  omega

theorem cnt_mono (T : Nat) {x y : Nat} (h : x ≤ y) : cnt T x ≤ cnt T y := by
  unfold cnt
  apply card_le_card
  intro p
  simp only [mem_filter, mem_range]
  rintro ⟨a, b⟩; exact ⟨by omega, b⟩

theorem cnt_le (T x : Nat) : cnt T x ≤ x + 1 := by
  unfold cnt
  have := card_filter_le (range (x + 1)) (fun p => p.Prime ∧ T < p)
  rwa [card_range] at this

theorem prefix_cnt (T n : Nat) : ∀ L < n,
    (∑ u ∈ range (L + 1), if (n - u).Prime ∧ T < n - u then 1 else 0) + cnt T (n - L - 1) = cnt T n
  | 0, h => by
    have := cnt_succ T (n - 1)
    rw [show n - 1 + 1 = n by omega] at this
    rw [sum_range_one, this]
    simp only [Nat.sub_zero]
    omega
  | L + 1, h => by
    have ih := prefix_cnt T n L (by omega)
    have hc := cnt_succ T (n - (L + 1) - 1)
    rw [show n - (L + 1) - 1 + 1 = n - L - 1 by omega] at hc
    rw [sum_range_succ, ← ih, hc, show n - (L + 1) = n - L - 1 by omega]
    ring

theorem prefix_le (n T L : Nat) :
    (∑ u ∈ range (L + 1), if (n - u).Prime ∧ T < n - u then 1 else 0) ≤ L + 1 := by
  calc _ ≤ ∑ u ∈ range (L + 1), 1 := sum_le_sum (fun u _ => by split_ifs <;> omega)
    _ = L + 1 := by simp

/-! ### Reading the prefix counts -/

/-- The high half of the repunit product. -/
theorem high_part (W : Nat) (g : Nat → Nat) (N : Nat) :
    ∑ u ∈ range N, g u * encV W (fun _ => 1) u =
      encV W (fun v => ∑ u ∈ Ico (v + 1) N, g u) N := by
  unfold encV
  simp only [mul_sum, sum_mul]
  rw [Finset.sum_comm' (t' := range N) (s' := fun v => Ico (v + 1) N)]
  · apply sum_congr rfl; intro v _; apply sum_congr rfl; intro u _; ring
  · intro u v
    simp only [mem_range, mem_Ico]
    omega

theorem read_high (W N E Q v : Nat) (hE : E < 2 ^ (W * N)) :
    ((E + 2 ^ (W * N) * Q) >>> (W * (N + v))) % 2 ^ W = (Q >>> (W * v)) % 2 ^ W := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mul_add, Nat.pow_add,
    ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hE,
    Nat.zero_add]

theorem cnt_zero (T : Nat) : cnt T 0 = 0 := cnt_le_zero T 0 (Nat.zero_le _)

theorem ico_cnt (T n v : Nat) (hv : v < n) :
    (∑ u ∈ Ico (v + 1) n, if (n - u).Prime ∧ T < n - u then 1 else 0) = cnt T (n - v - 1) := by
  have h1 := prefix_cnt T n (n - 1) (by omega)
  have h2 := prefix_cnt T n v hv
  rw [show n - 1 + 1 = n by omega, show n - (n - 1) - 1 = 0 by omega, cnt_zero] at h1
  have h3 := Finset.sum_range_add_sum_Ico (fun u => if (n - u).Prime ∧ T < n - u then 1 else 0)
    (show v + 1 ≤ n by omega)
  omega

theorem cnt_le_sub (T x : Nat) : cnt T x ≤ x - T := by
  unfold cnt
  calc _ ≤ (Ioc T x).card := by
        apply card_le_card; intro p; simp only [mem_filter, mem_range, mem_Ioc]; omega
    _ = x - T := Nat.card_Ioc _ _

/-- The low lanes of a sum of shifted copies. -/
theorem sumSh_mod (W Wt n PC T a : Nat)
    (hrd : ∀ s, 2 ≤ s → (PC >>> (Wt - W * (n / s))) % 2 ^ W = cnt T (n / s)) :
    ∀ sl : List Nat, (∀ s ∈ sl, 2 ≤ s) →
      sumSh W Wt n PC a sl % 2 ^ W = (a + (sl.map (fun s => cnt T (n / s))).sum) % 2 ^ W
  | [], _ => by simp [sumSh]
  | s :: sl, h => by
    show (sumSh W Wt n PC a sl + PC >>> (Wt - W * (n / s))) % 2 ^ W = _
    rw [Nat.add_mod, sumSh_mod W Wt n PC T a hrd sl (fun x hx => h x (by simp [hx])),
      hrd s (h s (by simp)), List.map_cons, List.sum_cons, Nat.mod_add_mod]
    congr 1; ring

theorem sum_map_le (f g : Nat → Nat) : ∀ l : List Nat, (∀ s ∈ l, f s ≤ g s) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | s :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_map_le f g l (fun x hx => h x (by simp [hx]))
    have := h s (by simp)
    omega

/-! ### The weights of the small `s` -/

def aTc (T s : Nat) : Int := if (∀ p < T + 1, p.Prime → ¬ p * p ∣ s) then (-1) ^ wT T s else 0

theorem aT_eq_aTc (T s : Nat) : aT T s = aTc T s := by
  unfold aT aTc SqT
  have : (∀ p, p.Prime → p ≤ T → ¬ p * p ∣ s) ↔ (∀ p < T + 1, p.Prime → ¬ p * p ∣ s) :=
    ⟨fun h p h1 h2 => h p h2 (by omega), fun h p h1 h2 => h p (by omega) h1⟩
  by_cases h : ∀ p, p.Prime → p ≤ T → ¬ p * p ∣ s
  · rw [ite_eq_left h, ite_eq_left (this.1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.2 h'))]

def wI (sp sn : List Nat) (s : Nat) : Int := (if s = 1 then 1 else 0) + (sp.count s : Int) - (sn.count s : Int)

theorem sum_count (S : Finset Nat) (f : Nat → Int) : ∀ l : List Nat, (∀ x ∈ l, x ∈ S) →
    ∑ s ∈ S, (l.count s : Int) * f s = (l.map f).sum
  | [], _ => by simp
  | a :: l, h => by
    have ih := sum_count S f l (fun x hx => h x (by simp [hx]))
    have ha := h a (by simp)
    simp only [List.count_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_mul, sum_add_distrib, ih]
    rw [add_comm]
    congr 1
    simp [ha]

/-- For `n ≤ B`, the listed `s` carry the whole sum over `s ≤ T`. -/
def BandOK (T B : Nat) (sp sn : List Nat) : Prop :=
  ∀ s < T + 1, 1 ≤ s → (aTc T s = wI sp sn s ∨ ∀ p < B / s + 1, T < p → ¬ p.Prime)

instance (T B : Nat) (sp sn : List Nat) : Decidable (BandOK T B sp sn) := by
  unfold BandOK; infer_instance

theorem rough_lists (T B n : Nat) (sp sn : List Nat) (hb : BandOK T B sp sn) (hnB : n ≤ B)
    (hsp : ∀ s ∈ sp, 2 ≤ s ∧ s ≤ T) (hsn : ∀ s ∈ sn, 2 ≤ s ∧ s ≤ T) (hT1 : 1 ≤ T) :
    ∑ s ∈ Icc 1 T, aT T s * (cnt T (n / s) : Int) =
      (cnt T n : Int) + (sp.map (fun s => (cnt T (n / s) : Int))).sum -
        (sn.map (fun s => (cnt T (n / s) : Int))).sum := by
  have h1 : ∀ s ∈ Icc 1 T, aT T s * (cnt T (n / s) : Int) = wI sp sn s * (cnt T (n / s) : Int) := by
    intro s hs
    rw [mem_Icc] at hs
    rcases hb s (by omega) hs.1 with h | h
    · rw [aT_eq_aTc, h]
    · have : cnt T (n / s) = 0 := by
        unfold cnt
        rw [card_eq_zero, filter_eq_empty_iff]
        intro p hp ⟨h2, h3⟩
        rw [mem_range] at hp
        have := Nat.div_le_div_right (c := s) hnB
        exact h p (by omega) h3 h2
      rw [this]; simp
  rw [sum_congr rfl h1]
  unfold wI
  simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  rw [sum_count _ _ sp (fun x hx => by rw [mem_Icc]; have := hsp x hx; omega),
    sum_count _ _ sn (fun x hx => by rw [mem_Icc]; have := hsn x hx; omega)]
  simp [show 1 ∈ Icc 1 T by rw [mem_Icc]; omega]

/-- The sum of `aT` over `1..n`. -/
theorem sumA (n T : Nat) : ∑ i ∈ Icc 1 n, aT T i =
    (((range (n + 1)).filter (EvP T)).card : Int) - ((range (n + 1)).filter (OdP T)).card := by
  rw [card_filter, card_filter]
  push_cast
  rw [← sum_sub_distrib]
  symm
  rw [← sum_subset (show Icc 1 n ⊆ range (n + 1) by intro x hx; rw [mem_Icc] at hx; rw [mem_range]; omega)]
  · apply sum_congr rfl
    intro i hi
    rw [mem_Icc] at hi
    unfold aT EvP OdP
    by_cases h : SqT T i
    · rw [ite_eq_left h]
      rcases Nat.even_or_odd (wT T i) with he | ho
      · rw [he.neg_one_pow]
        simp [h, Nat.not_odd_iff_even.2 he, show 1 ≤ i by omega]
      · rw [ho.neg_one_pow]
        simp [h, ho, show 1 ≤ i by omega]
    · rw [ite_eq_right h]; simp [h]
  · intro x hx hx'
    have : x = 0 := by rw [mem_Icc] at hx'; rw [mem_range] at hx; omega
    subst this
    unfold EvP OdP
    simp

theorem sel_eq (a b : Nat) : sel a b = (a : Int) - b := by rw [sel_resInt, resInt_eq]

theorem nadd (a b : Nat) : Nat.add a b = a + b := rfl
theorem nsub (a b : Nat) : Nat.sub a b = a - b := rfl
theorem nmul (a b : Nat) : Nat.mul a b = a * b := rfl
theorem ndiv (a b : Nat) : Nat.div a b = a / b := rfl
theorem nmod (a b : Nat) : Nat.mod a b = a % b := rfl
theorem nland (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem nlor (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem nxor (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem nshr (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl

/-- The configuration of a band, checked by `decide`. -/
def Cfg (W T B : Nat) (ps qs sp sn : List Nat) : Prop :=
  (∀ p ∈ qs, p ∈ ps) ∧ (∀ p ∈ ps, p ∉ qs → B < p * p) ∧ PL T ps ∧ ps.length ≤ 2 ^ (W - 1) ∧ (∀ s ∈ sp, 2 ≤ s ∧ s ≤ T) ∧ (∀ s ∈ sn, 2 ≤ s ∧ s ≤ T) ∧
    BandOK T B sp sn ∧ B < (T + 1) * (T + 1) ∧ B + 2 < 2 ^ W ∧ 1 ≤ T ∧ 2 ≤ W ∧
    (B - T) + (sp.map (fun s => B / s - T)).sum < 2 ^ W ∧ (sn.map (fun s => B / s - T)).sum < 2 ^ W

instance (W T B : Nat) (ps qs sp sn : List Nat) : Decidable (Cfg W T B ps qs sp sn) := by
  unfold Cfg; infer_instance

theorem wT_one (T : Nat) : wT T 1 = 0 := by
  unfold wT; rw [card_eq_zero, filter_eq_empty_iff]
  intro p _ ⟨h1, h2⟩; exact h1.one_lt.ne' (Nat.dvd_one.1 h2)

theorem wT_pos (T i : Nat) (h2 : 2 ≤ i) (hiT : i ≤ T) : 1 ≤ wT T i := by
  unfold wT
  apply card_pos.2
  exact ⟨i.minFac, mem_filter.2 ⟨mem_range.2 (by have := Nat.minFac_le (show 0 < i by omega); omega),
    Nat.minFac_prime (by omega), Nat.minFac_dvd i⟩⟩

theorem map_sub_sum (a : Int) (f : Nat → Int) : ∀ l : List Nat,
    (l.map (fun s => a - f s)).sum = l.length * a - (l.map f).sum
  | [] => by simp
  | x :: l => by
    simp only [List.map_cons, List.sum_cons, map_sub_sum a f l, List.length_cons]
    push_cast; ring

theorem mS4_correct (W T B p0 : Nat) (ps qs sp : List Nat) (s0 : Nat) (sn : List Nat) (n : Nat)
    (hc : Cfg W T B (p0 :: ps) (p0 :: qs) sp (s0 :: sn)) (hn : 1 ≤ n) (hnB : n ≤ B) :
    mS4 W T p0 ps qs sp s0 sn n = mertensSpec n := by
  obtain ⟨hqs, hqb, hps, hlen, hsp, hsn, hband, hTB, hWB, hT1, hW2, hbP, hbN⟩ := hc
  have hW : 1 ≤ W := by omega
  have hbig : n + 2 < 2 ^ W := by omega
  have hT : n < (T + 1) * (T + 1) := Nat.lt_of_le_of_lt hnB hTB
  have hps1 : ∀ p ∈ p0 :: ps, 1 ≤ p := fun p hp => (hps.2.1 p hp).2.one_lt.le
  have hp0 : 1 ≤ p0 := hps1 p0 (by simp)
  unfold mS4
  simp only [nadd, nsub, nmul, ndiv, nmod, nland, nxor, nshr, shl_one]
  have hA : sumMarksI W (2 ^ (W * n) - 1) ((2 ^ (W * n) - 1) / (2 ^ (W * p0) - 1)) ps =
      encV W (fun u => cntL (n - u) (p0 :: ps)) (n + 1) := by
    rw [multMask hW n p0 hp0, renc_eq_encV, sumMarksI_eq hW n _ ps (fun p hp => hps1 p (by simp [hp]))]
    apply encV_congr; intro i _; simp only [cntL]; ring
  have hZ : orSqI W (2 ^ (W * n) - 1) ((2 ^ (W * n) - 1) / (2 ^ (W * p0 * p0) - 1)) qs =
      renc W n (fun i => 1 ≤ i ∧ ∃ p ∈ p0 :: ps, p * p ∣ i) := by
    rw [Nat.mul_assoc, multMask hW n (p0 * p0) (Nat.mul_pos hp0 hp0),
      orSqI_eq hW n _ qs (fun p hp => hps1 p (hqs p (by simp [hp])))]
    apply renc_congr hW; intro i hi
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, p, hp, h2⟩)
      · exact ⟨h1, p0, by simp, h2⟩
      · exact ⟨h1, p, hqs p (by simp [hp]), h2⟩
    · rintro ⟨h1, p, hp, h2⟩
      by_cases hq : p ∈ p0 :: qs
      · rcases List.mem_cons.1 hq with rfl | hq'
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, p, hq', h2⟩
      · have := hqb p hp hq
        have := Nat.le_of_dvd (by omega) h2
        omega
  rw [hA, hZ, ones_eq hW n]
  have hfA : ∀ u < n + 1, cntL (n - u) (p0 :: ps) ≤ 2 ^ (W - 1) := fun u _ => le_trans (cntL_le _ _) hlen
  have hfA' : ∀ u < n + 1, cntL (n - u) (p0 :: ps) < 2 ^ W := by
    intro u hu
    have h1 := hfA u hu
    have h2 : 2 ^ W = 2 ^ (W - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
    have := Nat.one_le_two_pow (n := W - 1)
    omega
  have hpar : encV W (fun u => cntL (n - u) (p0 :: ps)) (n + 1) &&& renc W n (fun i => 1 ≤ i) =
      renc W n (fun i => 1 ≤ i ∧ cntL i (p0 :: ps) % 2 = 1) :=
    encV_and_enc hW _ (n + 1) hfA' (fun u => 1 ≤ n - u)
  have hnz : ((encV W (fun u => cntL (n - u) (p0 :: ps)) (n + 1) + renc W n (fun i => 1 ≤ i) * (2 ^ (W - 1) - 1)) >>>
      (W - 1)) &&& renc W n (fun i => 1 ≤ i) = renc W n (fun i => 1 ≤ i ∧ 1 ≤ cntL i (p0 :: ps)) := by
    have e : renc W n (fun i => 1 ≤ i) * (2 ^ (W - 1) - 1) =
        encV W (fun u => (if 1 ≤ n - u then 1 else 0) * (2 ^ (W - 1) - 1)) (n + 1) := by
      rw [renc_eq_encV, encV_smul]
    rw [e]
    exact nz_lanes hW _ (n + 1) hfA (fun u => 1 ≤ n - u)
  have hSF : renc W n (fun i => 1 ≤ i) ^^^ renc W n (fun i => 1 ≤ i ∧ ∃ p ∈ p0 :: ps, p * p ∣ i) =
      renc W n (SFP T) := by
    rw [renc_xor hW]
    apply renc_congr hW
    intro i _
    rw [sq_iff hps]
    unfold SFP
    by_cases h : 1 ≤ i <;> by_cases h' : SqT T i <;> simp [h, h']
  have hOd : renc W n (SFP T) &&& renc W n (fun i => 1 ≤ i ∧ cntL i (p0 :: ps) % 2 = 1) = renc W n (OdP T) := by
    rw [renc_and hW]
    apply renc_congr hW
    intro i _
    unfold SFP OdP
    by_cases h : 1 ≤ i
    · rw [cntL_wT hps h, Nat.odd_iff]; tauto
    · tauto
  have hEv : renc W n (SFP T) ^^^ renc W n (OdP T) = renc W n (EvP T) := by
    rw [renc_xor hW]
    apply renc_congr hW
    intro i _
    unfold SFP OdP EvP
    by_cases h : 1 ≤ i <;> by_cases h' : SqT T i <;> by_cases h'' : Odd (wT T i) <;> simp [h, h', h'']
  have hone : 2 ^ (W * n) >>> W = renc W n (fun i => i = 1) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (by nlinarith) (by norm_num), oneMask hW n hn]
  have hP : (renc W n (fun i => 1 ≤ i) ^^^ renc W n (fun i => 1 ≤ i ∧ 1 ≤ cntL i (p0 :: ps))) ^^^
      2 ^ (W * n) >>> W = renc W n (fun i => i.Prime ∧ T < i) := by
    rw [hone, renc_xor hW, renc_xor hW]
    apply renc_congr hW
    intro i hi
    rcases Nat.lt_or_ge i 2 with h2 | h2
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [Nat.not_prime_zero]
      · simp [cntL_wT hps le_rfl, wT_one, Nat.not_prime_one]
    · have h1 : 1 ≤ i := by omega
      rw [cntL_wT hps h1]
      by_cases hTi : T < i
      · rw [← wT_zero_iff hT hT1 hi hTi]
        have : i ≠ 1 := by omega
        by_cases hw : wT T i = 0 <;> simp [h1, hTi, hw, this] <;> omega
      · have := wT_pos T i h2 (by omega)
        have : i ≠ 1 := by omega
        simp [h1, hTi, this]; omega
  rw [hpar, hnz, hSF, hOd, hEv, hP]
  have htot : renc W n (fun i => i.Prime ∧ T < i) % (2 ^ W - 1) = cnt T n := renc_mod hW _ _ hbig
  rw [htot]
  have hrd : ∀ s, 2 ≤ s → ((renc W n (fun i => i.Prime ∧ T < i) * renc W n (fun i => 1 ≤ i)) >>>
      (W * n + W * n - W - W * (n / s))) % 2 ^ W = cnt T (n / s) := by
    intro s hs
    have hlt : n / s < n := Nat.div_lt_self (by omega) (by omega)
    have e : W * n + W * n - W - W * (n / s) = W * (n + (n - 1 - n / s)) := by
      generalize n / s = q at hlt
      have h1 : W * (q + 1) ≤ W * n := Nat.mul_le_mul_left W hlt
      rw [Nat.mul_succ] at h1
      rw [Nat.mul_add, Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
      omega
    rw [e, renc_encV_low hW n _ (by simp), ones_encV hW n, prefix_mul, high_part]
    have hG : ∀ L < n, (∑ u ∈ range (L + 1), if (n - u).Prime ∧ T < n - u then 1 else 0) < 2 ^ W :=
      fun L hL => by have := prefix_le n T L; omega
    rw [read_high _ _ _ _ _ (encV_lt W _ n hG)]
    have hH : ∀ v < n, (∑ u ∈ Ico (v + 1) n, if (n - u).Prime ∧ T < n - u then 1 else 0) < 2 ^ W := by
      intro v hv
      rw [ico_cnt T n v hv]
      have := cnt_le T (n - v - 1); omega
    have hv : n - 1 - n / s < n := by generalize n / s = q at hlt; omega
    rw [encV_read W _ n hH (n - 1 - n / s) hv, ico_cnt T n (n - 1 - n / s) hv]
    congr 1; generalize n / s = q at hlt; omega
  generalize renc W n (fun i => i.Prime ∧ T < i) * renc W n (fun i => 1 ≤ i) = PC at hrd ⊢
  have hmask : ∀ x, x &&& (2 ^ W - 1) = x % 2 ^ W := fun x => Nat.and_two_pow_sub_one_eq_mod x W
  have hcB : ∀ s, 1 ≤ s → cnt T (n / s) ≤ B / s - T := fun s hs =>
    le_trans (cnt_le_sub T _) (Nat.sub_le_sub_right (Nat.div_le_div_right hnB) T)
  have hSP : sumSh W (W * n + W * n - W) n PC (cnt T n) sp &&& (2 ^ W - 1) =
      cnt T n + (sp.map (fun s => cnt T (n / s))).sum := by
    rw [hmask, sumSh_mod W _ n PC T _ hrd sp (fun s hs => (hsp s hs).1)]
    apply Nat.mod_eq_of_lt
    have h1 := sum_map_le _ _ sp (fun s hs => hcB s (by have := (hsp s hs).1; omega))
    have h2 : cnt T n ≤ B - T := by
      have := cnt_le_sub T n; omega
    omega
  have hSN : sumSh W (W * n + W * n - W) n PC (PC >>> (W * n + W * n - W - W * (n / s0))) sn &&& (2 ^ W - 1) =
      cnt T (n / s0) + (sn.map (fun s => cnt T (n / s))).sum := by
    rw [hmask, sumSh_mod W _ n PC T _ hrd sn (fun s hs => (hsn s (by simp [hs])).1), Nat.add_mod,
      hrd s0 (hsn s0 (by simp)).1, Nat.add_mod_mod]
    apply Nat.mod_eq_of_lt
    have h1 := sum_map_le _ _ (s0 :: sn) (fun s hs => hcB s (by have := (hsn s hs).1; omega))
    simp only [List.map_cons, List.sum_cons] at h1 hbN
    omega
  rw [hSP, hSN, renc_mod hW _ _ hbig, renc_mod hW _ _ hbig, sel_eq]
  rw [mertensSpec, mertens_split hT, sumA, rough_lists T B n sp (s0 :: sn) hband hnB hsp hsn hT1]
  simp only [List.map_cons, List.sum_cons]
  push_cast
  simp only [List.map_map, Function.comp_def]
  ring

theorem cfg1 : Cfg 6 5 35 [2, 3, 5] [2, 3, 5] [] [2, 3, 5] := by decide
theorem cfg2 : Cfg 7 7 63 [2, 3, 5, 7] [2, 3, 5, 7] [] [2, 3, 5] := by decide
theorem cfg3 : Cfg 7 9 99 [2, 3, 5, 7] [2, 3, 5, 7] [6] [2, 3, 5, 7] := by decide
theorem cfg4 : Cfg 8 12 168 [2, 3, 5, 7, 11] [2, 3, 5, 7, 11] [6, 10] [2, 3, 5, 7, 11] := by decide
theorem cfg6 : Cfg 9 18 360 [2, 3, 5, 7, 11, 13, 17] [2, 3, 5, 7, 11, 13, 17] [6, 10, 14, 15] [2, 3, 5, 7, 11, 13, 17] := by decide
theorem cfg7 : Cfg 10 23 528 [2, 3, 5, 7, 11, 13, 17, 19, 23] [2, 3, 5, 7, 11, 13, 17, 19] [6, 10, 14, 15] [2, 3, 5, 7, 11, 13, 17, 19] := by decide

theorem implOld_correct : ∀ n, implOld n = mertensSpec n := by
  intro n
  unfold implOld
  rcases Nat.lt_or_ge n 100 with a1 | a1
  · rw [bleF a1]
    rcases Nat.lt_or_ge n 36 with a2 | a2
    · rw [bleF a2]; show m1 n = _; rw [m1_eq]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [show q1Src 0 = 0 by decide]; simp [mertensSpec]
      · exact mS4_correct _ _ _ _ _ _ _ _ _ n cfg1 hn (by omega)
    · rw [bleT a2]
      rcases Nat.lt_or_ge n 64 with a3 | a3
      · rw [bleF a3]; show m2 n = _; rw [m2_eq]
        exact mS4_correct _ _ _ _ _ _ _ _ _ n cfg2 (by omega) (by omega)
      · rw [bleT a3]; show m3 n = _; rw [m3_eq]
        exact mS4_correct _ _ _ _ _ _ _ _ _ n cfg3 (by omega) (by omega)
  · rw [bleT a1]
    rcases Nat.lt_or_ge n 361 with a2 | a2
    · rw [bleF a2]
      rcases Nat.lt_or_ge n 169 with a3 | a3
      · rw [bleF a3]; show m4 n = _; rw [m4_eq]
        exact mS4_correct _ _ _ _ _ _ _ _ _ n cfg4 (by omega) (by omega)
      · rw [bleT a3]; show m6 n = _; rw [m6_eq]
        exact mS4_correct _ _ _ _ _ _ _ _ _ n cfg6 (by omega) (by omega)
    · rw [bleT a2]
      rcases Nat.lt_or_ge n 529 with a3 | a3
      · rw [bleF a3]; show m7 n = _; rw [m7_eq]
        exact mS4_correct _ _ _ _ _ _ _ _ _ n cfg7 (by omega) (by omega)
      · rw [bleT a3]; show loopI n = _; rw [loopI_eq]; exact implRef_correct n


/-- The 27 Oct entry (`impl` of mertens_Submission_recsel.lean, md5 9c7b235253a2), renamed: correct for every `n`. -/
def slow (n : Nat) : Int :=
  Bool.rec (motive := fun _ => Int)
    (Bool.rec (motive := fun _ => Int) (m1 n) (Bool.rec (motive := fun _ => Int) (m2 n) (m3 n) (Nat.ble (nat_lit 64) n)) (Nat.ble (nat_lit 36) n))
    (Bool.rec (motive := fun _ => Int)
      (Bool.rec (motive := fun _ => Int) (m4 n) (m6 n) (Nat.ble (nat_lit 169) n))
      (Bool.rec (motive := fun _ => Int) (m7 n) (loopI n) (Nat.ble (nat_lit 529) n))
      (Nat.ble (nat_lit 361) n))
    (Nat.ble (nat_lit 100) n)


theorem slow_correct : ∀ n, slow n = mertensSpec n := fun n => implOld_correct n

/-! ## Fast path (r18 m3_O): one residue, offset-free lanes

`F(n) = n + H(n) - 2 [n ≥ 1] + (2 - 2p) T(n)` with `H = C - 2 ∑_(a ∣ P, a ≥ t) ∑_(k ∣ P) μ(a) μ(k) ⌊n / (a k)⌋`,
`T(n) = ∑_(k ∣ P) μ(k) ⌊n / (t k)⌋`, `t = 17`, `p = S_P(t - 1)`, `P = 2·3·5·7·11·13·17·19·23·29`; for `t ≤ n ≤ 516`
this is `n - M(n)`. Every term is a homogeneous lane `⌊n r / 2^K⌋` (no input offset), packed in `A` with the field
mask `MASK` (both scaled by `2^90`, `2^18 ≡ 1 (mod 513)`). `rr n = ((A * n) &&& MASK) % 513`.
`impl` returns `n - rr n` when `rr n > n`; otherwise it returns `d = n - rr n` when `103 d ≤ rr n`, else the proved
entry `loopI`. Agreement with `slow` below 517 is checked by the kernel; from 517 on `103 (n - rr n) > 512 ≥ rr n`. -/

def rr (n : Nat) : Nat := (Nat.mod (Nat.land (nat_lit 674810573160095497242249995442848067696972390725777154060429379092941299952541937466290225948473506413624042411871632093628940343553279317772870948774463287286570524848275012311728567660227765139957723766403134714117819043831026165096438776542129737454959160792023926980661982018385278090913496232528310722432939060228117267986185968307150520530841504447120581318716209106728929494506459930650688170653188173681891777811910547957181334428969938460919568902892757261201166186074906698470530925481089392220689956657890591552711133231578301348701441144925888463241216) (Nat.mul (nat_lit 1325711994848207322017700780411565323585063473047970047393129250952228929143615724096688585564792731693608448982175460530217940437917709903619699386354545633770457340605223206661820303257583535172850813484354537785527915352475936878854471627381397489720688816041350959562151730993334242601178288639449971346701420110723499134741736768493173802037482386986345115070605897877539256461110537955267399384014893774719007457338815321893876480959258654863710793252840459350942125533582666735675941001703977435388738349509938387746246041188053492454186963361581601128448) n)) (nat_lit 513))

/-- The Mertens function: one packed residue for small `n` (both signs read by `Nat.rec` predecessors), the proved entry otherwise. -/
def implSrc (n : Nat) : Int :=
  Nat.rec (motive := fun _ => Nat → Int) (fun m => Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (fun p _ => Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (fun p _ m => (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (fun p _ => (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (fun p _ => (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (fun p _ => (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (fun _ _ => loopI)) p)) p)) p)) (Nat.add p (Nat.shiftRight (nat_lit 1048576) m)) m) p) (Nat.sub m (Nat.mod (Nat.land (nat_lit 674810573160095497242249995442848067696972390725777154060429379092941299952541937466290225948473506413624042411871632093628940343553279317772870948774463287286570524848275012311728567660227765139957723766403134714117819043831026165096438776542129737454959160792023926980661982018385278090913496232528310722432939060228117267986185968307150520530841504447120581318716209106728929494506459930650688170653188173681891777811910547957181334428969938460919568902892757261201166186074906698470530925481089392220689956657890591552711133231578301348701441144925888463241216) (Nat.mul (nat_lit 1325711994848207322017700780411565323585063473047970047393129250952228929143615724096688585564792731693608448982175460530217940437917709903619699386354545633770457340605223206661820303257583535172850813484354537785527915352475936878854471627381397489720688816041350959562151730993334242601178288639449971346701420110723499134741736768493173802037482386986345115070605897877539256461110537955267399384014893774719007457338815321893876480959258654863710793252840459350942125533582666735675941001703977435388738349509938387746246041188053492454186963361581601128448) m)) (nat_lit 513))) m) (fun p _ _ => Int.negSucc (@OfNat.ofNat Nat p (instOfNatNat p))) (Nat.sub (Nat.mod (Nat.land (nat_lit 674810573160095497242249995442848067696972390725777154060429379092941299952541937466290225948473506413624042411871632093628940343553279317772870948774463287286570524848275012311728567660227765139957723766403134714117819043831026165096438776542129737454959160792023926980661982018385278090913496232528310722432939060228117267986185968307150520530841504447120581318716209106728929494506459930650688170653188173681891777811910547957181334428969938460919568902892757261201166186074906698470530925481089392220689956657890591552711133231578301348701441144925888463241216) (Nat.mul (nat_lit 1325711994848207322017700780411565323585063473047970047393129250952228929143615724096688585564792731693608448982175460530217940437917709903619699386354545633770457340605223206661820303257583535172850813484354537785527915352475936878854471627381397489720688816041350959562151730993334242601178288639449971346701420110723499134741736768493173802037482386986345115070605897877539256461110537955267399384014893774719007457338815321893876480959258654863710793252840459350942125533582666735675941001703977435388738349509938387746246041188053492454186963361581601128448) n)) (nat_lit 513)) n) n

theorem impl_unf (n : Nat) : implSrc n =
  Nat.rec (motive := fun _ => Nat → Int) (fun m => Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (fun p _ => Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (fun p _ m => (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (fun p _ => (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (fun p _ => (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (fun p _ => (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (fun _ _ => loopI)) p)) p)) p)) (Nat.add p (Nat.shiftRight (nat_lit 1048576) m)) m) p) (Nat.sub m (rr m)) m) (fun p _ _ => Int.negSucc (@OfNat.ofNat Nat p (instOfNatNat p))) (Nat.sub (rr n) n) n := rfl

theorem impl_small : ∀ n, n < 518 → implSrc n = slow n := by decide +kernel

theorem rr_lt (n : Nat) : rr n < 513 := Nat.mod_lt _ (by decide)

theorem impl_large (n : Nat) (h : 518 ≤ n) : implSrc n = loopI n := by
  rw [impl_unf]
  have h0 := rr_lt n
  have h1 : Nat.sub (rr n) n = 0 := by show rr n - n = 0; omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.sub n (rr n) = k + 6 := ⟨n - rr n - 6, by show n - rr n = _; omega⟩
  rw [h1]
  show Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (fun p _ => Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (fun p _ m => (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (fun p _ => (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (fun p _ => (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (fun p _ => (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (fun _ _ => loopI)) p)) p)) p)) (Nat.add p (Nat.shiftRight (nat_lit 1048576) m)) m) p) (Nat.sub n (rr n)) n = loopI n
  rw [hk]
  show (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (fun p _ => (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (fun p _ => (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (fun p _ => (Nat.rec (motive := fun _ => Nat → Int) (fun _ => (Int.ofNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (fun _ _ => loopI)) p)) p)) p)) (Nat.add (k + 4) (Nat.shiftRight (nat_lit 1048576) n)) n = loopI n
  obtain ⟨j, hj⟩ : ∃ j, Nat.add (k + 4) (Nat.shiftRight (nat_lit 1048576) n) = j + 4 := ⟨k + Nat.shiftRight (nat_lit 1048576) n, Nat.add_right_comm k 4 _⟩
  rw [hj]

theorem implSrc_correct : ∀ n, implSrc n = mertensSpec n := by
  intro n
  rcases Nat.lt_or_ge n 518 with h | h
  · rw [impl_small n h]; exact slow_correct n
  · rw [impl_large n h, loopI_eq]; exact implRef_correct n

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

def q290BoolRec.{u} {motive : Bool → Sort u} (f : motive false) (t : motive true) (b : Bool) : motive b :=
  match b with
  | false => f
  | true => t
@[csimp] theorem q290BoolRec_eq : @Bool.rec = @q290BoolRec := by
  funext m f t b
  cases b <;> rfl
def rrPacked (n : Nat) : Nat := (Nat.mod (Nat.land (nat_lit 193266087299534254048941574817782489755333097272395704578171908474376460579639455802316594416631314252858699395406246697449825969767378393129227955276427619384338975158134631963506486676613276715329788059175954372537452941708150686941756040813061453418716868830205126322897984745620376049286502492732210235266928378507599978043517394780606401748743744475545046906115375965743635507248246040841460595988846618345984) (Nat.mul (nat_lit 214883854340108294706789206011997194381407150134865313905320450221079699676621814405570771128682832765945126933019867592833544874794563536664132756875206695747915992442136598863177603572703987458966080637791720945156251716305687166270769743614208205569820493923694791303734667834577466680302731802992754036350339057123190199529526526864934585073270096235709494298570538240617817717034596958022608602192469299143) n)) (nat_lit 513))
theorem rrPacked_lt (n : Nat) : rrPacked n < 513 := Nat.mod_lt _ (by decide)
def q290FastThree (m r : Nat) : Int :=
  Bool.rec (motive := fun _ => Int) (loopI m) (Int.ofNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (Nat.beq m (Nat.add (nat_lit 28) (Nat.sub r (nat_lit 25))))
def q290FastTwo (m r : Nat) : Int :=
  Bool.rec (motive := fun _ => Int) (q290FastThree m r) (Int.ofNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Nat.beq m (Nat.add (nat_lit 27) (Nat.sub r (nat_lit 25))))
def q290FastOne (m r : Nat) : Int :=
  Bool.rec (motive := fun _ => Int) (q290FastTwo m r) (Int.ofNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.beq m (Nat.add (nat_lit 1) r))
def q290FastPos (m : Nat) : Int :=
  Bool.rec (motive := fun _ => Int) (q290FastOne m (Nat.mod (Nat.land (nat_lit 193266087299534254048941574817782489755333097272395704578171908474376460579639455802316594416631314252858699395406246697449825969767378393129227955276427619384338975158134631963506486676613276715329788059175954372537452941708150686941756040813061453418716868830205126322897984745620376049286502492732210235266928378507599978043517394780606401748743744475545046906115375965743635507248246040841460595988846618345984) (Nat.mul (nat_lit 214883854340108294706789206011997194381407150134865313905320450221079699676621814405570771128682832765945126933019867592833544874794563536664132756875206695747915992442136598863177603572703987458966080637791720945156251716305687166270769743614208205569820493923694791303734667834577466680302731802992754036350339057123190199529526526864934585073270096235709494298570538240617817717034596958022608602192469299143) m)) (nat_lit 513))) (Int.ofNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Nat.beq m (Nat.mod (Nat.land (nat_lit 193266087299534254048941574817782489755333097272395704578171908474376460579639455802316594416631314252858699395406246697449825969767378393129227955276427619384338975158134631963506486676613276715329788059175954372537452941708150686941756040813061453418716868830205126322897984745620376049286502492732210235266928378507599978043517394780606401748743744475545046906115375965743635507248246040841460595988846618345984) (Nat.mul (nat_lit 214883854340108294706789206011997194381407150134865313905320450221079699676621814405570771128682832765945126933019867592833544874794563536664132756875206695747915992442136598863177603572703987458966080637791720945156251716305687166270769743614208205569820493923694791303734667834577466680302731802992754036350339057123190199529526526864934585073270096235709494298570538240617817717034596958022608602192469299143) m)) (nat_lit 513)))

def implRuntime (n : Nat) : Int :=
  Nat.rec (motive := fun _ => Nat → Int) q290FastPos (fun p _ _ => Int.negSucc (@OfNat.ofNat Nat p (instOfNatNat p))) (Nat.sub (Nat.mod (Nat.land (nat_lit 193266087299534254048941574817782489755333097272395704578171908474376460579639455802316594416631314252858699395406246697449825969767378393129227955276427619384338975158134631963506486676613276715329788059175954372537452941708150686941756040813061453418716868830205126322897984745620376049286502492732210235266928378507599978043517394780606401748743744475545046906115375965743635507248246040841460595988846618345984) (Nat.mul (nat_lit 214883854340108294706789206011997194381407150134865313905320450221079699676621814405570771128682832765945126933019867592833544874794563536664132756875206695747915992442136598863177603572703987458966080637791720945156251716305687166270769743614208205569820493923694791303734667834577466680302731802992754036350339057123190199529526526864934585073270096235709494298570538240617817717034596958022608602192469299143) n)) (nat_lit 513)) n) n

def impl : Nat → Int := inlineFb% implRuntime
kernel_rfl q290Extracted : impl = implRuntime

theorem q290LitSmall : ∀ n, n < 518 → implRuntime n = implSrc n := by decide +kernel

theorem q290LitLarge (n : Nat) (h : 518 ≤ n) : implRuntime n = loopI n := by
  have hr := rrPacked_lt n
  have hn : Nat.sub (rrPacked n) n = 0 := by change rrPacked n - n = 0; omega
  have neq (k : Nat) (hk : k < n) : Nat.beq n k = false := by
    cases e : Nat.beq n k with
    | false => rfl
    | true => have he := Nat.eq_of_beq_eq_true e; omega
  have h0 := neq (rrPacked n) (by omega)
  have h1 := neq (Nat.add (nat_lit 1) (rrPacked n)) (by change 1 + rrPacked n < n; omega)
  have h2 := neq (Nat.add (nat_lit 27) (Nat.sub (rrPacked n) (nat_lit 25))) (by change 27 + (rrPacked n - 25) < n; omega)
  have h3 := neq (Nat.add (nat_lit 28) (Nat.sub (rrPacked n) (nat_lit 25))) (by change 28 + (rrPacked n - 25) < n; omega)
  unfold implRuntime
  change Nat.rec (motive := fun _ => Nat → Int) q290FastPos _ (Nat.sub (rrPacked n) n) n = _
  rw [hn]
  change q290FastPos n = loopI n
  simp only [rrPacked] at h0 h1 h2 h3
  simp only [q290FastPos, q290FastOne, q290FastTwo, q290FastThree, h0, h1, h2, h3]
  all_goals rfl

theorem implFb_eq : impl = implSrc := by
  rw [q290Extracted]
  funext n
  by_cases h : n < 518
  · exact q290LitSmall n h
  · exact (q290LitLarge n (by omega)).trans (impl_large n (by omega)).symm

theorem impl_correct : ∀ n, impl n = mertensSpec n := by
  intro n
  rw [implFb_eq]
  exact implSrc_correct n

end Submission
