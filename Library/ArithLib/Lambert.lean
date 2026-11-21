module

public import Init

@[expose] public section

/-!
# ArithLib.Lambert: a sum of periodic sequences read off by one division (G2)

Digits are indexed from `1`, most significant first: `hor b c N = Σ_{n=1}^{N} c n * b^(N-n)`.
For a sequence with `a (n + k) = w * a n` (`n ≥ 1`; `w = 1` periodic, `w = 0` finitely supported on
`1..k`, `w = -1` antiperiodic) put `Q = hor b a k`, `QN = hor b (a (N + ·)) k`, `D = b^k - w`.
* `per_seq` (over `Int`, any `b`, signed values): `b^N * Q = D * hor b a N + QN`.
* `family`: for finitely many such sequences and multipliers `μ j` with `D j * μ j = L`:
  `b^N * A = L * V + R` with `A = Σ Q j μ j`, `V = hor b (Σ a j) N`, `R = Σ QN j μ j`.
* `ediv_eq_iff`: `(L V + R) / L = V ↔ 0 ≤ R < L`; `tail_period`: `(b^P - 1) R = L * (next P digits)`
  for a common period `P`; `one_division`: if the next `P` digits lie in `[0, b-1]` and one is
  `≤ b - 2`, then `(b^N * A) / L = V` (exact criterion; numerically, all digits `b - 1` gives `V + 1`).
* `Nat` (the brief's form): `familyN` (i), `div_eq_iffN` (ii), `digitN` (iii), `horN_mod` (digit sum
  modulo `b - 1`), `offset_div` (offset numerator), `lambert` (divisor sums) and `lambert_exact`.
Core Lean only (`import Init`).
-/

namespace ArithLib

/-! ## Horner values and finite sums -/

/-- `hor b c N = Σ_{n=1}^{N} c n * b^(N-n)`. -/
def hor (b : Int) (c : Nat → Int) : Nat → Int
  | 0 => 0
  | N + 1 => b * hor b c N + c (N + 1)

/-- `Nat` version of `hor`. -/
def horN (b : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => b * horN b c N + c (N + 1)

/-- `sumJ f J = Σ_{j<J} f j`. -/
def sumJ (f : Nat → Int) : Nat → Int
  | 0 => 0
  | J + 1 => sumJ f J + f J

/-- `Nat` version of `sumJ`. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | J + 1 => sumN f J + f J

/-- `sumTo c N = Σ_{n=1}^{N} c n`. -/
def sumTo (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sumTo c N + c (N + 1)

theorem horN_cast (b : Nat) (c : Nat → Nat) :
    ∀ N, ((horN b c N : Nat) : Int) = hor (b : Int) (fun n => (c n : Int)) N
  | 0 => rfl
  | N + 1 => by
    show (((b * horN b c N + c (N + 1) : Nat)) : Int) = (b : Int) * hor b (fun n => (c n : Int)) N + c (N + 1)
    rw [Int.natCast_add, Int.natCast_mul, horN_cast b c N]

theorem sumN_cast (f : Nat → Nat) : ∀ J, ((sumN f J : Nat) : Int) = sumJ (fun j => (f j : Int)) J
  | 0 => rfl
  | J + 1 => by
    show ((sumN f J + f J : Nat) : Int) = sumJ (fun j => (f j : Int)) J + f J
    rw [Int.natCast_add, sumN_cast f J]

theorem hor_congr (b : Int) (c d : Nat → Int) :
    ∀ N, (∀ n, 1 ≤ n → n ≤ N → c n = d n) → hor b c N = hor b d N
  | 0, _ => rfl
  | N + 1, h => by
    show b * hor b c N + c (N + 1) = b * hor b d N + d (N + 1)
    rw [hor_congr b c d N (fun n h1 h2 => h n h1 (by omega)), h (N + 1) (by omega) (Nat.le_refl _)]

theorem sumJ_congr (f g : Nat → Int) : ∀ J, (∀ j, j < J → f j = g j) → sumJ f J = sumJ g J
  | 0, _ => rfl
  | J + 1, h => by
    show sumJ f J + f J = sumJ g J + g J
    rw [sumJ_congr f g J (fun j hj => h j (by omega)), h J (by omega)]

theorem sumN_congr (f g : Nat → Nat) : ∀ J, (∀ j, j < J → f j = g j) → sumN f J = sumN g J
  | 0, _ => rfl
  | J + 1, h => by
    show sumN f J + f J = sumN g J + g J
    rw [sumN_congr f g J (fun j hj => h j (by omega)), h J (by omega)]

theorem hor_add (b : Int) (c d : Nat → Int) :
    ∀ N, hor b (fun n => c n + d n) N = hor b c N + hor b d N
  | 0 => by show (0 : Int) = 0 + 0; rfl
  | N + 1 => by
    show b * hor b (fun n => c n + d n) N + (c (N + 1) + d (N + 1))
      = (b * hor b c N + c (N + 1)) + (b * hor b d N + d (N + 1))
    rw [hor_add b c d N, Int.mul_add]; omega

theorem hor_zero (b : Int) : ∀ N, hor b (fun _ => 0) N = 0
  | 0 => rfl
  | N + 1 => by show b * hor b (fun _ => 0) N + 0 = 0; rw [hor_zero b N, Int.mul_zero]; rfl

theorem hor_sumJ (b : Int) (a : Nat → Nat → Int) (N : Nat) :
    ∀ J, hor b (fun n => sumJ (fun j => a j n) J) N = sumJ (fun j => hor b (a j) N) J
  | 0 => hor_zero b N
  | J + 1 => by
    show hor b (fun n => sumJ (fun j => a j n) J + a J n) N = sumJ (fun j => hor b (a j) N) J + hor b (a J) N
    rw [hor_add, hor_sumJ b a N J]

/-- Reading `k` digits one place later: `b * hor g k + g (k+1) = g 1 * b^k + hor (g (· + 1)) k`. -/
theorem hor_shift (b : Int) (g : Nat → Int) :
    ∀ k, b * hor b g k + g (k + 1) = g 1 * b ^ k + hor b (fun t => g (t + 1)) k
  | 0 => by show b * 0 + g 1 = g 1 * b ^ 0 + 0; rw [Int.pow_zero, Int.mul_zero, Int.mul_one]; omega
  | k + 1 => by
    have ih := hor_shift b g k
    show b * (b * hor b g k + g (k + 1)) + g (k + 1 + 1)
      = g 1 * b ^ (k + 1) + (b * hor b (fun t => g (t + 1)) k + g (k + 1 + 1))
    rw [ih, Int.pow_succ]
    generalize hor b (fun t => g (t + 1)) k = H
    generalize b ^ k = B
    grind

/-! ## (i): one sequence and a family, over `Int` -/

/-- **G2 (i), one sequence.** `a (n + k) = w * a n` for `n ≥ 1` gives
`b^N * Q = (b^k - w) * V_N + QN_N`, for every integer `b` and integer values. -/
theorem per_seq (b w : Int) (k : Nat) (a : Nat → Int) (hper : ∀ n, 1 ≤ n → a (n + k) = w * a n) :
    ∀ N : Nat, b ^ N * hor b a k = (b ^ k - w) * hor b a N + hor b (fun t => a (N + t)) k
  | 0 => by
    rw [Int.pow_zero, Int.one_mul]
    show hor b a k = (b ^ k - w) * 0 + hor b (fun t => a (0 + t)) k
    rw [Int.mul_zero, Int.zero_add]
    exact hor_congr b _ _ k (fun n _ _ => by rw [Nat.zero_add])
  | N + 1 => by
    have ih := per_seq b w k a hper N
    have hs := hor_shift b (fun t => a (N + t)) k
    have e1 : a (N + (k + 1)) = w * a (N + 1) := by
      rw [show N + (k + 1) = (N + 1) + k by omega]; exact hper (N + 1) (by omega)
    have e2 : hor b (fun t => a (N + (t + 1))) k = hor b (fun t => a (N + 1 + t)) k :=
      hor_congr b _ _ k (fun n _ _ => by rw [show N + (n + 1) = N + 1 + n by omega])
    rw [e1, e2] at hs
    show b ^ (N + 1) * hor b a k = (b ^ k - w) * (b * hor b a N + a (N + 1)) + hor b (fun t => a (N + 1 + t)) k
    rw [Int.pow_succ]
    generalize hor b (fun t => a (N + 1 + t)) k = Q1 at hs ⊢
    generalize hor b (fun t => a (N + t)) k = Q0 at hs ih
    generalize hor b a N = V at ih ⊢
    generalize hor b a k = Q at ih ⊢
    generalize a (N + 1) = x at hs ⊢
    generalize b ^ N = B at ih ⊢
    generalize b ^ k = Bk at ih hs ⊢
    rw [show B * b * Q = b * (B * Q) by grind, ih, show Q1 = b * Q0 + w * x - x * Bk by omega]
    grind

theorem family_sum (b L : Int) (k : Nat → Nat) (w : Nat → Int) (a : Nat → Nat → Int) (μ : Nat → Int) (N : Nat) :
    ∀ J : Nat, (∀ j, j < J → ∀ n, 1 ≤ n → a j (n + k j) = w j * a j n) →
    (∀ j, j < J → (b ^ k j - w j) * μ j = L) →
    b ^ N * sumJ (fun j => hor b (a j) (k j) * μ j) J
      = L * sumJ (fun j => hor b (a j) N) J + sumJ (fun j => hor b (fun t => a j (N + t)) (k j) * μ j) J
  | 0, _, _ => by show b ^ N * 0 = L * 0 + 0; rw [Int.mul_zero, Int.mul_zero]; rfl
  | J + 1, hp, hL => by
    have ih := family_sum b L k w a μ N J (fun j hj => hp j (by omega)) (fun j hj => hL j (by omega))
    have h1 := per_seq b (w J) (k J) (a J) (hp J (by omega)) N
    have h2 := hL J (by omega)
    show b ^ N * (sumJ (fun j => hor b (a j) (k j) * μ j) J + hor b (a J) (k J) * μ J)
      = L * (sumJ (fun j => hor b (a j) N) J + hor b (a J) N)
        + (sumJ (fun j => hor b (fun t => a j (N + t)) (k j) * μ j) J + hor b (fun t => a J (N + t)) (k J) * μ J)
    rw [Int.mul_add, ih, ← Int.mul_assoc, h1, ← h2]
    generalize sumJ (fun j => hor b (a j) N) J = SV
    generalize sumJ (fun j => hor b (fun t => a j (N + t)) (k j) * μ j) J = SR
    grind

/-- **G2 (i), a family, over `Int`.** -/
theorem family (b L : Int) (k : Nat → Nat) (w : Nat → Int) (a : Nat → Nat → Int) (μ : Nat → Int) (N J : Nat)
    (hp : ∀ j, j < J → ∀ n, 1 ≤ n → a j (n + k j) = w j * a j n)
    (hL : ∀ j, j < J → (b ^ k j - w j) * μ j = L) :
    b ^ N * sumJ (fun j => hor b (a j) (k j) * μ j) J
      = L * hor b (fun n => sumJ (fun j => a j n) J) N
        + sumJ (fun j => hor b (fun t => a j (N + t)) (k j) * μ j) J := by
  rw [hor_sumJ]; exact family_sum b L k w a μ N J hp hL

/-! ## (ii): when the one division returns `V` -/

/-- **G2 (ii), over `Int`** (`/` is `Int.ediv`, the floor for `L > 0`). -/
theorem ediv_eq_iff (L V R : Int) (hL : 0 < L) : (L * V + R) / L = V ↔ 0 ≤ R ∧ R < L := by
  rw [show L * V + R = R + L * V by omega, Int.add_mul_ediv_left R V (by omega)]
  constructor
  · intro h
    have h0 : R / L = 0 := by omega
    have hu := (Int.ediv_emod_unique (a := R) (r := R % L) (q := R / L) hL).mp ⟨rfl, rfl⟩
    rw [h0, Int.mul_zero, Int.add_zero] at hu
    omega
  · intro h; rw [Int.ediv_eq_zero_of_lt h.1 h.2, Int.zero_add]

/-- **G2 (ii), over `Nat`.** -/
theorem div_eq_iffN (L V R : Nat) (hL : 0 < L) : (L * V + R) / L = V ↔ R < L := by
  rw [show L * V + R = R + L * V by omega, Nat.add_mul_div_left R V hL]
  constructor
  · intro h
    have h0 : R / L = 0 := by omega
    have h1 := Nat.div_add_mod R L
    rw [h0, Nat.mul_zero, Nat.zero_add] at h1
    have := Nat.mod_lt R hL; omega
  · intro h; rw [Nat.div_eq_of_lt h, Nat.zero_add]

/-- **Offset numerator.** If `u ≤ R < L + u` then `(L V + R - u) / L = V` (covers `R = L ≥ 1` with `u = 1`). -/
theorem offset_div (L V R u : Nat) (hL : 0 < L) (hu : u ≤ R) (hR : R < L + u) : (L * V + R - u) / L = V := by
  rw [show L * V + R - u = L * V + (R - u) by omega]
  exact (div_eq_iffN L V (R - u) hL).mpr (by omega)

/-! ## (i) and (ii) in the brief's `Nat` form -/

theorem pow_ge_one (b : Nat) (hb : 1 ≤ b) : ∀ k : Nat, 1 ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by rw [Nat.pow_succ]; exact Nat.mul_le_mul (pow_ge_one b hb k) hb

/-- **G2 (i), the brief's `Nat` form.** Periodic `a j` (period `k j`), `D j = b^(k j) - 1 ∣ L`:
`b^N * A = L * V + R` with `A = Σ Q j * (L / D j)`, `R = Σ QN j * (L / D j)`. -/
theorem familyN (b L N : Nat) (k : Nat → Nat) (a : Nat → Nat → Nat) (J : Nat) (hb : 1 ≤ b)
    (hper : ∀ j, j < J → ∀ n, 1 ≤ n → a j (n + k j) = a j n)
    (hL : ∀ j, j < J → b ^ k j - 1 ∣ L) :
    b ^ N * sumN (fun j => horN b (a j) (k j) * (L / (b ^ k j - 1))) J
      = L * horN b (fun n => sumN (fun j => a j n) J) N
        + sumN (fun j => horN b (fun t => a j (N + t)) (k j) * (L / (b ^ k j - 1))) J := by
  have key := family (b : Int) (L : Int) k (fun _ => 1) (fun j n => (a j n : Int))
    (fun j => ((L / (b ^ k j - 1) : Nat) : Int)) N J
    (fun j hj n hn => by rw [Int.one_mul]; exact congrArg _ (hper j hj n hn))
    (fun j hj => by
      have e : ((b ^ k j - 1 : Nat) : Int) = (b : Int) ^ k j - 1 := by
        rw [Int.ofNat_sub (pow_ge_one b hb _), Int.natCast_pow]; rfl
      rw [← e, ← Int.natCast_mul, Nat.mul_div_cancel' (hL j hj)])
  have hA : ((sumN (fun j => horN b (a j) (k j) * (L / (b ^ k j - 1))) J : Nat) : Int)
      = sumJ (fun j => hor (b : Int) (fun n => (a j n : Int)) (k j) * ((L / (b ^ k j - 1) : Nat) : Int)) J := by
    rw [sumN_cast]; exact sumJ_congr _ _ J (fun j _ => by rw [Int.natCast_mul, horN_cast])
  have hR : ((sumN (fun j => horN b (fun t => a j (N + t)) (k j) * (L / (b ^ k j - 1))) J : Nat) : Int)
      = sumJ (fun j => hor (b : Int) (fun t => (a j (N + t) : Int)) (k j) * ((L / (b ^ k j - 1) : Nat) : Int)) J := by
    rw [sumN_cast]; exact sumJ_congr _ _ J (fun j _ => by rw [Int.natCast_mul, horN_cast])
  have hV : ((horN b (fun n => sumN (fun j => a j n) J) N : Nat) : Int)
      = hor (b : Int) (fun n => sumJ (fun j => (a j n : Int)) J) N := by
    rw [horN_cast]; exact hor_congr _ _ _ N (fun n _ _ => sumN_cast _ J)
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow, hA, hR, hV]
  exact key

/-! ## (iii): digits, and the digit sum modulo `b - 1` -/

theorem horN_append (b : Nat) (c : Nat → Nat) (n : Nat) :
    ∀ d, horN b c (n + d) = horN b c n * b ^ d + horN b (fun t => c (n + t)) d
  | 0 => by show horN b c n = horN b c n * b ^ 0 + 0; rw [Nat.pow_zero, Nat.mul_one]; rfl
  | d + 1 => by
    show b * horN b c (n + d) + c (n + d + 1) = horN b c n * b ^ (d + 1) + (b * horN b (fun t => c (n + t)) d + c (n + (d + 1)))
    rw [horN_append b c n d, Nat.pow_succ, show n + d + 1 = n + (d + 1) by omega]
    generalize horN b (fun t => c (n + t)) d = T
    grind

theorem horN_lt (b : Nat) (c : Nat → Nat) : ∀ d, (∀ t, 1 ≤ t → t ≤ d → c t < b) → horN b c d < b ^ d
  | 0, _ => Nat.one_pos
  | d + 1, h => by
    have ih := horN_lt b c d (fun t h1 h2 => h t h1 (by omega))
    have hc := h (d + 1) (by omega) (Nat.le_refl _)
    show b * horN b c d + c (d + 1) < b ^ (d + 1)
    have m : b * (horN b c d + 1) ≤ b * b ^ d := Nat.mul_le_mul_left b ih
    rw [Nat.mul_add, Nat.mul_one] at m
    rw [Nat.pow_succ, Nat.mul_comm (b ^ d) b]
    omega

/-- **G2 (iii).** If the digits `c 1, ..., c N` are below `b`, the `n`-th is `(V / b^(N-n)) % b`. -/
theorem digitN (b : Nat) (c : Nat → Nat) (N n : Nat) (hc : ∀ i, 1 ≤ i → i ≤ N → c i < b)
    (h1 : 1 ≤ n) (hn : n ≤ N) : horN b c N / b ^ (N - n) % b = c n := by
  obtain ⟨d, rfl⟩ : ∃ d, N = n + d := ⟨N - n, by omega⟩
  rw [show n + d - n = d by omega, horN_append]
  have hT := horN_lt b (fun t => c (n + t)) d (fun t a1 a2 => hc (n + t) (by omega) (by omega))
  have hpos : 0 < b ^ d := by omega
  rw [show horN b c n * b ^ d + horN b (fun t => c (n + t)) d = horN b (fun t => c (n + t)) d + b ^ d * horN b c n by
      rw [Nat.mul_comm]; omega,
    Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hT, Nat.zero_add]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show (b * horN b c m + c (m + 1)) % b = c (m + 1)
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hc (m + 1) (by omega) (by omega))]

/-- **Digit sum.** `V ≡ c 1 + ... + c N (mod b - 1)`. -/
theorem horN_mod (b : Nat) (c : Nat → Nat) (hb : 1 ≤ b) : ∀ N, horN b c N % (b - 1) = sumTo c N % (b - 1)
  | 0 => rfl
  | N + 1 => by
    show (b * horN b c N + c (N + 1)) % (b - 1) = (sumTo c N + c (N + 1)) % (b - 1)
    rw [show b * horN b c N + c (N + 1) = (b - 1) * horN b c N + (horN b c N + c (N + 1)) by
        rw [show b * horN b c N = (b - 1 + 1) * horN b c N by rw [Nat.sub_add_cancel hb], Nat.add_mul, Nat.one_mul]; omega,
      Nat.mul_add_mod, Nat.add_mod, horN_mod b c hb N, ← Nat.add_mod]

/-- **Digit sum, exact.** If moreover `c 1 + ... + c N < b - 1`, then `V % (b - 1)` is that sum. -/
theorem horN_mod_exact (b : Nat) (c : Nat → Nat) (hb : 1 ≤ b) (N : Nat) (h : sumTo c N < b - 1) :
    horN b c N % (b - 1) = sumTo c N := by
  rw [horN_mod b c hb, Nat.mod_eq_of_lt h]

/-! ## The exact criterion for `R < L` (common period) -/

theorem periodic_mul (a : Nat → Int) (k : Nat) (h : ∀ n, 1 ≤ n → a (n + k) = a n) :
    ∀ c n, 1 ≤ n → a (n + c * k) = a n
  | 0, n, _ => by rw [Nat.zero_mul, Nat.add_zero]
  | c + 1, n, hn => by
    rw [Nat.succ_mul, ← Nat.add_assoc, h (n + c * k) (by omega), periodic_mul a k h c n hn]

/-- **Tail identity.** With `k j ∣ P`: `(b^P - 1) * R_N = L * (the digits N+1 .. N+P read in base b)`. -/
theorem tail_period (b L : Int) (k : Nat → Nat) (a : Nat → Nat → Int) (μ : Nat → Int) (J P N : Nat)
    (hper : ∀ j, j < J → ∀ n, 1 ≤ n → a j (n + k j) = a j n)
    (hL : ∀ j, j < J → (b ^ k j - 1) * μ j = L) (hP : ∀ j, j < J → k j ∣ P) :
    (b ^ P - 1) * sumJ (fun j => hor b (fun t => a j (N + t)) (k j) * μ j) J
      = L * hor b (fun t => sumJ (fun j => a j (N + t)) J) P := by
  have key := family b L k (fun _ => 1) (fun j n => a j (N + n)) μ P J
    (fun j hj n hn => by
      rw [Int.one_mul, show N + (n + k j) = (N + n) + k j by omega]; exact hper j hj (N + n) (by omega))
    hL
  rw [sumJ_congr (fun j => hor b (fun t => a j (N + (P + t))) (k j) * μ j)
      (fun j => hor b (fun t => a j (N + t)) (k j) * μ j) J (fun j hj => by
        obtain ⟨c, hc⟩ := hP j hj
        rw [hor_congr b _ (fun t => a j (N + t)) (k j) (fun t ht _ => by
          rw [show N + (P + t) = (N + t) + c * k j by rw [hc, Nat.mul_comm]; omega]
          exact periodic_mul (a j) (k j) (hper j hj) c (N + t) (by omega))])] at key
  rw [Int.sub_mul, Int.one_mul, key]
  omega

theorem hor_bounds (b : Int) (hb : 1 ≤ b) (d : Nat → Int) :
    ∀ P, (∀ t, 1 ≤ t → t ≤ P → 0 ≤ d t ∧ d t ≤ b - 1) → 0 ≤ hor b d P ∧ hor b d P ≤ b ^ P - 1
  | 0, _ => by show (0 : Int) ≤ 0 ∧ (0 : Int) ≤ b ^ 0 - 1; rw [Int.pow_zero]; omega
  | P + 1, h => by
    obtain ⟨h0, h1⟩ := hor_bounds b hb d P (fun t a c => h t a (by omega))
    have hd := h (P + 1) (by omega) (Nat.le_refl _)
    show 0 ≤ b * hor b d P + d (P + 1) ∧ b * hor b d P + d (P + 1) ≤ b ^ (P + 1) - 1
    have m1 : 0 ≤ b * hor b d P := Int.mul_nonneg (by omega) h0
    have m2 : b * hor b d P ≤ b * (b ^ P - 1) := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    rw [Int.mul_sub, Int.mul_one, Int.mul_comm b (b ^ P)] at m2
    rw [Int.pow_succ]; omega

theorem hor_le_two (b : Int) (hb : 1 ≤ b) (d : Nat → Int) :
    ∀ P, (∀ t, 1 ≤ t → t ≤ P → 0 ≤ d t ∧ d t ≤ b - 1) → (∃ t, 1 ≤ t ∧ t ≤ P ∧ d t ≤ b - 2) →
      hor b d P ≤ b ^ P - 2
  | 0, _, ⟨t, h1, h2, _⟩ => by omega
  | P + 1, h, ⟨t, ht1, ht2, ht3⟩ => by
    obtain ⟨h0, h1⟩ := hor_bounds b hb d P (fun t a c => h t a (by omega))
    have hd := h (P + 1) (by omega) (Nat.le_refl _)
    show b * hor b d P + d (P + 1) ≤ b ^ (P + 1) - 2
    rw [Int.pow_succ]
    by_cases htP : t ≤ P
    · have ih := hor_le_two b hb d P (fun t a c => h t a (by omega)) ⟨t, ht1, htP, ht3⟩
      have m2 : b * hor b d P ≤ b * (b ^ P - 2) := Int.mul_le_mul_of_nonneg_left ih (by omega)
      rw [Int.mul_sub, Int.mul_comm b (b ^ P)] at m2
      omega
    · have m2 : b * hor b d P ≤ b * (b ^ P - 1) := Int.mul_le_mul_of_nonneg_left h1 (by omega)
      rw [Int.mul_sub, Int.mul_one, Int.mul_comm b (b ^ P)] at m2
      rw [show t = P + 1 by omega] at ht3
      omega

theorem int_pow_ge (b : Int) (hb : 1 ≤ b) : ∀ P : Nat, 1 ≤ P → b ≤ b ^ P
  | 0, h => by omega
  | P + 1, _ => by
    rw [Int.pow_succ]
    have h1 : 1 ≤ b ^ P := by
      cases P with
      | zero => rw [Int.pow_zero]; omega
      | succ P => have := int_pow_ge b hb (P + 1) (by omega); omega
    have := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ b)
    rw [Int.one_mul] at this; exact this

/-- **G2, exact criterion.** Periodic sequences, common period `P`: if the next `P` digit sums
`c (N + 1), ..., c (N + P)` lie in `[0, b - 1]` and one is at most `b - 2`, the one division returns
`V` exactly. Signed sequences are allowed; only their sums `c` are constrained. -/
theorem one_division (b L : Int) (k : Nat → Nat) (a : Nat → Nat → Int) (μ : Nat → Int) (J P N : Nat)
    (hb : 2 ≤ b) (hL0 : 0 < L) (hP1 : 1 ≤ P)
    (hper : ∀ j, j < J → ∀ n, 1 ≤ n → a j (n + k j) = a j n)
    (hL : ∀ j, j < J → (b ^ k j - 1) * μ j = L) (hP : ∀ j, j < J → k j ∣ P)
    (hdig : ∀ t, 1 ≤ t → t ≤ P → 0 ≤ sumJ (fun j => a j (N + t)) J ∧ sumJ (fun j => a j (N + t)) J ≤ b - 1)
    (hwit : ∃ t, 1 ≤ t ∧ t ≤ P ∧ sumJ (fun j => a j (N + t)) J ≤ b - 2) :
    (b ^ N * sumJ (fun j => hor b (a j) (k j) * μ j) J) / L = hor b (fun n => sumJ (fun j => a j n) J) N := by
  have hf := family b L k (fun _ => 1) a μ N J (fun j hj n hn => by rw [Int.one_mul]; exact hper j hj n hn) hL
  have ht := tail_period b L k a μ J P N hper hL hP
  have hb1 := hor_bounds b (by omega) _ P hdig
  have hb2 := hor_le_two b (by omega) _ P hdig hwit
  have hBP := int_pow_ge b (by omega) P hP1
  rw [hf]
  generalize sumJ (fun j => hor b (fun t => a j (N + t)) (k j) * μ j) J = R at ht ⊢
  generalize hor b (fun t => sumJ (fun j => a j (N + t)) J) P = V' at ht hb1 hb2
  generalize b ^ P = X at ht hb1 hb2 hBP
  apply (ediv_eq_iff L _ R hL0).mpr
  have p1 : 0 ≤ L * V' := Int.mul_nonneg (by omega) hb1.1
  have p2 : L * V' ≤ L * (X - 2) := Int.mul_le_mul_of_nonneg_left hb2 (by omega)
  constructor
  · by_cases hR : 0 ≤ R
    · exact hR
    · have q : (X - 1) * R ≤ (X - 1) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  · by_cases hR : R < L
    · exact hR
    · have q : (X - 1) * L ≤ (X - 1) * R := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.sub_mul, Int.one_mul] at q
      rw [Int.mul_sub, Int.mul_comm L X] at p2
      omega

/-! ## Divisor sums: the truncated Lambert series -/

/-- A Horner value with one nonzero digit `v` at position `t0` (among `1..M`). -/
theorem horN_single (b v t0 M : Nat) (g : Nat → Nat) (ht0 : 1 ≤ t0)
    (hg : ∀ t, 1 ≤ t → t ≤ M → t ≠ t0 → g t = 0) (hv : g t0 = v) :
    ∀ m, m ≤ M → horN b g m = if t0 ≤ m then v * b ^ (m - t0) else 0
  | 0, _ => by rw [if_neg (by omega)]; rfl
  | m + 1, hm => by
    have ih := horN_single b v t0 M g ht0 hg hv m (by omega)
    show b * horN b g m + g (m + 1) = _
    rw [ih]
    by_cases h1 : t0 ≤ m
    · rw [if_pos h1, if_pos (by omega), hg (m + 1) (by omega) hm (by omega), Nat.add_zero,
        show m + 1 - t0 = (m - t0) + 1 by omega, Nat.pow_succ]
      generalize b ^ (m - t0) = B; grind
    · by_cases h2 : t0 = m + 1
      · rw [if_neg h1, if_pos (by omega), ← h2, hv, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.mul_zero,
          Nat.zero_add]
      · rw [if_neg h1, if_neg (by omega), hg (m + 1) (by omega) hm (by omega), Nat.mul_zero]

theorem dvd_window (k N t : Nat) (hk : 1 ≤ k) (h1 : 1 ≤ t) (h2 : t ≤ k) : k ∣ N + t ↔ t = k - N % k := by
  have hN := Nat.div_add_mod N k
  have hr := Nat.mod_lt N (show 0 < k by omega)
  rw [show N + t = k * (N / k) + (N % k + t) by omega, Nat.dvd_add_right (Nat.dvd_mul_right k _)]
  constructor
  · intro ⟨c, hc⟩
    by_cases h0 : c = 0
    · subst h0; omega
    by_cases h1 : c = 1
    · subst h1; omega
    have := Nat.mul_le_mul_left k (show 2 ≤ c by omega); omega
  · intro h; exact ⟨1, by omega⟩

/-- `Q` of the divisor sequence `f(k) [k ∣ n]` is `f(k)`. -/
theorem lambert_Q (b k v : Nat) (hk : 1 ≤ k) : horN b (fun n => if k ∣ n then v else 0) k = v := by
  rw [horN_single b v k k _ hk (fun t h1 h2 h3 => by
      rw [if_neg (fun hd => h3 (Nat.le_antisymm h2 (Nat.le_of_dvd (by omega) hd)))]) (by rw [if_pos (Nat.dvd_refl k)]) k
      (Nat.le_refl _), if_pos (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, Nat.mul_one]

/-- `QN` of the divisor sequence `f(k) [k ∣ n]` is `f(k) * b^(N mod k)`. -/
theorem lambert_QN (b k v N : Nat) (hk : 1 ≤ k) :
    horN b (fun t => if k ∣ N + t then v else 0) k = v * b ^ (N % k) := by
  have hr := Nat.mod_lt N (show 0 < k by omega)
  rw [horN_single b v (k - N % k) k _ (by omega) (fun t h1 h2 h3 => by
      rw [if_neg (fun hd => h3 ((dvd_window k N t hk h1 h2).mp hd))])
      (by rw [if_pos ((dvd_window k N _ hk (by omega) (by omega)).mpr rfl)]) k (Nat.le_refl _),
    if_pos (by omega), show k - (k - N % k) = N % k by omega]

/-- **G2, divisor-sum corollary (truncated Lambert series).** With `a_k(n) = f(k) [k ∣ n]` for
`k = 1..K` and `b^k - 1 ∣ L`: `b^N * A = L * V + R`, `A = Σ f(k) (L / (b^k - 1))`,
`R = Σ f(k) b^(N mod k) (L / (b^k - 1))`, `V` the base-`b` reading of `c(n) = Σ_{k ∣ n, k ≤ K} f(k)`. -/
theorem lambert (b K N L : Nat) (f : Nat → Nat) (hb : 1 ≤ b) (hL : ∀ j, j < K → b ^ (j + 1) - 1 ∣ L) :
    b ^ N * sumN (fun j => f (j + 1) * (L / (b ^ (j + 1) - 1))) K
      = L * horN b (fun n => sumN (fun j => if (j + 1) ∣ n then f (j + 1) else 0) K) N
        + sumN (fun j => f (j + 1) * b ^ (N % (j + 1)) * (L / (b ^ (j + 1) - 1))) K := by
  have key := familyN b L N (fun j => j + 1) (fun j n => if (j + 1) ∣ n then f (j + 1) else 0) K hb
    (fun j _ n _ => by
      show (if (j + 1) ∣ n + (j + 1) then f (j + 1) else 0) = if (j + 1) ∣ n then f (j + 1) else 0
      have e : (j + 1) ∣ n + (j + 1) ↔ (j + 1) ∣ n := by
        rw [Nat.add_comm n (j + 1)]; exact Nat.dvd_add_right (Nat.dvd_refl _)
      by_cases h : (j + 1) ∣ n
      · rw [if_pos (e.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (e.mp h')), if_neg h]) hL
  have hQ : sumN (fun j => horN b (fun n => if (j + 1) ∣ n then f (j + 1) else 0) (j + 1) * (L / (b ^ (j + 1) - 1))) K
      = sumN (fun j => f (j + 1) * (L / (b ^ (j + 1) - 1))) K :=
    sumN_congr _ _ K (fun j _ => by rw [lambert_Q b (j + 1) _ (by omega)])
  have hQN : sumN (fun j => horN b (fun t => if (j + 1) ∣ N + t then f (j + 1) else 0) (j + 1) * (L / (b ^ (j + 1) - 1))) K
      = sumN (fun j => f (j + 1) * b ^ (N % (j + 1)) * (L / (b ^ (j + 1) - 1))) K :=
    sumN_congr _ _ K (fun j _ => by rw [lambert_QN b (j + 1) _ N (by omega)])
  rw [hQ, hQN] at key
  exact key

/-- **G2, divisor sums read off exactly.** If `b ≥ 2`, `L ≥ 1`, `Σ_{k ≤ K} f(k) ≤ b - 1` and some
`k0 ≥ 2` has `f(k0) ≥ 1`, then for every `N` the one division returns `V`, and its base-`b` digits
are the divisor sums `c(n)`. (`f = [k = 1] (b - 1)` alone is the all-`(b-1)` case: use `offset_div`.) -/
theorem lambert_exact (b K N L : Nat) (f : Nat → Nat) (hb : 2 ≤ b) (hL0 : 0 < L)
    (hL : ∀ j, j < K → b ^ (j + 1) - 1 ∣ L) (hf : sumN (fun j => f (j + 1)) K ≤ b - 1)
    (k0 : Nat) (hk0 : 1 ≤ k0) (hk0K : k0 < K) (hfk0 : 1 ≤ f (k0 + 1)) :
    (b ^ N * sumN (fun j => f (j + 1) * (L / (b ^ (j + 1) - 1))) K) / L
        = horN b (fun n => sumN (fun j => if (j + 1) ∣ n then f (j + 1) else 0) K) N ∧
    ∀ n, 1 ≤ n → n ≤ N →
      horN b (fun n => sumN (fun j => if (j + 1) ∣ n then f (j + 1) else 0) K) N / b ^ (N - n) % b
        = sumN (fun j => if (j + 1) ∣ n then f (j + 1) else 0) K := by
  -- each term: (b - 1) * b^(N mod k) * (L / (b^k - 1)) ≤ L, strictly for k ≥ 2
  have term : ∀ j, j < K → (b - 1) * (b ^ (N % (j + 1)) * (L / (b ^ (j + 1) - 1))) ≤ L ∧
      (1 ≤ j → (b - 1) * (b ^ (N % (j + 1)) * (L / (b ^ (j + 1) - 1))) < L) := by
    intro j hj
    have hd := Nat.mul_div_cancel' (hL j hj)
    have hr : N % (j + 1) ≤ j := by have := Nat.mod_lt N (show 0 < j + 1 by omega); omega
    have hp : b ^ (N % (j + 1)) ≤ b ^ j := Nat.pow_le_pow_right (by omega) hr
    have hbj : 1 ≤ b ^ j := pow_ge_one b (by omega) j
    have e : (b - 1) * b ^ j + b ^ j = b ^ (j + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (b ^ j) b, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have m1 : (b - 1) * b ^ (N % (j + 1)) ≤ b ^ (j + 1) - 1 := by
      have := Nat.mul_le_mul_left (b - 1) hp; omega
    have hq : 0 < L / (b ^ (j + 1) - 1) := by
      rcases Nat.eq_zero_or_pos (L / (b ^ (j + 1) - 1)) with h0 | h0
      · rw [h0, Nat.mul_zero] at hd; omega
      · exact h0
    rw [← Nat.mul_assoc]
    constructor
    · have := Nat.mul_le_mul_right (L / (b ^ (j + 1) - 1)) m1; omega
    · intro hj1
      have hb2 : b ≤ b ^ j := by
        have := Nat.pow_le_pow_right (show b > 0 by omega) hj1; rwa [Nat.pow_one] at this
      have m2 : (b - 1) * b ^ (N % (j + 1)) < b ^ (j + 1) - 1 := by
        have := Nat.mul_le_mul_left (b - 1) hp; omega
      have := Nat.mul_lt_mul_of_pos_right m2 hq; omega
  -- summing: (b - 1) * R < (b - 1) * L
  have sum_le : ∀ J, J ≤ K → (b - 1) * sumN (fun j => f (j + 1) * b ^ (N % (j + 1)) * (L / (b ^ (j + 1) - 1))) J
      + (if k0 < J then 1 else 0) ≤ L * sumN (fun j => f (j + 1)) J := by
    intro J
    induction J with
    | zero => intro _; show (b - 1) * 0 + (if k0 < 0 then 1 else 0) ≤ L * 0; rw [if_neg (by omega)]; omega
    | succ J ih =>
      intro hJ
      have ih' := ih (by omega)
      obtain ⟨t1, t2⟩ := term J (by omega)
      show (b - 1) * (sumN _ J + f (J + 1) * b ^ (N % (J + 1)) * (L / (b ^ (J + 1) - 1)))
        + (if k0 < J + 1 then 1 else 0) ≤ L * (sumN (fun j => f (j + 1)) J + f (J + 1))
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc (f (J + 1)), Nat.mul_left_comm (b - 1) (f (J + 1))]
      generalize hX : (b - 1) * (b ^ (N % (J + 1)) * (L / (b ^ (J + 1) - 1))) = X at t1 t2 ⊢
      have m1 : f (J + 1) * X ≤ f (J + 1) * L := Nat.mul_le_mul_left _ t1
      rw [Nat.mul_comm L (f (J + 1))]
      by_cases hJ0 : k0 = J
      · subst hJ0
        have m2 : f (k0 + 1) * X + 1 ≤ f (k0 + 1) * L := by
          have h3 := t2 hk0
          have : f (k0 + 1) * X + f (k0 + 1) ≤ f (k0 + 1) * L := by
            have := Nat.mul_le_mul_left (f (k0 + 1)) (show X + 1 ≤ L by omega); rw [Nat.mul_add, Nat.mul_one] at this; exact this
          omega
        rw [if_neg (by omega)] at ih'; rw [if_pos (by omega)]; omega
      · by_cases hlt : k0 < J
        · rw [if_pos hlt] at ih'; rw [if_pos (by omega)]; omega
        · rw [if_neg hlt] at ih'; rw [if_neg (by omega)]; omega
  have hsum := sum_le K (Nat.le_refl _)
  rw [if_pos hk0K] at hsum
  have hRL : sumN (fun j => f (j + 1) * b ^ (N % (j + 1)) * (L / (b ^ (j + 1) - 1))) K < L := by
    generalize sumN (fun j => f (j + 1) * b ^ (N % (j + 1)) * (L / (b ^ (j + 1) - 1))) K = R at hsum
    have m : L * sumN (fun j => f (j + 1)) K ≤ L * (b - 1) := Nat.mul_le_mul_left L hf
    by_cases h : R < L
    · exact h
    · have := Nat.mul_le_mul_left (b - 1) (show L ≤ R by omega); rw [Nat.mul_comm L (b - 1)] at m; omega
  -- digits: c(n) ≤ Σ f ≤ b - 1 < b
  have hc : ∀ n, sumN (fun j => if (j + 1) ∣ n then f (j + 1) else 0) K ≤ sumN (fun j => f (j + 1)) K := by
    intro n
    have : ∀ J, sumN (fun j => if (j + 1) ∣ n then f (j + 1) else 0) J ≤ sumN (fun j => f (j + 1)) J := by
      intro J
      induction J with
      | zero => exact Nat.le_refl 0
      | succ J ih =>
        show sumN _ J + (if (J + 1) ∣ n then f (J + 1) else 0) ≤ sumN _ J + f (J + 1)
        by_cases h : (J + 1) ∣ n
        · rw [if_pos h]; omega
        · rw [if_neg h]; omega
    exact this K
  rw [lambert b K N L f (by omega) hL]
  refine ⟨(div_eq_iffN L _ _ hL0).mpr hRL, fun n h1 h2 => digitN b _ N n (fun i _ _ => ?_) h1 h2⟩
  have := hc i; omega

end ArithLib
