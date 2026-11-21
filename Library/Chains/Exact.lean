module

public import Init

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


/-! Prover A (c7). Determinant core below copied from interrogator_hot/lean/det_lib.lean (238 lines), then
    extra determinant facts, subresultant matrices, L1, L2, the chain relation and the main theorem. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! Probe (c7 interrogator): how hard is the alternating property of a Laplace determinant in core Lean?
Matrices are functions `Nat → Nat → Int` with an explicit size; the determinant expands along column 0. -/

def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

def minor (M : Nat → Nat → Int) (k : Nat) : Nat → Nat → Int :=
  fun i j => M (if i < k then i else i + 1) (j + 1)

def det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M => sumTo (n + 1) fun k => (-1) ^ k * M k 0 * det n (minor M k)

/-- the index permutation exchanging `i` and `i + 1` -/
def sw (i r : Nat) : Nat := if r = i then i + 1 else if r = i + 1 then i else r

def swapRows (M : Nat → Nat → Int) (i : Nat) : Nat → Nat → Int := fun r c => M (sw i r) c

theorem sumTo_congr (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k = g k) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem sumTo_neg (n : Nat) (f : Nat → Int) : sumTo n (fun k => - f k) = - sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo]; rw [ih]; omega

/-- a sum is invariant under exchanging two adjacent terms -/
theorem sumTo_sw (n i : Nat) (hi : i + 1 < n) (f : Nat → Int) :
    sumTo n (fun k => f (sw i k)) = sumTo n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i + 2 < n + 1
    · simp only [sumTo]
      rw [ih (by omega)]
      have : sw i n = n := by unfold sw; split <;> (try split) <;> omega
      rw [this]
    · -- i + 1 = n: the last two terms are exchanged
      have hn : n = i + 1 := by omega
      subst hn
      simp only [sumTo]
      have h1 : sumTo i (fun k => f (sw i k)) = sumTo i f :=
        sumTo_congr i _ _ (fun k hk => by
          have : sw i k = k := by unfold sw; split <;> (try split) <;> omega
          rw [this])
      have h2 : sw i i = i + 1 := by unfold sw; simp
      have h3 : sw i (i + 1) = i := by unfold sw; simp
      rw [h1, h2, h3]; omega

theorem minor_swap_lt (M : Nat → Nat → Int) (i k : Nat) (hk : k < i) :
    minor (swapRows M i) k = swapRows (minor M k) (i - 1) := by
  funext r c
  simp only [minor, swapRows, sw]
  congr 1
  split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem minor_swap_gt (M : Nat → Nat → Int) (i k : Nat) (hk : i + 1 < k) :
    minor (swapRows M i) k = swapRows (minor M k) i := by
  funext r c
  simp only [minor, swapRows, sw]
  congr 1
  split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem minor_swap_i (M : Nat → Nat → Int) (i : Nat) :
    minor (swapRows M i) i = minor M (i + 1) := by
  funext r c
  simp only [minor, swapRows, sw]
  congr 1
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem minor_swap_i1 (M : Nat → Nat → Int) (i : Nat) :
    minor (swapRows M i) (i + 1) = minor M i := by
  funext r c
  simp only [minor, swapRows, sw]
  congr 1
  split <;> split <;> (try split) <;> (try split) <;> omega

/-- Alternating property for adjacent rows: exchanging rows `i` and `i + 1` negates the determinant. -/
theorem det_swap : ∀ (n : Nat) (M : Nat → Nat → Int) (i : Nat), i + 1 < n →
    det n (swapRows M i) = - det n M := by
  intro n
  induction n with
  | zero => intro M i h; omega
  | succ n ih =>
    intro M i hi
    simp only [det]
    -- termwise: term'(k) = - term(sw i k)
    have key : ∀ k, k < n + 1 →
        (-1) ^ k * swapRows M i k 0 * det n (minor (swapRows M i) k)
          = - ((-1) ^ (sw i k) * M (sw i k) 0 * det n (minor M (sw i k))) := by
      intro k hk
      by_cases h1 : k < i
      · have hs : sw i k = k := by unfold sw; split <;> (try split) <;> omega
        rw [minor_swap_lt M i k h1, ih _ _ (by omega), hs]
        simp only [swapRows, hs]
        rw [Int.mul_neg, Int.neg_mul_eq_mul_neg]
      · by_cases h2 : i + 1 < k
        · have hs : sw i k = k := by unfold sw; split <;> (try split) <;> omega
          rw [minor_swap_gt M i k h2, ih _ _ (by omega), hs]
          simp only [swapRows, hs]
          simp [Int.mul_neg]
        · by_cases h3 : k = i
          · subst h3
            have hs : sw k k = k + 1 := by unfold sw; simp
            rw [minor_swap_i, hs]
            simp only [swapRows, hs, Int.pow_succ]
            simp [Int.mul_neg, Int.neg_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
          · have h4 : k = i + 1 := by omega
            subst h4
            have hs : sw i (i + 1) = i := by unfold sw; simp
            rw [minor_swap_i1, hs]
            simp only [swapRows, hs, Int.pow_succ]
            simp [Int.mul_neg, Int.neg_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    rw [sumTo_congr (n + 1) _ _ key, sumTo_neg]
    congr 1
    exact sumTo_sw (n + 1) i hi (fun k => (-1) ^ k * M k 0 * det n (minor M k))

/-! Part 2: linearity in a row, equal rows, row addition, first-column block rule. -/

def updRow (M : Nat → Nat → Int) (p : Nat) (v : Nat → Int) : Nat → Nat → Int :=
  fun r c => if r = p then v c else M r c

theorem sumTo_add (n : Nat) (f g : Nat → Int) :
    sumTo n (fun k => f k + g k) = sumTo n f + sumTo n g := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo]; rw [ih]; omega

theorem sumTo_mul (n : Nat) (a : Int) (f : Nat → Int) :
    sumTo n (fun k => a * f k) = a * sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo]; rw [ih, Int.mul_add]

theorem minor_upd_eq (M : Nat → Nat → Int) (p : Nat) (v : Nat → Int) :
    minor (updRow M p v) p = minor M p := by
  funext r c; simp only [minor, updRow]; split <;> split <;> omega

theorem minor_upd_lt (M : Nat → Nat → Int) (p k : Nat) (v : Nat → Int) (h : k < p) :
    minor (updRow M p v) k = updRow (minor M k) (p - 1) (fun c => v (c + 1)) := by
  funext r c; simp only [minor, updRow]
  split <;> split <;> (try split) <;> (try split) <;> (first | omega | rfl | (congr 1; omega))

theorem minor_upd_gt (M : Nat → Nat → Int) (p k : Nat) (v : Nat → Int) (h : p < k) :
    minor (updRow M p v) k = updRow (minor M k) p (fun c => v (c + 1)) := by
  funext r c; simp only [minor, updRow]
  split <;> split <;> (try split) <;> (try split) <;> (first | omega | rfl | (congr 1; omega))

/-- the determinant is linear in row `p` -/
theorem det_linear : ∀ (n : Nat) (M : Nat → Nat → Int) (p : Nat) (a : Int) (u v : Nat → Int), p < n →
    det n (updRow M p (fun c => a * u c + v c)) = a * det n (updRow M p u) + det n (updRow M p v) := by
  intro n
  induction n with
  | zero => intro M p a u v h; omega
  | succ n ih =>
    intro M p a u v hp
    simp only [det]
    rw [← sumTo_mul, ← sumTo_add]
    apply sumTo_congr
    intro k hk
    by_cases h1 : k = p
    · subst h1
      simp only [minor_upd_eq, updRow, if_pos rfl, if_true]
      grind
    · by_cases h2 : k < p
      · rw [minor_upd_lt _ _ _ _ h2, minor_upd_lt _ _ _ _ h2, minor_upd_lt _ _ _ _ h2,
            ih _ _ _ _ _ (by omega)]
        simp only [updRow, if_neg h1]
        simp only [Int.mul_add, Int.mul_left_comm]
      · have h3 : p < k := by omega
        rw [minor_upd_gt _ _ _ _ h3, minor_upd_gt _ _ _ _ h3, minor_upd_gt _ _ _ _ h3,
            ih _ _ _ _ _ (by omega)]
        simp only [updRow, if_neg h1]
        simp only [Int.mul_add, Int.mul_left_comm]

/-- two equal rows give determinant zero -/
theorem det_eq_rows : ∀ (j : Nat) (n : Nat) (M : Nat → Nat → Int) (i : Nat), i < j → j < n →
    (∀ c, M i c = M j c) → det n M = 0 := by
  intro j
  induction j with
  | zero => intro n M i h; omega
  | succ j ih =>
    intro n M i hij hj heq
    by_cases hadj : i = j
    · subst hadj
      have hs : swapRows M i = M := by
        funext r c; simp only [swapRows, sw]
        split
        · subst_vars; exact (heq c).symm
        · split
          · subst_vars; exact heq c
          · rfl
      have := det_swap n M i hj
      rw [hs] at this; omega
    · -- move row j + 1 down to j: rows i and j of the swapped matrix are equal
      have h := ih n (swapRows M j) i (by omega) (by omega) (by
        intro c; simp [swapRows, sw, show i ≠ j by omega, show i ≠ j + 1 by omega]; exact heq c)
      have := det_swap n M j hj
      omega

/-- adding a multiple of row `i` to row `j` leaves the determinant unchanged -/
theorem det_row_add (n : Nat) (M : Nat → Nat → Int) (i j : Nat) (a : Int) (hij : i ≠ j)
    (hi : i < n) (hj : j < n) :
    det n (updRow M j (fun c => a * M i c + M j c)) = det n M := by
  rw [det_linear n M j a (fun c => M i c) (fun c => M j c) hj]
  have hz : det n (updRow M j (fun c => M i c)) = 0 := by
    by_cases h : i < j
    · exact det_eq_rows j n _ i h hj (by intro c; simp [updRow, if_neg hij])
    · exact det_eq_rows i n _ j (by omega) hi (by intro c; simp [updRow, if_neg hij])
  have hM : updRow M j (fun c => M j c) = M := by
    funext r c; simp only [updRow]; split <;> subst_vars <;> rfl
  rw [hz, hM]; omega

/-- first-column block rule: if column 0 vanishes below row 0, det = M 0 0 * det of the minor -/
theorem det_first_col (n : Nat) (M : Nat → Nat → Int) (h : ∀ k, 1 ≤ k → M k 0 = 0) :
    det (n + 1) M = M 0 0 * det n (minor M 0) := by
  simp only [det]
  have : ∀ m, m ≤ n + 1 → 1 ≤ m →
      sumTo m (fun k => (-1) ^ k * M k 0 * det n (minor M k)) = M 0 0 * det n (minor M 0) := by
    intro m hm h1
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [sumTo]
      · simp only [sumTo]; rw [ih (by omega) (by omega), h m (by omega)]; simp
  exact this (n + 1) (Nat.le_refl _) (by omega)


/-! Part 3 (prover A): extra determinant facts. -/

theorem det_congr : ∀ (n : Nat) (M M' : Nat → Nat → Int),
    (∀ r c, r < n → c < n → M r c = M' r c) → det n M = det n M' := by
  intro n
  induction n with
  | zero => intro M M' _; rfl
  | succ n ih =>
    intro M M' h
    simp only [det]
    apply sumTo_congr
    intro k hk
    rw [h k 0 hk (by omega), ih (minor M k) (minor M' k) (by
      intro r c hr hc
      simp only [minor]
      apply h
      · split <;> omega
      · omega)]

theorem sumTo_zero (m : Nat) (f : Nat → Int) (h : ∀ k, k < m → f k = 0) : sumTo m f = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumTo]; rw [ih (fun k hk => h k (by omega)), h m (by omega)]; rfl

theorem sumTo_single (m p : Nat) (f : Nat → Int) (hp : p < m) (h : ∀ k, k < m → k ≠ p → f k = 0) :
    sumTo m f = f p := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [sumTo]
    by_cases hpm : p < m
    · rw [ih hpm (fun k hk hkp => h k (by omega) hkp), h m (by omega) (by omega)]; omega
    · have : p = m := by omega
      subst this
      rw [sumTo_zero p f (fun k hk => h k (by omega) (by omega))]; omega

/-- a first column with one nonzero entry, at any row `p` -/
theorem det_col_single (n p : Nat) (M : Nat → Nat → Int) (hp : p < n + 1)
    (h : ∀ r, r < n + 1 → r ≠ p → M r 0 = 0) :
    det (n + 1) M = (-1) ^ p * M p 0 * det n (minor M p) := by
  simp only [det]
  exact sumTo_single (n + 1) p _ hp (fun k hk hkp => by rw [h k hk hkp]; simp)

theorem det_upd_copy (n : Nat) (M : Nat → Nat → Int) (p i : Nat) (hip : i ≠ p) (hi : i < n)
    (hp : p < n) : det n (updRow M p (fun c => M i c)) = 0 := by
  by_cases h : i < p
  · exact det_eq_rows p n _ i h hp (by intro c; simp [updRow, if_neg hip])
  · exact det_eq_rows i n _ p (by omega) hi (by intro c; simp [updRow, if_neg hip])

theorem det_upd_self (M : Nat → Nat → Int) (p : Nat) :
    updRow M p (fun c => M p c) = M := by
  funext r c; simp only [updRow]; split <;> subst_vars <;> rfl

/-- replacing row `p` by `a` times itself plus a combination of two other rows scales by `a` -/
theorem det_comb (n : Nat) (M : Nat → Nat → Int) (p i j : Nat) (a x y : Int)
    (hip : i ≠ p) (hjp : j ≠ p) (hp : p < n) (hi : i < n) (hj : j < n) :
    det n (updRow M p (fun c => a * M p c + (x * M i c + (y * M j c + 0)))) = a * det n M := by
  rw [det_linear n M p a (fun c => M p c) _ hp, det_upd_self,
    det_linear n M p x (fun c => M i c) _ hp, det_upd_copy n M p i hip hi hp,
    det_linear n M p y (fun c => M j c) _ hp, det_upd_copy n M p j hjp hj hp]
  have hz : det n (updRow M p (fun _ => (0 : Int))) = 0 := by
    have e := det_linear n M p (-1) (fun c => M i c) (fun c => M i c) hp
    have e2 : (fun c => -1 * M i c + M i c) = (fun _ => (0 : Int)) := by funext c; omega
    rw [e2] at e
    rw [e]; omega
  rw [hz]; simp

theorem det_iter (N T : Nat) (Mt : Nat → Nat → Nat → Int) (a : Int)
    (h : ∀ t, t < T → det N (Mt (t + 1)) = a * det N (Mt t)) :
    det N (Mt T) = a ^ T * det N (Mt 0) := by
  induction T with
  | zero => simp
  | succ T ih => rw [h T (by omega), ih (fun t ht => h t (by omega)), Int.pow_succ]; grind

theorem neg_one_sq (k : Nat) : ((-1 : Int) ^ k) * ((-1) ^ k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Int.pow_succ]; grind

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

theorem pow_ne (a : Int) (h : a ≠ 0) : ∀ t : Nat, a ^ t ≠ 0 := by
  intro t
  induction t with
  | zero => simp
  | succ t ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih h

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

/-! Part 7: the given chain is the subresultant chain. -/

theorem chain_id (S : Nat → List Int) (K : Nat) (h : NChain S K) : ∀ k t, 1 ≤ t → t ≤ k →
    t ≤ K + 1 → ∀ i, (S t).getD i 0
      = Cv false (t - 1) (fun j => (S 0).getD j 0) (fun j => (S 1).getD j 0) i := by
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
          rw [h.first (by omega) i, Cv_one]; rfl
        · obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
          have hs1 : (fun j => (S (s + 1)).getD j 0)
              = Cv false s (fun j => (S 0).getD j 0) (fun j => (S 1).getD j 0) := by
            funext x; exact ih (s + 1) (by omega) (by omega) (by omega) x
          have hs2 : (fun j => (S (s + 2)).getD j 0)
              = Cv false (s + 1) (fun j => (S 0).getD j 0) (fun j => (S 1).getD j 0) := by
            funext x; exact ih (s + 2) (by omega) (by omega) (by omega) x
          have hlc : ∀ t', t' ≤ s →
              Cv false t' (fun j => (S 0).getD j 0) (fun j => (S 1).getD j 0) 0 ≠ 0 := by
            intro t' ht'
            have e0 := ih (t' + 1) (by omega) (by omega) (by omega) 0
            simp only [Nat.add_sub_cancel] at e0
            rw [← e0]
            exact h.lc_ne (t' + 1) (by omega)
          have hst := h.step (s + 1) (by omega) (by omega) i
          have hq : QtL (S (s + 1)) (S (s + 1 + 1)) i
              = Q (fun j => (S (s + 1)).getD j 0) (fun j => (S (s + 2)).getD j 0) i := rfl
          rw [hq, hs1, hs2, Rel s false _ _ hlc i] at hst
          have h0 : (S (s + 1)).getD 0 0
              = Cv false s (fun j => (S 0).getD j 0) (fun j => (S 1).getD j 0) 0 :=
            ih (s + 1) (by omega) (by omega) (by omega) 0
          have hne : ((S (s + 1)).getD 0 0) ^ 2 ≠ 0 := pow_ne _ (h.lc_ne (s + 1) (by omega)) 2
          rw [← h0] at hst
          exact Int.eq_of_mul_eq_mul_left hne hst

theorem nchain_exact (S : Nat → List Int) (K : Nat) (h : NChain S K)
    (k : Nat) (hk : 1 ≤ k) (hK : k + 1 ≤ K + 1) (i : Nat) :
    ((S k).getD 0 0) ^ 2 ∣ QtL (S k) (S (k + 1)) i := by
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  have ci := chain_id S K h (K + 1)
  have hs1 : (fun j => (S (s + 1)).getD j 0)
      = Cv false s (fun j => (S 0).getD j 0) (fun j => (S 1).getD j 0) := by
    funext x; exact ci (s + 1) (by omega) (by omega) (by omega) x
  have hs2 : (fun j => (S (s + 1 + 1)).getD j 0)
      = Cv false (s + 1) (fun j => (S 0).getD j 0) (fun j => (S 1).getD j 0) := by
    funext x; exact ci (s + 1 + 1) (by omega) (by omega) (by omega) x
  have hlc : ∀ t', t' ≤ s →
      Cv false t' (fun j => (S 0).getD j 0) (fun j => (S 1).getD j 0) 0 ≠ 0 := by
    intro t' ht'
    have e0 := ci (t' + 1) (by omega) (by omega) (by omega) 0
    simp only [Nat.add_sub_cancel] at e0
    rw [← e0]
    exact h.lc_ne (t' + 1) (by omega)
  have hq : QtL (S (s + 1)) (S (s + 1 + 1)) i
      = Q (fun j => (S (s + 1)).getD j 0) (fun j => (S (s + 1 + 1)).getD j 0) i := rfl
  have h0 : (S (s + 1)).getD 0 0
      = Cv false s (fun j => (S 0).getD j 0) (fun j => (S 1).getD j 0) 0 :=
    ci (s + 1) (by omega) (by omega) (by omega) 0
  rw [hq, hs1, hs2, Rel s false _ _ hlc i, ← h0]
  exact ⟨_, rfl⟩
