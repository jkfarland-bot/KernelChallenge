module

public import Init

@[expose] public section

/-!
# SubresLib.Det: integer determinants in core Lean (no Mathlib)

A matrix is a function `M : Nat → Nat → Int` read on an explicit size `n` (rows and columns
`0 .. n-1`); `det n M` is the Laplace expansion along column 0. A list interface `detL` on
`List (List Int)` is at the end. Main facts:
* alternating: `det_swap` (adjacent rows), `det_eq_rows` (two equal rows give 0);
* multilinear in a row: `det_linear`, `det_scale_row`, `det_zero_row`, `det_row_add`, `det_comb`;
* expansion: `det_col_single` (a column 0 with one nonzero entry), `det_first_col`,
  `det_row0` (expansion along row 0);
* `det_transpose`, `det_upper` and `det_lower` (triangular: product of the diagonal), `det_one`;
* `det_cycP` (moving a row up by `d` places gives the sign `(-1)^d`);
* `det_congr` (only the entries inside the `n x n` block matter).
* general row swaps `det_swapRowsIJ` and the column versions (`det_swap_col`, `det_swapColsIJ`,
  `det_eq_cols`, `det_linear_col`, `det_col_add`, `det_scale_col`, `det_zero_col`).
Multiplicativity `det_mul` is in `Mult.lean`.
The first part (to `neg_one_sq`) is the c7 determinant core (interrogator_hot det_lib.lean plus
prover A's additions), unchanged except for the namespace.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubresLib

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

/-! Part 4 (lib1): splitting and exchanging finite sums, expansion along row 0, transpose. -/

theorem sumTo_first (n : Nat) (f : Nat → Int) :
    sumTo (n + 1) f = f 0 + sumTo n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, sumTo]; omega

theorem sumTo_comm (n m : Nat) (f : Nat → Nat → Int) :
    sumTo n (fun k => sumTo m (fun j => f k j)) = sumTo m (fun j => sumTo n (fun k => f k j)) := by
  induction n with
  | zero => simp only [sumTo]; exact (sumTo_zero m _ (fun _ _ => rfl)).symm
  | succ n ih => simp only [sumTo]; rw [ih, sumTo_add]

/-- remove row 0 and column `j` -/
def minorC (M : Nat → Nat → Int) (j : Nat) : Nat → Nat → Int :=
  fun r c => M (r + 1) (if c < j then c else c + 1)

theorem minorC_minor (M : Nat → Nat → Int) (k j : Nat) :
    minorC (minor M (k + 1)) j = minor (minorC M (j + 1)) k := by
  funext r c
  simp only [minorC, minor]
  congr 1
  · split <;> split <;> omega
  · split <;> split <;> omega

/-- expansion along row 0 -/
theorem det_row0 : ∀ (n : Nat) (M : Nat → Nat → Int),
    det (n + 1) M = sumTo (n + 1) (fun j => (-1) ^ j * M 0 j * det n (minorC M j)) := by
  intro n
  induction n with
  | zero => intro M; simp [det, sumTo, minorC]
  | succ n ih =>
    intro M
    rw [det, sumTo_first]
    conv => rhs; rw [sumTo_first]
    have h0 : minor M 0 = minorC M 0 := by
      funext r c; simp [minor, minorC]
    rw [h0]
    congr 1
    have e1 : ∀ k, (-1) ^ (k + 1) * M (k + 1) 0 * det (n + 1) (minor M (k + 1))
        = sumTo (n + 1) (fun j => (-1) ^ (k + 1) * M (k + 1) 0 *
            ((-1) ^ j * M 0 (j + 1) * det n (minor (minorC M (j + 1)) k))) := by
      intro k
      rw [ih, ← sumTo_mul]
      apply sumTo_congr
      intro j hj
      rw [minorC_minor]
      simp only [minor, show ¬ (0 < k + 1) = False by simp]
      simp
    have e2 : ∀ j, (-1) ^ (j + 1) * M 0 (j + 1) * det (n + 1) (minorC M (j + 1))
        = sumTo (n + 1) (fun k => (-1) ^ (j + 1) * M 0 (j + 1) *
            ((-1) ^ k * M (k + 1) 0 * det n (minor (minorC M (j + 1)) k))) := by
      intro j
      rw [det, ← sumTo_mul]
      apply sumTo_congr
      intro k hk
      simp [minorC]
    rw [sumTo_congr _ _ _ (fun k _ => e1 k), sumTo_congr _ _ _ (fun j _ => e2 j), sumTo_comm]
    apply sumTo_congr; intro j _; apply sumTo_congr; intro k _
    rw [Int.pow_succ, Int.pow_succ]
    grind

def tr (M : Nat → Nat → Int) : Nat → Nat → Int := fun r c => M c r

theorem minor_tr (M : Nat → Nat → Int) (k : Nat) : minor (tr M) k = tr (minorC M k) := by
  funext r c; simp [minor, tr, minorC]

/-- the determinant of the transpose -/
theorem det_transpose : ∀ (n : Nat) (M : Nat → Nat → Int), det n (tr M) = det n M := by
  intro n
  induction n with
  | zero => intro M; rfl
  | succ n ih =>
    intro M
    rw [det_row0 n M, det]
    apply sumTo_congr
    intro k _
    rw [minor_tr, ih]
    rfl

/-! Part 5 (lib1): triangular matrices, scaling and zero rows. -/

def prodTo : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, f => prodTo n f * f n

theorem prodTo_first (n : Nat) (f : Nat → Int) :
    prodTo (n + 1) f = f 0 * prodTo n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [prodTo]
  | succ n ih => rw [prodTo, ih, prodTo]; grind

/-- upper triangular (zero below the diagonal): the determinant is the product of the diagonal -/
theorem det_upper : ∀ (n : Nat) (M : Nat → Nat → Int), (∀ r c, r < n → c < r → M r c = 0) →
    det n M = prodTo n (fun i => M i i) := by
  intro n
  induction n with
  | zero => intro M _; rfl
  | succ n ih =>
    intro M h
    rw [det_col_single n 0 M (by omega) (fun r hr hr0 => h r 0 hr (by omega)), prodTo_first,
      ih (minor M 0) (fun r c hr hrc => by
        simp only [minor]; exact h _ _ (by split <;> omega) (by split <;> omega))]
    simp [minor]

/-- lower triangular (zero above the diagonal) -/
theorem det_lower (n : Nat) (M : Nat → Nat → Int) (h : ∀ r c, c < n → r < c → M r c = 0) :
    det n M = prodTo n (fun i => M i i) := by
  rw [← det_transpose, det_upper n (tr M) (fun r c hr hrc => h c r hr hrc)]
  rfl

theorem prodTo_congr (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k = g k) :
    prodTo n f = prodTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prodTo]; rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem prodTo_const (n : Nat) (f : Nat → Int) (x : Int) (h : ∀ k, k < n → f k = x) :
    prodTo n f = x ^ n := by
  induction n with
  | zero => simp [prodTo]
  | succ n ih => simp only [prodTo]; rw [ih (fun k hk => h k (by omega)), h n (by omega), Int.pow_succ]

theorem prodTo_one (n : Nat) : prodTo n (fun _ => 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prodTo, ih]

/-- the identity matrix -/
def idM : Nat → Nat → Int := fun r c => if r = c then 1 else 0

theorem det_one (n : Nat) : det n idM = 1 := by
  rw [det_upper n idM (fun r c _ h => by simp [idM]; omega)]
  simp [idM, prodTo_one]

theorem det_zero_row (n : Nat) (M : Nat → Nat → Int) (p : Nat) (hp : p < n) :
    det n (updRow M p (fun _ => 0)) = 0 := by
  have e := det_linear n M p (-1) (fun _ => 0) (fun _ => 0) hp
  have e2 : (fun (_ : Nat) => (-1 : Int) * 0 + 0) = (fun _ => 0) := by funext c; simp
  rw [e2] at e
  omega

/-- scaling one row scales the determinant -/
theorem det_scale_row (n : Nat) (M : Nat → Nat → Int) (p : Nat) (a : Int) (hp : p < n) :
    det n (updRow M p (fun c => a * M p c)) = a * det n M := by
  have e := det_linear n M p a (fun c => M p c) (fun _ => 0) hp
  have e2 : (fun c => a * M p c + 0) = (fun c => a * M p c) := by funext c; simp
  rw [e2, det_upd_self, det_zero_row n M p hp] at e
  omega

/-- replacing row `p` by `a` times itself plus a multiple of one other row scales by `a` -/
theorem det_comb1 (n : Nat) (M : Nat → Nat → Int) (p i : Nat) (a x : Int)
    (hip : i ≠ p) (hp : p < n) (hi : i < n) :
    det n (updRow M p (fun c => a * M p c + (x * M i c + 0))) = a * det n M := by
  rw [det_linear n M p a (fun c => M p c) _ hp, det_upd_self,
    det_linear n M p x (fun c => M i c) _ hp, det_upd_copy n M p i hip hi hp]
  have e2 : (fun (_ : Nat) => (0 : Int)) = (fun _ => 0) := rfl
  rw [det_zero_row n M p hp]; simp

theorem pow_ne (a : Int) (h : a ≠ 0) : ∀ t : Nat, a ^ t ≠ 0 := by
  intro t
  induction t with
  | zero => simp
  | succ t ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih h

/-! Part 5b (lib1): moving one row up past several others. -/

/-- move row `k` to position `p ≤ k`, shifting rows `p .. k-1` down by one -/
def cycP (p k : Nat) (M : Nat → Nat → Int) : Nat → Nat → Int :=
  fun r c => M (if r < p then r else if r = p then k else if r ≤ k then r - 1 else r) c

theorem cycP_succ (p d : Nat) (M : Nat → Nat → Int) :
    cycP p (p + d + 1) M = cycP p (p + d) (swapRows M (p + d)) := by
  funext r c
  simp only [cycP, swapRows, sw]
  congr 1
  split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> omega

/-- moving a row up by `d` places multiplies the determinant by `(-1)^d` -/
theorem det_cycP (N p : Nat) : ∀ (d : Nat) (M : Nat → Nat → Int), p + d < N →
    det N (cycP p (p + d) M) = (-1) ^ d * det N M := by
  intro d
  induction d with
  | zero =>
    intro M _
    have : cycP p (p + 0) M = M := by
      funext r c; simp only [cycP]; congr 1; split <;> (try split) <;> (try split) <;> omega
    rw [this]; simp
  | succ d ih =>
    intro M h
    rw [show p + (d + 1) = p + d + 1 by omega, cycP_succ, ih _ (by omega),
      det_swap N M (p + d) (by omega), Int.pow_succ]
    grind

/-- `((-1)^n)^(n+1) = 1`: `n (n + 1)` is even -/
theorem neg_one_pow_pow (n : Nat) : ((-1 : Int) ^ n) ^ (n + 1) = 1 := by
  have h : ∀ n : Nat, ((-1 : Int) ^ n = 1 ∧ ∃ m, n = m + m) ∨ ((-1 : Int) ^ n = -1 ∧ ∃ m, n + 1 = m + m) := by
    intro n
    induction n with
    | zero => left; exact ⟨rfl, 0, rfl⟩
    | succ n ih =>
      rcases ih with ⟨h1, m, hm⟩ | ⟨h1, m, hm⟩
      · right; refine ⟨?_, m + 1, by omega⟩; rw [Int.pow_succ, h1]; rfl
      · left; refine ⟨?_, m, hm⟩; rw [Int.pow_succ, h1]; rfl
  rcases h n with ⟨h1, m, hm⟩ | ⟨h1, m, hm⟩
  · rw [h1]; exact Int.one_pow
  · rw [h1, hm, Int.pow_add, neg_one_sq]

/-! Part 6 (lib1): the list interface. A matrix is a list of rows; missing entries read as 0. -/

def ofList (L : List (List Int)) : Nat → Nat → Int := fun r c => (L.getD r []).getD c 0

/-- determinant of a square matrix given as a list of rows (size = number of rows) -/
def detL (L : List (List Int)) : Int := det L.length (ofList L)

theorem detL_upper (L : List (List Int)) (h : ∀ r c, r < L.length → c < r → ofList L r c = 0) :
    detL L = prodTo L.length (fun i => ofList L i i) := det_upper _ _ h

theorem detL_lower (L : List (List Int)) (h : ∀ r c, c < L.length → r < c → ofList L r c = 0) :
    detL L = prodTo L.length (fun i => ofList L i i) := det_lower _ _ h

example : detL [[1, 2], [3, 4]] = -2 := by decide
example : detL [[2, 0, 1], [1, 3, 2], [1, 1, 2]] = 6 := by decide

/-! Part 7 (lib2): general row swaps and the column versions (from `det_transpose`). -/

/-- the index permutation exchanging `i` and `j` -/
def swIJ (i j r : Nat) : Nat := if r = i then j else if r = j then i else r

/-- exchange rows `i` and `j` -/
def swapRowsIJ (M : Nat → Nat → Int) (i j : Nat) : Nat → Nat → Int := fun r c => M (swIJ i j r) c

/-- exchanging any two distinct rows negates the determinant -/
theorem det_swapIJ (n : Nat) (i : Nat) : ∀ (d : Nat) (M : Nat → Nat → Int), i + 1 + d < n →
    det n (swapRowsIJ M i (i + 1 + d)) = - det n M := by
  intro d
  induction d with
  | zero =>
    intro M h
    have : swapRowsIJ M i (i + 1 + 0) = swapRows M i := by
      funext r c
      show M (swIJ i (i + 1 + 0) r) c = M (sw i r) c
      have : swIJ i (i + 1 + 0) r = sw i r := by
        unfold swIJ sw; split <;> (try split) <;> (try split) <;> (try split) <;> omega
      rw [this]
    rw [this, det_swap n M i (by omega)]
  | succ d ih =>
    intro M h
    have e : swapRowsIJ M i (i + 1 + (d + 1))
        = swapRows (swapRowsIJ (swapRows M (i + 1 + d)) i (i + 1 + d)) (i + 1 + d) := by
      funext r c
      show M _ c = M _ c
      congr 1
      unfold swIJ sw
      split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
        (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
    rw [e, det_swap n _ _ (by omega), ih _ (by omega), det_swap n M _ (by omega)]
    simp

/-- the same, with `i < j` -/
theorem det_swapRowsIJ (n i j : Nat) (M : Nat → Nat → Int) (hij : i < j) (hj : j < n) :
    det n (swapRowsIJ M i j) = - det n M := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
  exact det_swapIJ n i d M hj

def swapCols (M : Nat → Nat → Int) (i : Nat) : Nat → Nat → Int := fun r c => M r (sw i c)
def swapColsIJ (M : Nat → Nat → Int) (i j : Nat) : Nat → Nat → Int := fun r c => M r (swIJ i j c)
def updCol (M : Nat → Nat → Int) (p : Nat) (v : Nat → Int) : Nat → Nat → Int :=
  fun r c => if c = p then v r else M r c

theorem tr_updCol (M : Nat → Nat → Int) (p : Nat) (v : Nat → Int) :
    tr (updCol M p v) = updRow (tr M) p v := rfl

theorem det_swap_col (n : Nat) (M : Nat → Nat → Int) (i : Nat) (h : i + 1 < n) :
    det n (swapCols M i) = - det n M := by
  rw [← det_transpose, show tr (swapCols M i) = swapRows (tr M) i from rfl, det_swap _ _ _ h,
    det_transpose]

theorem det_swapColsIJ (n i j : Nat) (M : Nat → Nat → Int) (hij : i < j) (hj : j < n) :
    det n (swapColsIJ M i j) = - det n M := by
  rw [← det_transpose, show tr (swapColsIJ M i j) = swapRowsIJ (tr M) i j from rfl,
    det_swapRowsIJ _ _ _ _ hij hj, det_transpose]

theorem det_eq_cols (n : Nat) (M : Nat → Nat → Int) (i j : Nat) (hij : i < j) (hj : j < n)
    (h : ∀ r, M r i = M r j) : det n M = 0 := by
  rw [← det_transpose]; exact det_eq_rows j n (tr M) i hij hj h

theorem det_linear_col (n : Nat) (M : Nat → Nat → Int) (p : Nat) (a : Int) (u v : Nat → Int)
    (hp : p < n) :
    det n (updCol M p (fun r => a * u r + v r)) = a * det n (updCol M p u) + det n (updCol M p v) := by
  rw [← det_transpose, ← det_transpose (M := updCol M p u), ← det_transpose (M := updCol M p v),
    tr_updCol, tr_updCol, tr_updCol]
  exact det_linear n (tr M) p a u v hp

theorem det_col_add (n : Nat) (M : Nat → Nat → Int) (i j : Nat) (a : Int) (hij : i ≠ j)
    (hi : i < n) (hj : j < n) :
    det n (updCol M j (fun r => a * M r i + M r j)) = det n M := by
  rw [← det_transpose, tr_updCol, ← det_transpose (M := M)]
  exact det_row_add n (tr M) i j a hij hi hj

theorem det_scale_col (n : Nat) (M : Nat → Nat → Int) (p : Nat) (a : Int) (hp : p < n) :
    det n (updCol M p (fun r => a * M r p)) = a * det n M := by
  rw [← det_transpose, tr_updCol, ← det_transpose (M := M)]
  exact det_scale_row n (tr M) p a hp

theorem det_zero_col (n : Nat) (M : Nat → Nat → Int) (p : Nat) (hp : p < n) :
    det n (updCol M p (fun _ => 0)) = 0 := by
  rw [← det_transpose, tr_updCol]; exact det_zero_row n (tr M) p hp

end SubresLib
