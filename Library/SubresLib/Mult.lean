module

public import SubresLib.Det

@[expose] public section

/-!
# SubresLib.Mult: block triangular determinants and multiplicativity

* `det_blockU`, `det_blockL`: a block triangular matrix (zero block below, resp. above, the
  diagonal blocks `n x n` and `m x m`) has determinant `det(top-left) * det(bottom-right)`;
* `det_add_comb`: adding a combination of other rows to a row keeps the determinant;
* `det_blockSwap`: moving the last `m` rows of an `(n+m)`-matrix above the first `n` gives
  the sign `((-1)^n)^m`;
* `det_mul`: `det n (mulM n A B) = det n A * det n B`.
Route: `Y = [[A, 0], [-I, B]]` has determinant `det A * det B` (lower block); adding
`sum_k A i k * row (n+k)` to each row `i < n` gives `[[0, AB], [-I, B]]`; moving the bottom half up
gives `[[-I, B], [0, AB]]` (sign `((-1)^n)^n`), of determinant `(-1)^n * det (AB)`.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubresLib

theorem sumTo_tail (a : Nat) (f : Nat → Int) : ∀ b, (∀ k, a ≤ k → k < a + b → f k = 0) →
    sumTo (a + b) f = sumTo a f := by
  intro b
  induction b with
  | zero => intro _; rfl
  | succ b ih =>
    intro h
    rw [show a + (b + 1) = (a + b) + 1 by omega, sumTo, ih (fun k h1 h2 => h k h1 (by omega)),
      h (a + b) (by omega) (by omega)]
    simp

/-- block upper triangular: zero below the top-left `n x n` block -/
theorem det_blockU : ∀ (n m : Nat) (P : Nat → Nat → Int),
    (∀ r c, n ≤ r → r < n + m → c < n → P r c = 0) →
    det (n + m) P = det n P * det m (fun r c => P (r + n) (c + n)) := by
  intro n
  induction n with
  | zero =>
    intro m P _
    rw [Nat.zero_add]
    show _ = 1 * _
    rw [Int.one_mul]
    apply det_congr; intro r c _ _; simp
  | succ n ih =>
    intro m P h
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [det]
    rw [show n + m + 1 = (n + 1) + m by omega,
      sumTo_tail (n + 1) _ m (fun k h1 h2 => by rw [h k 0 h1 h2 (by omega)]; simp)]
    rw [Int.mul_comm, ← sumTo_mul]
    apply sumTo_congr
    intro k hk
    rw [ih m (minor P k) (fun r c h1 h2 h3 => by
      simp only [minor, show ¬ (r < k) by omega, if_false]
      exact h _ _ (by omega) (by omega) (by omega))]
    have e : (fun r c => minor P k (r + n) (c + n)) = (fun r c => P (r + (n + 1)) (c + (n + 1))) := by
      funext r c
      simp only [minor, show ¬ (r + n < k) by omega, if_false]
      congr 1 <;> omega
    rw [e]
    generalize det m (fun r c => P (r + (n + 1)) (c + (n + 1))) = X
    generalize det n (minor P k) = Y
    grind

/-- block lower triangular: zero above the bottom-right `m x m` block -/
theorem det_blockL (n m : Nat) (P : Nat → Nat → Int)
    (h : ∀ r c, r < n → n ≤ c → c < n + m → P r c = 0) :
    det (n + m) P = det n P * det m (fun r c => P (r + n) (c + n)) := by
  rw [← det_transpose, det_blockU n m (tr P) (fun r c h1 h2 h3 => h c r h3 h1 h2), det_transpose]
  congr 1
  exact det_transpose m (fun r c => P (r + n) (c + n))

/-- adding a combination of other rows to row `p` leaves the determinant unchanged -/
theorem det_add_comb (N : Nat) (M : Nat → Nat → Int) (p : Nat) (hp : p < N) (a : Nat → Int)
    (q : Nat → Nat) : ∀ (m : Nat), (∀ k, k < m → q k ≠ p ∧ q k < N) → ∀ (v : Nat → Int),
    det N (updRow M p (fun c => v c + sumTo m (fun k => a k * M (q k) c))) = det N (updRow M p v) := by
  intro m
  induction m with
  | zero =>
    intro _ v
    have : (fun c => v c + sumTo 0 (fun k => a k * M (q k) c)) = v := by funext c; simp [sumTo]
    rw [this]
  | succ m ih =>
    intro hq v
    have e : (fun c => v c + sumTo (m + 1) (fun k => a k * M (q k) c))
        = (fun c => a m * M (q m) c + (v c + sumTo m (fun k => a k * M (q k) c))) := by
      funext c; simp only [sumTo]; omega
    rw [e, det_linear N M p (a m) _ _ hp, det_upd_copy N M p (q m) (hq m (by omega)).1
      (hq m (by omega)).2 hp, ih (fun k hk => hq k (by omega)) v]
    simp

/-- moving the last `m` rows above the first `n` rows -/
def blkMove (n t : Nat) (M : Nat → Nat → Int) : Nat → Nat → Int :=
  fun r c => if r < t then M (n + r) c else if r < t + n then M (r - t) c else M r c

theorem blkMove_step (n t : Nat) (M : Nat → Nat → Int) :
    blkMove n (t + 1) M = cycP t (t + n) (blkMove n t M) := by
  funext r c
  simp only [blkMove, cycP]
  by_cases h1 : r < t
  · simp [h1, show r < t + 1 by omega]
  · by_cases h2 : r = t
    · subst h2
      simp only [show r < r + 1 by omega, show ¬ (r < r) by omega, show ¬ (r + n < r) by omega,
        show ¬ (r + n < r + n) by omega, eq_self, if_true, if_false]
      rw [Nat.add_comm]
    · by_cases h3 : r ≤ t + n
      · simp only [h1, h2, h3, if_false, if_true, show ¬ (r < t + 1) by omega,
          show r < t + 1 + n by omega, show ¬ (r - 1 < t) by omega, show r - 1 < t + n by omega]
        congr 1; omega
      · simp only [h1, h2, h3, if_false, show ¬ (r < t + 1) by omega,
          show ¬ (r < t + 1 + n) by omega, show ¬ (r < t + n) by omega]

theorem det_blockSwap (n m : Nat) (M : Nat → Nat → Int) :
    det (n + m) (fun r c => if r < m then M (n + r) c else M (r - m) c) = ((-1) ^ n) ^ m * det (n + m) M := by
  have it := det_iter (n + m) m (fun t => blkMove n t M) ((-1) ^ n) (fun t ht => by
    show det _ (blkMove n (t + 1) M) = _
    rw [blkMove_step]; exact det_cycP _ t n _ (by omega))
  have e0 : blkMove n 0 M = M := by funext r c; simp [blkMove]
  rw [e0] at it
  rw [← it]
  apply det_congr
  intro r c hr _
  simp only [blkMove]
  by_cases h : r < m
  · simp [h]
  · simp [h, show r < m + n by omega]

/-- the matrix product (size `n`) -/
def mulM (n : Nat) (A B : Nat → Nat → Int) : Nat → Nat → Int :=
  fun r c => sumTo n (fun k => A r k * B k c)

/-- `[[A, 0], [-I, B]]` -/
def blkY (n : Nat) (A B : Nat → Nat → Int) : Nat → Nat → Int :=
  fun r c => if r < n then (if c < n then A r c else 0)
    else (if c < n then (if r - n = c then -1 else 0) else B (r - n) (c - n))

/-- rows `< t` already replaced by `[0, AB]` -/
def blkYt (n : Nat) (A B : Nat → Nat → Int) (t : Nat) : Nat → Nat → Int :=
  fun r c => if r < t then (if c < n then 0 else mulM n A B r (c - n)) else blkY n A B r c

theorem blkYt_step (n : Nat) (A B : Nat → Nat → Int) (t : Nat) (ht : t < n) :
    det (n + n) (blkYt n A B (t + 1)) = det (n + n) (blkYt n A B t) := by
  have e : blkYt n A B (t + 1) = updRow (blkYt n A B t) t
      (fun c => blkYt n A B t t c + sumTo n (fun k => A t k * blkYt n A B t (n + k) c)) := by
    funext r c
    simp only [updRow]
    by_cases hr : r = t
    · subst hr
      simp only [blkYt, show r < r + 1 by omega, show ¬ (r < r) by omega,
        show ∀ k, ¬ (n + k < r) from fun k => by omega, if_true, if_false, blkY, ht]
      by_cases hc : c < n
      · simp only [hc, if_true, show ∀ k, ¬ (n + k < n) from fun k => by omega, if_false,
          show ∀ k, n + k - n = k from fun k => by omega]
        rw [sumTo_single n c _ hc (fun k _ hkc => by simp [hkc])]
        simp; omega
      · simp only [hc, if_false, show ∀ k, ¬ (n + k < n) from fun k => by omega,
          show ∀ k, n + k - n = k from fun k => by omega, mulM]
        simp
    · rw [if_neg hr]
      simp only [blkYt]
      by_cases h1 : r < t
      · simp [h1, show r < t + 1 by omega]
      · simp [h1, show ¬ (r < t + 1) by omega]
  rw [e]
  have := det_add_comb (n + n) (blkYt n A B t) t (by omega) (A t) (fun k => n + k) n
    (fun k hk => ⟨by omega, by omega⟩) (fun c => blkYt n A B t t c)
  rw [this, det_upd_self]

/-- multiplicativity of the determinant -/
theorem det_mul (n : Nat) (A B : Nat → Nat → Int) : det n (mulM n A B) = det n A * det n B := by
  -- det Y = det A * det B
  have hY : det (n + n) (blkY n A B) = det n A * det n B := by
    rw [det_blockL n n _ (fun r c h1 h2 h3 => by simp [blkY, h1, show ¬ (c < n) by omega])]
    congr 1
    · apply det_congr; intro r c hr hc; simp [blkY, hr, hc]
    · apply det_congr; intro r c hr hc
      simp [blkY, show ¬ (r + n < n) by omega, show ¬ (c + n < n) by omega]
  -- the row operations
  have hT : ∀ t, t ≤ n → det (n + n) (blkYt n A B t) = det (n + n) (blkY n A B) := by
    intro t
    induction t with
    | zero => intro _; apply det_congr; intro r c _ _; simp [blkYt]
    | succ t ih => intro h; rw [blkYt_step n A B t (by omega), ih (by omega)]
  -- move the bottom half up
  have hS := det_blockSwap n n (blkYt n A B n)
  -- the result is block upper triangular
  have hU := det_blockU n n (fun r c => if r < n then blkYt n A B n (n + r) c else blkYt n A B n (r - n) c)
    (fun r c h1 h2 h3 => by
      simp only [show ¬ (r < n) by omega, if_false, blkYt, show r - n < n by omega, if_true, h3])
  have hI : det n (fun r c => if r < n then blkYt n A B n (n + r) c else blkYt n A B n (r - n) c)
      = (-1) ^ n := by
    rw [det_upper n _ (fun r c hr hcr => by
      simp only [hr, if_true, blkYt, show ¬ (n + r < n) by omega, if_false, blkY,
        show c < n by omega, show n + r - n = r by omega]
      simp [show r ≠ c by omega])]
    apply prodTo_const
    intro k hk
    simp [hk, blkYt, blkY, show ¬ (n + k < n) by omega]
  have hP : det n (fun r c => (fun r c => if r < n then blkYt n A B n (n + r) c
      else blkYt n A B n (r - n) c) (r + n) (c + n)) = det n (mulM n A B) := by
    apply det_congr; intro r c hr hc
    simp [blkYt, hr, show ¬ (r + n < n) by omega, show ¬ (c + n < n) by omega]
  rw [hI, hP, hS, hT n (Nat.le_refl n), hY] at hU
  -- ((-1)^n)^n * X = (-1)^n * P  gives  X = P
  have s1 := neg_one_pow_pow n
  have s2 := neg_one_sq n
  rw [Int.pow_succ] at s1
  generalize (-1 : Int) ^ n = s at hU s1 s2
  generalize s ^ n = u at hU s1
  generalize det n A * det n B = X at hU ⊢
  generalize det n (mulM n A B) = P at hU ⊢
  refine Eq.symm ?_
  calc X = (u * s) * X := by rw [s1, Int.one_mul]
    _ = s * (u * X) := by rw [Int.mul_comm u s, Int.mul_assoc]
    _ = s * (s * P) := by rw [hU]
    _ = P := by rw [← Int.mul_assoc, s2, Int.one_mul]

end SubresLib
