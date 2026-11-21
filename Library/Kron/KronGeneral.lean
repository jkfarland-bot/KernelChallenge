module

public import Init

@[expose] public section

/-!
# R-006 reconstructed in general form (seat A1, run r25, 20 Nov 2026)

Core Lean, `import Init` only.  The 76-line library file `pf3/PR5/lib/kron_popcount.lean` is lost; the
lemma `kron_spec` that survives inside the permanent entry is stated only for the competition's generator
matrix (three ones per row, `3 ≤ d`).  This file proves the ledger's statement in the generality the ledger
claims, and a little more: any `d` (including 0, 1, 2), any lane width `B`, any matrix of natural numbers
`A : Nat → Nat → Nat` on rows and columns `< d` (a 0/1 matrix is the case `A i j ≤ 1`), under the single
hypothesis that the product of the row sums is below `2^B` (`kron_general`); the corollary `kron_rowsum`
has the ledger's hypothesis `s^d < 2^B` for a bound `s` on the row sums.

The popcount lemmas (`pcB_*`) and the lane lemmas (`pack_*`, `shift_term`) are copied unchanged from the
team's own entry (tank/runs/r12p/staged/Submission.lean, namespace `Submission`); the definitions `sumN`,
`permF`, `cnt`, `rowP`, `kprod`, `rsprod` and every theorem from `sumN_congr` on are new.
-/
namespace Kron

/-! ### Popcount (copied from the entry) -/

/-- The number of set bits of `n` below bit `d`. -/
def pcB : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, n => n % 2 + pcB d (n / 2)

theorem pcB_zero : ∀ d, pcB d 0 = 0
  | 0 => rfl
  | d + 1 => by simp only [pcB]; rw [pcB_zero d]

theorem pcB_le : ∀ d n, pcB d n ≤ d
  | 0, _ => Nat.le_refl 0
  | d + 1, n => by
    have := pcB_le d (n / 2)
    have := Nat.mod_lt n (show 2 > 0 by decide)
    simp only [pcB]; omega

theorem pcB_succ_le : ∀ d n, pcB d (n + 1) ≤ pcB d n + 1
  | 0, _ => Nat.le_succ 0
  | d + 1, n => by
    have := pcB_succ_le d (n / 2)
    simp only [pcB]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [show (n + 1) / 2 = n / 2 by omega, show (n + 1) % 2 = 1 by omega]; omega
    · rw [show (n + 1) / 2 = n / 2 + 1 by omega, show (n + 1) % 2 = 0 by omega]; omega

theorem pcB_carry : ∀ d j L, L.testBit j = true → pcB d (L + 2 ^ j) ≤ pcB d L
  | 0, _, _, _ => Nat.le_refl 0
  | d + 1, 0, L, h => by
    rw [Nat.testBit_zero] at h
    have h' : L % 2 = 1 := by simpa using h
    have := pcB_succ_le d (L / 2)
    simp only [pcB, Nat.pow_zero]
    rw [show (L + 1) / 2 = L / 2 + 1 by omega, show (L + 1) % 2 = 0 by omega]; omega
  | d + 1, j + 1, L, h => by
    rw [Nat.testBit_succ] at h
    have := pcB_carry d j (L / 2) h
    simp only [pcB]
    rw [show (L + 2 ^ (j + 1)) / 2 = L / 2 + 2 ^ j by rw [Nat.pow_succ]; omega,
      show (L + 2 ^ (j + 1)) % 2 = L % 2 by rw [Nat.pow_succ]; omega]
    omega

theorem pcB_set : ∀ d j L, L.testBit j = false → j < d → pcB d (L + 2 ^ j) = pcB d L + 1
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | d + 1, 0, L, h, _ => by
    rw [Nat.testBit_zero] at h
    have h' : L % 2 = 0 := by simp at h; omega
    simp only [pcB, Nat.pow_zero]
    rw [show (L + 1) / 2 = L / 2 by omega, show (L + 1) % 2 = 1 by omega]; omega
  | d + 1, j + 1, L, h, hj => by
    rw [Nat.testBit_succ] at h
    have := pcB_set d j (L / 2) h (by omega)
    simp only [pcB]
    rw [show (L + 2 ^ (j + 1)) / 2 = L / 2 + 2 ^ j by rw [Nat.pow_succ]; omega,
      show (L + 2 ^ (j + 1)) % 2 = L % 2 by rw [Nat.pow_succ]; omega]
    omega

theorem pcB_full : ∀ d L, L < 2 ^ d → pcB d L = d → L = 2 ^ d - 1
  | 0, L, h, _ => by simp at h; simp [h]
  | d + 1, L, h, hp => by
    have := pcB_le d (L / 2)
    have := Nat.mod_lt L (show 2 > 0 by decide)
    simp only [pcB] at hp
    have h2 : L / 2 < 2 ^ d := by rw [Nat.pow_succ] at h; omega
    have := pcB_full d (L / 2) h2 (by omega)
    have := Nat.one_le_two_pow (n := d)
    rw [Nat.pow_succ]; omega

theorem pcB_ones : ∀ d, pcB d (2 ^ d - 1) = d
  | 0 => rfl
  | d + 1 => by
    have := Nat.one_le_two_pow (n := d)
    simp only [pcB]
    rw [show (2 ^ (d + 1) - 1) % 2 = 1 by rw [Nat.pow_succ]; omega,
      show (2 ^ (d + 1) - 1) / 2 = 2 ^ d - 1 by rw [Nat.pow_succ]; omega, pcB_ones d]
    omega

/-! ### Lane packing (copied from the entry) -/

/-- `∑_{L<k} f L * 2^(B*L)`. -/
def pack (B : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => pack B f k + f k * 2 ^ (B * k)

theorem pack_lt (B : Nat) (f : Nat → Nat) (k : Nat) (hf : ∀ i < k, f i < 2 ^ B) :
    pack B f k < 2 ^ (B * k) := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f k + 1 ≤ 2 ^ B := hf k (by omega)
    have h3 : (f k + 1) * 2 ^ (B * k) ≤ 2 ^ B * 2 ^ (B * k) := Nat.mul_le_mul_right _ h2
    rw [← Nat.pow_add, show B + B * k = B * (k + 1) by rw [Nat.mul_succ, Nat.add_comm]] at h3
    simp only [pack]
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega

theorem pack_add (B : Nat) (f g : Nat → Nat) (k : Nat) :
    pack B f k + pack B g k = pack B (fun i => f i + g i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pack]
    rw [← ih, Nat.add_mul]
    omega

theorem pack_congr (B : Nat) (f g : Nat → Nat) (k : Nat) (h : ∀ i < k, f i = g i) :
    pack B f k = pack B g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pack]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem pack_split (B : Nat) (f : Nat → Nat) (p m : Nat) :
    pack B f (p + m) = pack B f p + 2 ^ (B * p) * pack B (fun L => f (p + L)) m := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [show p + (m + 1) = (p + m) + 1 by omega]
    simp only [pack]
    rw [ih, show B * (p + m) = B * p + B * m by rw [Nat.mul_add], Nat.pow_add, Nat.mul_add,
      Nat.mul_left_comm (f (p + m))]
    omega

theorem pack_zero_tail (B : Nat) (f : Nat → Nat) (m e : Nat) (h : ∀ L, m ≤ L → f L = 0) :
    pack B f (m + e) = pack B f m := by
  induction e with
  | zero => rfl
  | succ e ih => rw [show m + (e + 1) = (m + e) + 1 by omega]; simp only [pack]; rw [ih, h _ (by omega)]; simp

theorem pack_zero (B n : Nat) : pack B (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack, ih]

/-- Moving a pack up by `p` lanes. -/
theorem pack_shift_lanes (B : Nat) (u : Nat → Nat) (p m : Nat) :
    2 ^ (B * p) * pack B u m = pack B (fun L => if L < p then 0 else u (L - p)) (p + m) := by
  rw [pack_split]
  have h0 : pack B (fun L => if L < p then 0 else u (L - p)) p = 0 := by
    rw [pack_congr B _ (fun _ => 0) p (fun i hi => if_pos hi), pack_zero]
  rw [h0, Nat.zero_add]
  congr 1
  apply pack_congr; intro i _
  simp only [show ¬ (p + i < p) by omega, if_false, Nat.add_sub_cancel_left]

/-- Reading lane `i`. -/
theorem pack_get (B : Nat) (u : Nat → Nat) (N i w : Nat) (hi : i < N) (hw : w ≤ B)
    (hu : ∀ j < N, u j < 2 ^ w) :
    (pack B u N >>> (B * i)) &&& (2 ^ w - 1) = u i := by
  have hB : ∀ j < N, u j < 2 ^ B := fun j hj =>
    Nat.lt_of_lt_of_le (hu j hj) (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨m, rfl⟩ : ∃ m, N = i + m := ⟨N - i, by omega⟩
  rw [Nat.shiftRight_eq_div_pow, pack_split, Nat.mul_comm (2 ^ (B * i)),
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (pack_lt B u i (fun j hj => hB j (by omega))),
    Nat.zero_add, Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨m', rfl⟩ : ∃ m', m = 1 + m' := ⟨m - 1, by omega⟩
  rw [pack_split]
  simp only [pack, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero]
  rw [show B = w + (B - w) by omega, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2 ^ w),
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hu i (by omega))]

/-- Multiplying a pack by `z^p` moves it up `p` lanes (padded to `N'` lanes). -/
theorem shift_term (B p N N' : Nat) (u : Nat → Nat) (hN : p + N ≤ N') (hz : ∀ L, N ≤ L → u L = 0) :
    2 ^ (B * p) * pack B u N = pack B (fun L => if p ≤ L then u (L - p) else 0) N' := by
  obtain ⟨e, rfl⟩ : ∃ e, N' = (p + N) + e := ⟨N' - (p + N), by omega⟩
  rw [pack_shift_lanes, ← pack_zero_tail B _ (p + N) e (fun L hL => by rw [if_neg (by omega)]; exact hz _ (by omega))]
  apply pack_congr
  intro L _
  by_cases h : L < p
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]

/-! ### Finite sums (new) -/

/-- `∑_{j<n} f j`. -/
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_congr (n : Nat) (f g : Nat → Nat) (h : ∀ j, j < n → f j = g j) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN]; rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem sumN_zero (n : Nat) (f : Nat → Nat) (h : ∀ j, j < n → f j = 0) : sumN n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN]; rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem sumN_le (n : Nat) (f g : Nat → Nat) (h : ∀ j, j < n → f j ≤ g j) : sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [sumN]
    exact Nat.add_le_add (ih (fun j hj => h j (by omega))) (h n (by omega))

theorem sumN_mul (n : Nat) (f : Nat → Nat) (c : Nat) : sumN n f * c = sumN n (fun j => f j * c) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN]; rw [Nat.add_mul, ih]

theorem pack_lmul (B c : Nat) (f : Nat → Nat) (k : Nat) : c * pack B f k = pack B (fun i => c * f i) k := by
  induction k with
  | zero => simp [pack]
  | succ k ih => simp only [pack]; rw [Nat.mul_add, ih, Nat.mul_assoc]

/-- A sum of packs is the pack of the lane sums. -/
theorem pack_sumN (B N : Nat) (F : Nat → Nat → Nat) (n : Nat) :
    sumN n (fun j => pack B (F j) N) = pack B (fun L => sumN n (fun j => F j L)) N := by
  induction n with
  | zero =>
    simp only [sumN]
    exact (pack_zero B N).symm
  | succ n ih =>
    simp only [sumN]
    rw [ih, pack_add]

/-- A clear bit below `d` can be set without leaving `[0, 2^d)`. -/
theorem lt_add_two_pow : ∀ d j L, L.testBit j = false → j < d → L < 2 ^ d → L + 2 ^ j < 2 ^ d
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | d + 1, 0, L, h, _, hL => by
    rw [Nat.testBit_zero] at h
    have h' : L % 2 = 0 := by simp at h; omega
    rw [Nat.pow_succ] at hL ⊢
    simp only [Nat.pow_zero]; omega
  | d + 1, j + 1, L, h, hj, hL => by
    rw [Nat.testBit_succ] at h
    have h2 : L / 2 < 2 ^ d := by rw [Nat.pow_succ] at hL; omega
    have := lt_add_two_pow d j (L / 2) h (by omega) h2
    rw [Nat.pow_succ, Nat.pow_succ]; omega

/-- Adding a power of two below `d` raises the bit count by at most one. -/
theorem pcB_add_le (d j L : Nat) (hj : j < d) : pcB d (L + 2 ^ j) ≤ pcB d L + 1 := by
  cases h : L.testBit j with
  | true => exact Nat.le_trans (pcB_carry d j L h) (Nat.le_succ _)
  | false => exact Nat.le_of_eq (pcB_set d j L h hj)

/-! ### The permanent and the Kronecker product (new) -/

/-- The permanent of rows `i, …, i + k - 1` of `A` over the columns `< d` not in the bit mask `used`:
the sum over injective column choices of the products of the entries.  `permF d A d 0 0` is the
permanent of the `d × d` matrix `A` (the same traversal as the competition Spec's `permanentRows`,
on a function instead of a list of lists). -/
def permF (d : Nat) (A : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | k + 1, i, used =>
    sumN d fun j => if used.testBit j then 0 else A i j * permF d A k (i + 1) (used + 2 ^ j)

/-- Coefficient of `z^e` in the product of the row polynomials `∑_j A i j z^(2^j)` of rows
`i, …, i + k - 1`: the weighted number of column choices whose powers of two sum to `e`. -/
def cnt (d : Nat) (A : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, e => if e = 0 then 1 else 0
  | k + 1, i, e =>
    sumN d fun j => if 2 ^ j ≤ e then A i j * cnt d A k (i + 1) (e - 2 ^ j) else 0

/-- Row `i` as a polynomial in `z = 2^B`: `∑_{j<d} A i j z^(2^j)`. -/
def rowP (B d : Nat) (A : Nat → Nat → Nat) (i : Nat) : Nat :=
  sumN d fun j => A i j * 2 ^ (B * 2 ^ j)

/-- The product of the row polynomials of rows `i, …, i + k - 1`. -/
def kprod (B d : Nat) (A : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, i => rowP B d A i * kprod B d A k (i + 1)

/-- The product of the row sums of rows `i, …, i + k - 1`. -/
def rsprod (d : Nat) (A : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, i => sumN d (A i) * rsprod d A k (i + 1)

/-- Degrees stay at most `k 2^d`. -/
theorem cnt_zero (d : Nat) (A : Nat → Nat → Nat) : ∀ k i e, k * 2 ^ d < e → cnt d A k i e = 0
  | 0, i, e, h => by simp only [cnt]; rw [if_neg (by omega)]
  | k + 1, i, e, h => by
    simp only [cnt]
    apply sumN_zero
    intro j hj
    have : 2 ^ j < 2 ^ d := Nat.pow_lt_pow_right (by decide) hj
    rw [Nat.succ_mul] at h
    split
    · rw [cnt_zero d A k (i + 1) _ (by omega), Nat.mul_zero]
    · rfl

/-- Every coefficient is at most the product of the row sums. -/
theorem cnt_le (d : Nat) (A : Nat → Nat → Nat) : ∀ k i e, cnt d A k i e ≤ rsprod d A k i
  | 0, i, e => by simp only [cnt, rsprod]; split <;> simp
  | k + 1, i, e => by
    simp only [cnt, rsprod]
    rw [sumN_mul]
    apply sumN_le
    intro j _
    split
    · exact Nat.mul_le_mul_left _ (cnt_le d A k (i + 1) _)
    · exact Nat.zero_le _

/-- The packed product: coefficient `e` sits in lane `e` (an identity for every `B`; lanes do not
overflow when the product of the row sums is below `2^B`). -/
theorem kprod_pack (B d : Nat) (A : Nat → Nat → Nat) :
    ∀ k i, kprod B d A k i = pack B (cnt d A k i) (k * 2 ^ d + 1)
  | 0, i => by simp [kprod, pack, cnt]
  | k + 1, i => by
    have hz : ∀ L, k * 2 ^ d + 1 ≤ L → cnt d A k (i + 1) L = 0 :=
      fun L hL => cnt_zero d A k (i + 1) L (by omega)
    simp only [kprod, rowP]
    rw [kprod_pack B d A k (i + 1), sumN_mul]
    rw [sumN_congr d _
      (fun j => pack B (fun L => A i j * (if 2 ^ j ≤ L then cnt d A k (i + 1) (L - 2 ^ j) else 0))
        ((k + 1) * 2 ^ d + 1))
      (fun j hj => by
        have : 2 ^ j < 2 ^ d := Nat.pow_lt_pow_right (by decide) hj
        have hN : 2 ^ j + (k * 2 ^ d + 1) ≤ (k + 1) * 2 ^ d + 1 := by rw [Nat.succ_mul]; omega
        rw [Nat.mul_assoc, shift_term B _ _ _ _ hN hz, pack_lmul])]
    rw [pack_sumN]
    apply pack_congr
    intro L _
    simp only [cnt]
    apply sumN_congr
    intro j _
    split
    · rfl
    · exact Nat.mul_zero _

/-- With too few distinct columns so far, no completion reaches the all-ones exponent: every carry
lowers the bit count. -/
theorem cnt_dead (d : Nat) (A : Nat → Nat → Nat) : ∀ k i acc, acc ≤ 2 ^ d - 1 → pcB d acc + k < d →
    cnt d A k i (2 ^ d - 1 - acc) = 0
  | 0, i, acc, hacc, hp => by
    simp only [cnt]
    by_cases h : 2 ^ d - 1 - acc = 0
    · exfalso
      have : acc = 2 ^ d - 1 := by omega
      rw [this, pcB_ones] at hp; omega
    · rw [if_neg h]
  | k + 1, i, acc, hacc, hp => by
    simp only [cnt]
    apply sumN_zero
    intro j hj
    split
    · rename_i hle
      have h1 := pcB_add_le d j acc hj
      rw [show 2 ^ d - 1 - acc - 2 ^ j = 2 ^ d - 1 - (acc + 2 ^ j) by omega,
        cnt_dead d A k (i + 1) (acc + 2 ^ j) (by omega) (by omega), Nat.mul_zero]
    · rfl

/-- The coefficient of the all-ones exponent counts exactly the injective column choices. -/
theorem cnt_perm (d : Nat) (A : Nat → Nat → Nat) : ∀ k i acc, acc < 2 ^ d → pcB d acc + k = d →
    cnt d A k i (2 ^ d - 1 - acc) = permF d A k i acc
  | 0, i, acc, hacc, hp => by
    have : acc = 2 ^ d - 1 := pcB_full d acc hacc (by omega)
    simp only [cnt, permF]
    rw [if_pos (by omega)]
  | k + 1, i, acc, hacc, hp => by
    simp only [cnt, permF]
    apply sumN_congr
    intro j hj
    cases hb : acc.testBit j with
    | true =>
      simp only [if_true]
      split
      · have h1 := pcB_carry d j acc hb
        rw [show 2 ^ d - 1 - acc - 2 ^ j = 2 ^ d - 1 - (acc + 2 ^ j) by omega,
          cnt_dead d A k (i + 1) (acc + 2 ^ j) (by omega) (by omega), Nat.mul_zero]
      · rfl
    | false =>
      have h1 := pcB_set d j acc hb hj
      have h2 := lt_add_two_pow d j acc hb hj hacc
      rw [if_pos (by omega), show 2 ^ d - 1 - acc - 2 ^ j = 2 ^ d - 1 - (acc + 2 ^ j) by omega,
        cnt_perm d A k (i + 1) (acc + 2 ^ j) h2 (by omega)]
      simp

/-- **Mask-free Kronecker permanent, general form (ledger R-006).**  For every dimension `d`, every
lane width `B` and every matrix `A` of natural numbers on rows and columns `< d` whose row sums
have product below `2^B`: lane `2^d - 1` (of `B` bits) of the product of the row polynomials
`∑_{j<d} A i j z^(2^j)` at `z = 2^B`, read by one shift and one mask, is the permanent. -/
theorem kron_general (B d : Nat) (A : Nat → Nat → Nat) (hB : rsprod d A d 0 < 2 ^ B) :
    (kprod B d A d 0 >>> (B * (2 ^ d - 1))) &&& (2 ^ B - 1) = permF d A d 0 0 := by
  have hpos := Nat.two_pow_pos d
  have hN : 2 ^ d - 1 < d * 2 ^ d + 1 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp
    · have : 2 ^ d ≤ d * 2 ^ d := Nat.le_mul_of_pos_left _ h
      omega
  rw [kprod_pack, pack_get B _ _ _ B hN (Nat.le_refl B)
    (fun j _ => Nat.lt_of_le_of_lt (cnt_le d A d 0 j) hB)]
  have := cnt_perm d A d 0 0 hpos (by rw [pcB_zero]; omega)
  rw [Nat.sub_zero] at this
  exact this

theorem rsprod_le (d : Nat) (A : Nat → Nat → Nat) (s : Nat) (hs : ∀ i, i < d → sumN d (A i) ≤ s) :
    ∀ k i, i + k ≤ d → rsprod d A k i ≤ s ^ k
  | 0, i, _ => by simp [rsprod]
  | k + 1, i, h => by
    simp only [rsprod]
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (rsprod_le d A s hs k (i + 1) (by omega)) (hs i (by omega))

/-- The ledger's hypothesis: every row sum at most `s` and `s^d < 2^B` (for the competition's
matrices `s = 3`). -/
theorem kron_rowsum (B d s : Nat) (A : Nat → Nat → Nat) (hs : ∀ i, i < d → sumN d (A i) ≤ s)
    (hB : s ^ d < 2 ^ B) :
    (kprod B d A d 0 >>> (B * (2 ^ d - 1))) &&& (2 ^ B - 1) = permF d A d 0 0 :=
  kron_general B d A (Nat.lt_of_le_of_lt (rsprod_le d A s hs d 0 (by omega)) hB)

/-- A 0/1 matrix given by row supports `S i` (a decidable predicate on columns) with at most `s`
ones per row. -/
theorem kron_support (B d s : Nat) (S : Nat → Nat → Bool)
    (hs : ∀ i, i < d → sumN d (fun j => (S i j).toNat) ≤ s) (hB : s ^ d < 2 ^ B) :
    (kprod B d (fun i j => (S i j).toNat) d 0 >>> (B * (2 ^ d - 1))) &&& (2 ^ B - 1)
      = permF d (fun i j => (S i j).toNat) d 0 0 :=
  kron_rowsum B d s _ hs hB

/-! ### Sanity checks of the definitions (kernel evaluation of small closed instances) -/

/-- all-ones 3 × 3: permanent 3! = 6 -/
example : permF 3 (fun _ _ => 1) 3 0 0 = 6 := by decide
/-- identity 4 × 4: permanent 1 -/
example : permF 4 (fun i j => if i = j then 1 else 0) 4 0 0 = 1 := by decide
/-- [[1,2],[3,4]]: permanent 1*4 + 2*3 = 10 -/
example : permF 2 (fun i j => 1 + 2 * i + j) 2 0 0 = 10 := by decide
/-- a zero row: permanent 0 -/
example : permF 3 (fun i _ => if i = 1 then 0 else 1) 3 0 0 = 0 := by decide
/-- the lane read on the all-ones 3 × 3 matrix at `B = 5` (27 < 32) -/
example : (kprod 5 3 (fun _ _ => 1) 3 0 >>> (5 * (2 ^ 3 - 1))) &&& (2 ^ 5 - 1) = 6 := by decide

end Kron

/-! # Bridge to the competition Spec's permanent (seat A1, r25)

`permanentRows` and `permanentSpec` below are copied verbatim from the organizers' trusted
`evaluation/problems/permanent/Spec.lean` (lines 74 to 86).  `permanentSpec_eq` shows that `Kron.permF`
is that permanent for every list-of-lists matrix, so `kron_spec_general` states R-006 for the Spec's
own `permanentSpec` on an ARBITRARY matrix of natural numbers (not only the generator's). -/

def permanentRows (width : Nat) : List (List Nat) → Nat → Nat
  | [], _ => 1
  | row :: rows, used =>
      (List.range width).foldl (fun total j =>
        let entry := row.getD j 0
        if entry = 0 || used.testBit j then
          total
        else
          total + entry * permanentRows width rows (used ||| (1 <<< j))) 0

/-- The mathematical permanent of a square matrix. -/
def permanentSpec (m : List (List Nat)) : Nat :=
  permanentRows m.length m 0

namespace Kron

/-- (copied from the entry) -/
theorem or_two_pow (L j : Nat) (h : L.testBit j = false) : L ||| 1 <<< j = L + 2 ^ j := by
  rw [Nat.one_shiftLeft]
  have hL := Nat.div_add_mod L (2 ^ (j + 1))
  have hm := Nat.mod_lt L (Nat.two_pow_pos (j + 1))
  have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have hr : L % 2 ^ (j + 1) < 2 ^ j := by
    have h1 : (L % 2 ^ (j + 1)).testBit j = false := by
      rw [Nat.testBit_mod_two_pow]; simp [h]
    rw [Nat.testBit_eq_decide_div_mod_eq] at h1
    simp only [decide_eq_false_iff_not] at h1
    by_cases hc : 2 ^ j ≤ L % 2 ^ (j + 1)
    · have : L % 2 ^ (j + 1) / 2 ^ j = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      omega
    · omega
  calc L ||| 2 ^ j = (2 ^ (j + 1) * (L / 2 ^ (j + 1)) ||| L % 2 ^ (j + 1)) ||| 2 ^ j := by
        rw [← Nat.two_pow_add_eq_or_of_lt hm, hL]
    _ = 2 ^ (j + 1) * (L / 2 ^ (j + 1)) ||| (L % 2 ^ (j + 1) ||| 2 ^ j) := Nat.or_assoc _ _ _
    _ = 2 ^ (j + 1) * (L / 2 ^ (j + 1)) ||| (L % 2 ^ (j + 1) + 2 ^ j) := by
        rw [Nat.or_two_pow_eq_add_of_lt hr]
    _ = 2 ^ (j + 1) * (L / 2 ^ (j + 1)) + (L % 2 ^ (j + 1) + 2 ^ j) := by
        rw [Nat.two_pow_add_eq_or_of_lt (by omega)]
    _ = L + 2 ^ j := by omega

theorem foldl_range_sumN (c : Nat → Bool) (v : Nat → Nat) : ∀ n,
    (List.range n).foldl (fun total j => if c j then total else total + v j) 0
      = sumN n (fun j => if c j then 0 else v j)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_range_sumN c v n]
    simp only [List.foldl, sumN]
    cases c n <;> simp

theorem permanentRows_eq (d : Nat) (A : Nat → Nat → Nat) : ∀ (rows : List (List Nat)) (i used : Nat),
    (∀ t, t < rows.length → ∀ j, A (i + t) j = (rows.getD t []).getD j 0) →
    permanentRows d rows used = permF d A rows.length i used
  | [], i, used, _ => rfl
  | row :: rows, i, used, h => by
    have hrow : ∀ j, A i j = row.getD j 0 := fun j => by
      have := h 0 (by simp) j
      simpa using this
    have ih : ∀ u, permanentRows d rows u = permF d A rows.length (i + 1) u := fun u =>
      permanentRows_eq d A rows (i + 1) u (fun t ht j => by
        have := h (t + 1) (by simp; omega) j
        rw [show i + 1 + t = i + (t + 1) by omega, this]; simp)
    show (List.range d).foldl (fun total j =>
        if (row.getD j 0 = 0 || used.testBit j) = true then total
        else total + row.getD j 0 * permanentRows d rows (used ||| (1 <<< j))) 0 = _
    rw [foldl_range_sumN (fun j => decide (row.getD j 0 = 0) || used.testBit j)
      (fun j => row.getD j 0 * permanentRows d rows (used ||| (1 <<< j))) d]
    simp only [List.length_cons, permF]
    apply sumN_congr
    intro j _
    cases hb : used.testBit j with
    | true => simp
    | false =>
      rw [or_two_pow used j hb, ih, hrow]
      generalize row.getD j 0 = e
      by_cases h0 : e = 0
      · subst h0; simp
      · simp [h0]

/-- `Kron.permF` is the Spec's permanent, for every matrix given as a list of rows. -/
theorem permanentSpec_eq (m : List (List Nat)) :
    permanentSpec m = permF m.length (fun i j => (m.getD i []).getD j 0) m.length 0 0 :=
  permanentRows_eq m.length _ m 0 0 (fun t _ j => by simp)

/-- **R-006 for the Spec's `permanentSpec`, any matrix.**  For every list-of-lists matrix `m` of
natural numbers with `d = m.length` rows (entries `m[i][j]`, `j < d`; missing entries count as 0)
whose row sums over the columns `< d` are at most `s`, and every lane width `B` with
`s^d < 2^B`: one shift and one mask of the product of the row polynomials read the permanent. -/
theorem kron_spec_general (B s : Nat) (m : List (List Nat))
    (hs : ∀ i, i < m.length → sumN m.length (fun j => (m.getD i []).getD j 0) ≤ s)
    (hB : s ^ m.length < 2 ^ B) :
    (kprod B m.length (fun i j => (m.getD i []).getD j 0) m.length 0 >>> (B * (2 ^ m.length - 1)))
        &&& (2 ^ B - 1) = permanentSpec m := by
  rw [permanentSpec_eq]
  exact kron_rowsum B m.length s _ hs hB

end Kron
