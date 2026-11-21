module

public import Entries.CaRule110.Spec
public meta import Lean.Elab.Command

@[expose] public section


namespace Submission

set_option Elab.async false

/-- `t` Rule 110 steps on `T`, a row replicated side by side (no rotation needed: errors only
creep in from the two ends, one cell per step). -/
def evolve (fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun T => T)
    (fun _ ih T =>
      ih (let U := Nat.xor T (Nat.shiftRight T 1); Nat.lor U (Nat.land T (Nat.shiftLeft U 1))))
    fuel

/-- The seeded initial row: all 256 `caMix32` evaluations at once, one per 257-bit lane. -/
def initRowCore (P seed : Nat) : Nat :=
  let D := Nat.sub (Nat.shiftLeft 1 257) 1
  let G := Nat.div (Nat.sub P 1) D
  let H := Nat.div (Nat.sub (Nat.mul 256 P) G) D
  let X := Nat.add (Nat.mul seed G) (Nat.mul 0x9e3779b9 H)
  let M32 := Nat.mul 0xffffffff G
  let Y := Nat.land (Nat.mul (Nat.xor X (Nat.land (Nat.shiftRight X 16) M32)) 0x7feb352d) M32
  let U := Nat.xor Y (Nat.land (Nat.shiftRight Y 15) M32)
  let V := Nat.land (Nat.mul U 0x846ca68b) (Nat.mul 0x80000000 (Nat.sub G (Nat.add 1 (Nat.shiftLeft 1 257))))
  Nat.lor (Nat.mod (Nat.shiftRight V 31) (Nat.sub (Nat.shiftLeft 1 256) 1)) 1

/-- The seeded initial row (`2 ^ 65792 = 2 ^ (257 * 256)` spans all 256 lanes). -/
def initRow (seed : Nat) : Nat := initRowCore (Nat.shiftLeft 1 65792) seed

def implRef (n : Nat) : Nat :=
  let t := Nat.shiftRight n 32
  let q := Nat.add (Nat.div t 256) 1
  let T := Nat.mul (initRow (Nat.land n 0xffffffff))
    (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 256 (Nat.add (Nat.mul 2 q) 1))) 1)
      (Nat.sub (Nat.shiftLeft 1 256) 1))
  Nat.land (Nat.shiftRight (evolve t T) (Nat.mul 256 q)) (Nat.sub (Nat.shiftLeft 1 256) 1)


/-! ## The rotated two-copy design (cycle c2)

The row comes out of the gather rotated by 31 (cell `c` at bit `(c + 31) mod 256`), cell 0 comes
from a constant lane (lane 0 holds 2, whose lane output bit is 1), cell 1 is masked in lane 193,
and the evolution runs on two copies (512 bits) with the window `[31, 287)`, valid for `t ≤ 31`. -/

/-- One Rule 110 step in 4 ops (`x - h` never truncates; see `testBit_step4`). -/
def step4 (W : Nat) : Nat := let h := Nat.shiftRight W 1; let x := Nat.xor W h; Nat.lor x (Nat.sub x h)

def evolve4 (fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun T => T) (fun _ ih T => ih (step4 T)) fuel

/-- One drifting Rule 110 step in 4 ops: bit `p` of the result is the new cell held by bit `p - 1`
(`stepU W = step4 (2 * W)`). `2 * W` is written literal first. -/
def stepU (W : Nat) : Nat := let x := Nat.xor W (Nat.mul 2 W); Nat.lor x (Nat.sub x W)

def evolveU (fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun T => T) (fun _ ih T => ih (stepU T)) fuel

/-- The fast core for `n = t * 2^32 + seed`, `t ≤ 31`: the lanes read `n` directly (lane value
`seed + (c + 1) * 0x9e3779b9 + 2^48`; `caMix32` only reads bits `0..47`), closed operands come first,
and the window drifts up by one bit per step. -/
def coreN (t n : Nat) : Nat :=
  let P := Nat.shiftLeft 1 (Nat.mul 65 256)
  let D := Nat.sub (Nat.shiftLeft 1 65) 1
  let G := Nat.div (Nat.sub P 1) D
  let H := Nat.div (Nat.sub (Nat.mul 256 P) G) D
  let C := Nat.add (Nat.add (Nat.mul 0x9e3779b9 (Nat.land (Nat.mul 65 (Nat.sub H G)) (Nat.mul 255 G)))
    (Nat.mul 0x9e3779b9 (Nat.sub G 1))) 2
  let Ct := Nat.add C (Nat.mul (Nat.sub (Nat.shiftLeft 1 48) (Nat.mul t (Nat.shiftLeft 1 32))) (Nat.sub G 1))
  let M32 := Nat.mul 0xffffffff G
  let X := Nat.add Ct (Nat.mul (Nat.sub G 1) n)
  let A := Nat.land M32 (Nat.xor X (Nat.shiftRight X 16))
  let Y := Nat.land M32 (Nat.mul 0x7feb352d A)
  let U := Nat.land M32 (Nat.xor Y (Nat.shiftRight Y 15))
  let V := Nat.land (Nat.mul 0x80000000 (Nat.sub G (Nat.shiftLeft 1 (Nat.mul 65 193)))) (Nat.mul 0x846ca68b U)
  let R := Nat.mod V (Nat.sub (Nat.shiftLeft 1 256) 1)
  let T := Nat.mul (Nat.add 1 (Nat.shiftLeft 1 256)) R
  Nat.land (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.shiftRight (evolveU t T) (Nat.add 31 t))

/-- Layout L (CQ-O, r5l): the core of `coreN` with the two big right shifts replaced by multiplies by
`2^16` and `2^15`. Each lane keeps its data higher: `a` and `y` in lane bits `16..47`, `u` in `31..62`,
the output bit at `62`, so the gather rotates by `62` and the read-out shifts by `62 + t`. -/
def coreL (t n : Nat) : Nat :=
  let P := Nat.shiftLeft 1 (Nat.mul 65 256)
  let D := Nat.sub (Nat.shiftLeft 1 65) 1
  let G := Nat.div (Nat.sub P 1) D
  let H := Nat.div (Nat.sub (Nat.mul 256 P) G) D
  let C := Nat.add (Nat.add (Nat.mul 0x9e3779b9 (Nat.land (Nat.mul 65 (Nat.sub H G)) (Nat.mul 255 G)))
    (Nat.mul 0x9e3779b9 (Nat.sub G 1))) 2
  let Ct := Nat.add C (Nat.mul (Nat.sub (Nat.shiftLeft 1 48) (Nat.mul t (Nat.shiftLeft 1 32))) (Nat.sub G 1))
  let X := Nat.add Ct (Nat.mul (Nat.sub G 1) n)
  let Ma := Nat.mul 0xffffffff0000 G
  let Mu := Nat.mul 0x7fffffff80000000 G
  let A := Nat.land Ma (Nat.xor X (Nat.mul 65536 X))
  let Y := Nat.land Ma (Nat.mul 0x7feb352d A)
  let U := Nat.land Mu (Nat.xor Y (Nat.mul 32768 Y))
  let V := Nat.land (Nat.mul 0x4000000000000000 (Nat.sub G (Nat.shiftLeft 1 (Nat.mul 65 193)))) (Nat.mul 0x846ca68b U)
  let R := Nat.mod V (Nat.sub (Nat.shiftLeft 1 256) 1)
  let T := Nat.mul (Nat.add 1 (Nat.shiftLeft 1 256)) R
  Nat.land (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.shiftRight (evolveU t T) (Nat.add 62 t))

/-- The rotated design for `t ≤ 31` (the closed subterms are folded to literals by `inline%`). -/
def coreRot (t seed : Nat) : Nat :=
  let P := Nat.shiftLeft 1 (Nat.mul 65 256)
  let D := Nat.sub (Nat.shiftLeft 1 65) 1
  let G := Nat.div (Nat.sub P 1) D
  let H := Nat.div (Nat.sub (Nat.mul 256 P) G) D
  let C := Nat.add (Nat.add (Nat.mul 0x9e3779b9 (Nat.land (Nat.mul 65 (Nat.sub H G)) (Nat.mul 255 G)))
    (Nat.mul 0x9e3779b9 (Nat.sub G 1))) 2
  let M32 := Nat.mul 0xffffffff G
  let X := Nat.add (Nat.mul seed (Nat.sub G 1)) C
  let A := Nat.land (Nat.xor X (Nat.shiftRight X 16)) M32
  let Y := Nat.land (Nat.mul 0x7feb352d A) M32
  let U := Nat.land (Nat.xor Y (Nat.shiftRight Y 15)) M32
  let V := Nat.land (Nat.mul 0x846ca68b U) (Nat.mul 0x80000000 (Nat.sub G (Nat.shiftLeft 1 (Nat.mul 65 193))))
  let R := Nat.mod V (Nat.sub (Nat.shiftLeft 1 256) 1)
  let T := Nat.mul R (Nat.add 1 (Nat.shiftLeft 1 256))
  Nat.land (Nat.shiftRight (evolve4 t T) 31) (Nat.sub (Nat.shiftLeft 1 256) 1)


/-! ## Proof -/

/-! ### Lane packing: `f 0, f 1, …, f (k-1)` in lanes of `d` bits -/

/-- `∑_{i<k} f i * 2^(d*i)`. -/
def pack (d : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => pack d f k + f k * 2 ^ (d * k)

theorem pack_lt (d : Nat) (f : Nat → Nat) (k : Nat) (hf : ∀ i < k, f i < 2 ^ d) :
    pack d f k < 2 ^ (d * k) := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f k + 1 ≤ 2 ^ d := hf k (by omega)
    have h3 : (f k + 1) * 2 ^ (d * k) ≤ 2 ^ d * 2 ^ (d * k) := Nat.mul_le_mul_right _ h2
    rw [← Nat.pow_add, show d + d * k = d * (k + 1) by rw [Nat.mul_succ, Nat.add_comm]] at h3
    simp only [pack]
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega

theorem testBit_pack (d : Nat) (hd : 1 ≤ d) (f : Nat → Nat) (k : Nat) (hf : ∀ i < k, f i < 2 ^ d)
    (j : Nat) : (pack d f k).testBit j = (decide (j / d < k) && (f (j / d)).testBit (j % d)) := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    have hlt := pack_lt d f k (fun i hi => hf i (by omega))
    simp only [pack]
    rw [Nat.add_comm, Nat.mul_comm (f k), Nat.testBit_two_pow_mul_add _ hlt]
    have hdm := Nat.div_add_mod j d
    have hmd := Nat.mod_lt j (show d > 0 by omega)
    by_cases h : j < d * k
    · rw [ite_eq_left h, ih (fun i hi => hf i (by omega))]
      have : j / d < k := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.mul_comm]; exact h)
      simp [this, show j / d < k + 1 by omega]
    · rw [ite_eq_right h]
      have hk : k ≤ j / d := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; omega)
      by_cases h2 : j / d = k
      · have : j - d * k = j % d := by rw [← h2]; omega
        rw [this, h2]; simp
      · have h3 : d ≤ j - d * k := by
          have : k + 1 ≤ j / d := by omega
          have := (Nat.le_div_iff_mul_le (show 0 < d by omega)).1 this
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at this
          omega
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hf k (by omega))
          (Nat.pow_le_pow_right (by omega) h3))]
        simp [show ¬ j / d < k + 1 by omega]

theorem pack_mul (d : Nat) (f : Nat → Nat) (c k : Nat) :
    pack d f k * c = pack d (fun i => f i * c) k := by
  induction k with
  | zero => simp [pack]
  | succ k ih => simp only [pack]; rw [Nat.add_mul, ih, Nat.mul_right_comm]

theorem pack_add (d : Nat) (f g : Nat → Nat) (k : Nat) :
    pack d f k + pack d g k = pack d (fun i => f i + g i) k := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    simp only [pack]
    rw [← ih, Nat.add_mul]
    omega

theorem pack_congr (d : Nat) (f g : Nat → Nat) (k : Nat) (h : ∀ i < k, f i = g i) :
    pack d f k = pack d g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pack]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem pack_one_key (d k : Nat) : pack d (fun _ => 1) k * (2 ^ d - 1) + 1 = 2 ^ (d * k) := by
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ d = c + 1 := ⟨2 ^ d - 1, by have := Nat.one_le_two_pow (n := d); omega⟩
  rw [hc, Nat.add_sub_cancel, Nat.pow_mul, hc]
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    simp only [pack]
    rw [Nat.pow_mul, hc, Nat.pow_succ]
    grind

theorem pack_succ_key (d k : Nat) :
    pack d (fun i => i + 1) k * (2 ^ d - 1) + pack d (fun _ => 1) k = k * 2 ^ (d * k) := by
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ d = c + 1 := ⟨2 ^ d - 1, by have := Nat.one_le_two_pow (n := d); omega⟩
  rw [hc, Nat.add_sub_cancel, Nat.pow_mul, hc]
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    simp only [pack]
    rw [Nat.pow_mul, hc, Nat.pow_succ]
    grind

theorem pack_one_eq (d k : Nat) (hd : 1 ≤ d) :
    pack d (fun _ => 1) k = (2 ^ (d * k) - 1) / (2 ^ d - 1) := by
  have h2 : 2 ≤ 2 ^ d := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hd)
  have := pack_one_key d k
  rw [← this, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem pack_succ_eq (d k : Nat) (hd : 1 ≤ d) :
    pack d (fun i => i + 1) k = (k * 2 ^ (d * k) - pack d (fun _ => 1) k) / (2 ^ d - 1) := by
  have h2 : 2 ≤ 2 ^ d := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hd)
  have := pack_succ_key d k
  rw [← this, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

section
variable (d : Nat) (hd : 1 ≤ d) (k : Nat)
include hd

theorem pack_land (f g : Nat → Nat) (hf : ∀ i < k, f i < 2 ^ d) (hg : ∀ i < k, g i < 2 ^ d) :
    pack d f k &&& pack d g k = pack d (fun i => f i &&& g i) k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, testBit_pack d hd f k hf, testBit_pack d hd g k hg,
    testBit_pack d hd _ k (fun i hi => Nat.and_lt_two_pow _ (hg i hi)), Nat.testBit_and]
  cases decide (j / d < k) <;> simp

theorem pack_xor (f g : Nat → Nat) (hf : ∀ i < k, f i < 2 ^ d) (hg : ∀ i < k, g i < 2 ^ d) :
    pack d f k ^^^ pack d g k = pack d (fun i => f i ^^^ g i) k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, testBit_pack d hd f k hf, testBit_pack d hd g k hg,
    testBit_pack d hd _ k (fun i hi => Nat.xor_lt_two_pow (hf i hi) (hg i hi)), Nat.testBit_xor]
  cases decide (j / d < k) <;> simp

/-- Shift every lane right by `s` and keep its low `w` bits. -/
theorem pack_shift_mask (f : Nat → Nat) (hf : ∀ i < k, f i < 2 ^ d) (s w : Nat) (hsw : s + w ≤ d) :
    (pack d f k >>> s) &&& pack d (fun _ => 2 ^ w - 1) k = pack d (fun i => (f i >>> s) &&& (2 ^ w - 1)) k := by
  have hw : 2 ^ w - 1 < 2 ^ d := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w ≤ d by omega)
    have := Nat.one_le_two_pow (n := w)
    omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_pack d hd f k hf,
    testBit_pack d hd _ k (fun _ _ => hw),
    testBit_pack d hd _ k (fun i _ => Nat.and_lt_two_pow _ hw), Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  have hdm := Nat.div_add_mod j d
  have hmd := Nat.mod_lt j (show d > 0 by omega)
  by_cases hj : j % d < w
  · have e1 : (s + j) / d = j / d := by
      rw [show s + j = (s + j % d) + d * (j / d) by omega, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have e2 : (s + j) % d = s + j % d := by
      rw [show s + j = (s + j % d) + d * (j / d) by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [e1, e2]
    simp [hj]
    intro h _; exact h
  · simp [hj]

end


/-! ### The initial row -/

theorem shl_one (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  rw [show Nat.shiftLeft 1 k = 1 <<< k from rfl, Nat.shiftLeft_eq, Nat.one_mul]

/-- The lanes before mixing. -/
def xL (seed i : Nat) : Nat := seed + (i + 1) * 0x9e3779b9
/-- After the first multiply. -/
def yL (seed i : Nat) : Nat :=
  ((xL seed i ^^^ ((xL seed i >>> 16) &&& (2 ^ 32 - 1))) * 0x7feb352d) &&& (2 ^ 32 - 1)
/-- Before the second multiply. -/
def uL (seed i : Nat) : Nat := yL seed i ^^^ ((yL seed i >>> 15) &&& (2 ^ 32 - 1))
/-- The selected output bit (lanes `0` and `1` are cleared). -/
def bL (seed i : Nat) : Nat := if 2 ≤ i ∧ (uL seed i * 0x846ca68b).testBit 31 = true then 1 else 0

theorem and_pow_eq (x k : Nat) : x &&& 2 ^ k = if x.testBit k then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : x.testBit k = true
  · rw [ite_eq_left h, Nat.testBit_two_pow]
    by_cases e : k = j
    · subst e; simp [h]
    · simp [e]
  · rw [ite_eq_right h, Nat.zero_testBit]
    by_cases e : k = j
    · subst e; simp [h]
    · simp [e]

theorem pack_tail (d : Nat) (f : Nat → Nat) (m : Nat) :
    ∀ k, m ≤ k → (∀ i, m ≤ i → i < k → f i = 0) → pack d f k = pack d f m := by
  intro k
  induction k with
  | zero => intro h _; rw [show m = 0 by omega]
  | succ k ih =>
    intro hm h
    rcases Nat.eq_or_lt_of_le hm with e | e
    · rw [e]
    · simp only [pack]
      rw [h k (by omega) (by omega), Nat.zero_mul, Nat.add_zero, ih (by omega) (fun i h1 h2 => h i h1 (by omega))]

theorem pack_mod (d : Nat) (hd : 2 ≤ d) (c : Nat → Nat) (k : Nat) :
    pack d c k % (2 ^ d - 1) = pack 0 c k % (2 ^ d - 1) := by
  have h4 : 4 ≤ 2 ^ d := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hd)
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ d = 1 + m := ⟨2 ^ d - 1, by omega⟩
  have hm' : 2 ^ d - 1 = m := by omega
  have e1 : 2 ^ d % m = 1 := by rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hm']
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pack]
    have e : 2 ^ (d * k) % m = 1 := by
      rw [Nat.pow_mul, Nat.pow_mod, e1, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.add_mod, ih, Nat.mul_mod (c k) (2 ^ (d * k)), e, Nat.mul_one, Nat.mod_mod,
      ← Nat.add_mod, Nat.zero_mul, Nat.pow_zero, Nat.mul_one]

theorem m32_eq : (2 : Nat) ^ 32 - 1 = 4294967295 := by decide

theorem mix_bit (x : Nat) (hx : x < 2 ^ 41) :
    (caMix32 x).testBit 31 =
      (((((x ^^^ ((x >>> 16) &&& (2 ^ 32 - 1))) * 0x7feb352d) &&& (2 ^ 32 - 1)) ^^^
        (((((x ^^^ ((x >>> 16) &&& (2 ^ 32 - 1))) * 0x7feb352d) &&& (2 ^ 32 - 1)) >>> 15) &&&
          (2 ^ 32 - 1))) * 0x846ca68b).testBit 31 := by
  have hx16 : (x >>> 16) &&& (2 ^ 32 - 1) = x >>> 16 := by
    apply Nat.and_two_pow_sub_one_of_lt_two_pow
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega)
  rw [hx16]
  generalize hy : ((x ^^^ (x >>> 16)) * 0x7feb352d) &&& (2 ^ 32 - 1) = y
  have hy' : y < 2 ^ 32 := by rw [← hy]; exact Nat.and_lt_two_pow _ (by decide)
  have hy15 : (y >>> 15) &&& (2 ^ 32 - 1) = y >>> 15 := by
    apply Nat.and_two_pow_sub_one_of_lt_two_pow
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega)
  rw [hy15]
  have hc : caMix32 x = ((((y ^^^ (y >>> 15)) * 0x846ca68b) &&& (2 ^ 32 - 1)) ^^^
      ((((y ^^^ (y >>> 15)) * 0x846ca68b) &&& (2 ^ 32 - 1)) >>> 16)) &&& (2 ^ 32 - 1) := by
    rw [← hy, m32_eq]; rfl
  rw [hc]
  generalize hz : ((y ^^^ (y >>> 15)) * 0x846ca68b) &&& (2 ^ 32 - 1) = z
  have hz' : z < 2 ^ 32 := by rw [← hz]; exact Nat.and_lt_two_pow _ (by decide)
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
    Nat.testBit_lt_two_pow (show z < 2 ^ (16 + 31) by omega), Nat.testBit_two_pow_sub_one, ← hz,
    Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  simp

theorem xL_lt (seed i : Nat) (hs : seed < 2 ^ 32) (hi : i < 256) : xL seed i < 2 ^ 41 := by
  unfold xL; omega

theorem lane_bounds (seed : Nat) (hs : seed < 2 ^ 32) (i : Nat) (hi : i < 256) :
    xL seed i < 2 ^ 257 ∧ yL seed i < 2 ^ 257 ∧ uL seed i < 2 ^ 257 ∧
      (xL seed i ^^^ ((xL seed i >>> 16) &&& (2 ^ 32 - 1))) * 0x7feb352d < 2 ^ 257 ∧
      uL seed i * 0x846ca68b < 2 ^ 257 := by
  have hx := xL_lt seed i hs hi
  have h32 : 2 ^ 32 - 1 < 2 ^ 32 := by decide
  have hm : (xL seed i >>> 16) &&& (2 ^ 32 - 1) < 2 ^ 41 := by
    have := Nat.and_lt_two_pow (xL seed i >>> 16) h32; omega
  have hx1 : xL seed i ^^^ ((xL seed i >>> 16) &&& (2 ^ 32 - 1)) < 2 ^ 41 := Nat.xor_lt_two_pow hx hm
  have hy : yL seed i < 2 ^ 32 := Nat.and_lt_two_pow _ h32
  have hu : uL seed i < 2 ^ 32 := Nat.xor_lt_two_pow hy (Nat.and_lt_two_pow _ h32)
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩


theorem p_add (a b : Nat) : Nat.add a b = a + b := rfl
theorem p_mul (a b : Nat) : Nat.mul a b = a * b := rfl
theorem p_sub (a b : Nat) : Nat.sub a b = a - b := rfl
theorem p_div (a b : Nat) : Nat.div a b = a / b := rfl
theorem p_mod (a b : Nat) : Nat.mod a b = a % b := rfl
theorem p_land (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem p_lor (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem p_xor (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem p_shr (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
theorem p_shl (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl

theorem pack_regroup (f : Nat → Nat) (k : Nat) :
    pack 257 f k = pack 256 (fun i => f i * 2 ^ i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pack]
    rw [ih, Nat.mul_assoc, ← Nat.pow_add, show k + 256 * k = 257 * k by omega]

theorem pack_zero_one (f : Nat → Nat) (k : Nat) : pack 0 (fun i => f i * 2 ^ i) k = pack 1 f k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pack]; rw [ih, Nat.zero_mul, Nat.pow_zero, Nat.mul_one, Nat.one_mul]

theorem bL_lt (seed i : Nat) : bL seed i < 2 := by unfold bL; split <;> omega

theorem initRowCore_eq (P seed : Nat) (hP : P = 2 ^ (257 * 256)) (hs : seed < 2 ^ 32) :
    initRowCore P seed = pack 1 (bL seed) 256 ||| 1 := by
  have hb := lane_bounds seed hs
  have hG : (P - 1) / (2 ^ 257 - 1) = pack 257 (fun _ => 1) 256 := by
    rw [pack_one_eq 257 256 (by decide), hP]
  have hH : (256 * P - pack 257 (fun _ => 1) 256) / (2 ^ 257 - 1) =
      pack 257 (fun i => i + 1) 256 := by
    rw [pack_succ_eq 257 256 (by decide), hP]
  have hX : seed * pack 257 (fun _ => 1) 256 + 0x9e3779b9 * pack 257 (fun i => i + 1) 256 =
      pack 257 (xL seed) 256 := by
    rw [Nat.mul_comm seed, Nat.mul_comm 0x9e3779b9, pack_mul, pack_mul, pack_add]
    apply pack_congr; intro i _; unfold xL; omega
  have hM : 0xffffffff * pack 257 (fun _ => 1) 256 = pack 257 (fun _ => 2 ^ 32 - 1) 256 := by
    rw [Nat.mul_comm, pack_mul]
  have h32 : 2 ^ 32 - 1 < 2 ^ 257 := by decide
  have hY : (((pack 257 (xL seed) 256 ^^^ ((pack 257 (xL seed) 256 >>> 16) &&&
      pack 257 (fun _ => 2 ^ 32 - 1) 256)) * 0x7feb352d) &&& pack 257 (fun _ => 2 ^ 32 - 1) 256) =
      pack 257 (yL seed) 256 := by
    rw [pack_shift_mask 257 (by decide) 256 _ (fun i hi => (hb i hi).1) 16 32 (by decide),
      pack_xor 257 (by decide) 256 _ _ (fun i hi => (hb i hi).1)
        (fun i _ => Nat.lt_of_lt_of_le (Nat.and_lt_two_pow _ (show 2 ^ 32 - 1 < 2 ^ 32 by decide)) (by decide)),
      pack_mul, pack_land 257 (by decide) 256 _ _ (fun i hi => (hb i hi).2.2.2.1) (fun _ _ => h32)]
    rfl
  have hU : pack 257 (yL seed) 256 ^^^ ((pack 257 (yL seed) 256 >>> 15) &&&
      pack 257 (fun _ => 2 ^ 32 - 1) 256) = pack 257 (uL seed) 256 := by
    rw [pack_shift_mask 257 (by decide) 256 _ (fun i hi => (hb i hi).2.1) 15 32 (by decide),
      pack_xor 257 (by decide) 256 _ _ (fun i hi => (hb i hi).2.1)
        (fun i _ => Nat.lt_of_lt_of_le (Nat.and_lt_two_pow _ (show 2 ^ 32 - 1 < 2 ^ 32 by decide)) (by decide))]
    rfl
  have hind : pack 257 (fun _ => 1) 256 - (1 + 2 ^ 257) =
      pack 257 (fun i => if 2 ≤ i then 1 else 0) 256 := by
    have e1 : pack 257 (fun _ => 1) 256 = pack 257 (fun i => if 2 ≤ i then 1 else 0) 256 +
        pack 257 (fun i => if 2 ≤ i then 0 else 1) 256 := by
      rw [pack_add]; apply pack_congr; intro i _; split <;> rfl
    have e2 : pack 257 (fun i => if 2 ≤ i then 0 else 1) 256 = 1 + 2 ^ 257 := by
      rw [pack_tail 257 _ 2 256 (by decide) (fun i h _ => by simp [h])]
      simp [pack]
    omega
  have hV : (pack 257 (uL seed) 256 * 0x846ca68b) &&&
      (0x80000000 * pack 257 (fun i => if 2 ≤ i then 1 else 0) 256) =
      pack 257 (bL seed) 256 * 2 ^ 31 := by
    rw [Nat.mul_comm 0x80000000, pack_mul, pack_mul,
      pack_land 257 (by decide) 256 _ _ (fun i hi => (hb i hi).2.2.2.2)
        (fun i _ => by split <;> decide), pack_mul]
    apply pack_congr
    intro i _
    rw [show (0x80000000 : Nat) = 2 ^ 31 by decide]
    unfold bL
    by_cases h2 : 2 ≤ i
    · rw [ite_eq_left h2, Nat.one_mul, and_pow_eq]
      by_cases h : (uL seed i * 0x846ca68b).testBit 31 = true
      · rw [ite_eq_left h, ite_eq_left ⟨h2, h⟩, Nat.one_mul]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2), Nat.zero_mul]
    · rw [ite_eq_right h2, ite_eq_right (fun h' => h2 h'.1)]
      simp
  have hlt : pack 1 (bL seed) 256 < 2 ^ 256 - 1 := by
    have h1 := pack_lt 1 (bL seed) 256 (fun i _ => bL_lt seed i)
    have h0 : (pack 1 (bL seed) 256).testBit 0 = false := by
      rw [testBit_pack 1 (by decide) _ 256 (fun i _ => bL_lt seed i)]
      simp [bL]
    have hne : pack 1 (bL seed) 256 ≠ 2 ^ 256 - 1 := by
      intro h; rw [h] at h0; exact absurd h0 (by decide)
    simp only [Nat.one_mul] at h1
    omega
  have hK : (pack 257 (bL seed) 256 * 2 ^ 31) >>> 31 = pack 257 (bL seed) 256 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hR : pack 257 (bL seed) 256 % (2 ^ 256 - 1) = pack 1 (bL seed) 256 := by
    rw [pack_regroup, pack_mod 256 (by decide), pack_zero_one, Nat.mod_eq_of_lt hlt]
  unfold initRowCore
  dsimp only
  simp only [shl_one, p_add, p_mul, p_sub, p_div, p_mod, p_land, p_lor, p_xor, p_shr]
  rw [hG, hH, hX, hM, hY, hU, hind, hV, hK, hR]


/-! ### The row and its evolution -/

theorem testBit_encodeRow (row : List Bool) (i : Nat) :
    (encodeRow row).testBit i = row.getD i false := by
  induction row generalizing i with
  | nil => simp [encodeRow]
  | cons b bs ih =>
    have hrec : encodeRow (b :: bs) = 2 * encodeRow bs + (if b then 1 else 0) := rfl
    cases i with
    | zero => rw [hrec]; cases b <;> simp [Nat.testBit_zero] <;> omega
    | succ j =>
      rw [hrec, Nat.testBit_succ]
      have : (2 * encodeRow bs + (if b then 1 else 0)) / 2 = encodeRow bs := by
        cases b <;> simp <;> omega
      rw [this, ih]; rfl

theorem encodeRow_lt' (row : List Bool) : encodeRow row < 2 ^ row.length := by
  induction row with
  | nil => simp [encodeRow]
  | cons b bs ih =>
    have hrec : encodeRow (b :: bs) = 2 * encodeRow bs + (if b then 1 else 0) := rfl
    rw [hrec, List.length_cons, Nat.pow_succ]; split <;> omega

@[simp] theorem length_stepRow (row : List Bool) : (stepRow row).length = row.length := by
  simp [stepRow]

theorem getD_stepRow (row : List Bool) (i : Nat) :
    (stepRow row).getD i false =
      if i < row.length then
        rule110 (row.getD ((i + row.length - 1) % row.length) false)
                (row.getD i false) (row.getD ((i + 1) % row.length) false)
      else false := by
  by_cases h : i < row.length
  · rw [List.getD_eq_getElem?_getD]; simp [stepRow, h]
  · have hlen : (stepRow row).length ≤ i := by rw [length_stepRow]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none, ite_eq_right h]

theorem iterRow_succ' (s : Nat) : ∀ row, iterRow (s + 1) row = stepRow (iterRow s row) := by
  induction s with
  | zero => intro row; rfl
  | succ s ih => intro row; show iterRow (s + 1) (stepRow row) = _; rw [ih]; rfl

theorem length_iterRow (s : Nat) : ∀ row, (iterRow s row).length = row.length := by
  induction s with
  | zero => intro row; rfl
  | succ s ih => intro row; show (iterRow s (stepRow row)).length = _; rw [ih, length_stepRow]

theorem rule110_eq (l c r : Bool) : rule110 l c r = ((c ^^ r) || (c ^^ (c && l))) := by
  cases l <;> cases c <;> cases r <;> rfl

/-- One step on the replicated row: with `U = T ^^^ (T >>> 1)` (bit `p` is `c ^^ r`), the new bit
is `(c ^^ r) || (c && !l) = U_p || (c && U_(p-1))`, five operations (differs from Rule 110 only at
bit 0, which the replicated row never reads). -/
def stepT (T : Nat) : Nat := let U := T ^^^ (T >>> 1); U ||| (T &&& (U <<< 1))

theorem evolve_succ (f T : Nat) : evolve (f + 1) T = evolve f (stepT T) := rfl

theorem evolve_succ' (s : Nat) : ∀ T, evolve (s + 1) T = stepT (evolve s T) := by
  induction s with
  | zero => intro T; rfl
  | succ s ih => intro T; rw [evolve_succ, ih, ← evolve_succ]

theorem testBit_stepT (T p : Nat) (hp : 1 ≤ p) :
    (stepT T).testBit p = rule110 (T.testBit (p - 1)) (T.testBit p) (T.testBit (p + 1)) := by
  unfold stepT
  simp only []
  rw [rule110_eq, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_comm 1 p,
    show 1 + (p - 1) = p by omega]
  simp only [decide_eq_true hp, Bool.true_and]
  cases T.testBit (p - 1) <;> cases T.testBit p <;> cases T.testBit (p + 1) <;> rfl

section
variable (row : List Bool) (hrow : row.length = 256)
include hrow

theorem rowBit_succ (s i : Nat) :
    (encodeRow (iterRow (s + 1) row)).testBit i =
      (decide (i < 256) && rule110 ((encodeRow (iterRow s row)).testBit ((i + 255) % 256))
        ((encodeRow (iterRow s row)).testBit i) ((encodeRow (iterRow s row)).testBit ((i + 1) % 256))) := by
  rw [iterRow_succ', testBit_encodeRow, getD_stepRow, length_iterRow, hrow, testBit_encodeRow,
    testBit_encodeRow, testBit_encodeRow]
  by_cases hi : i < 256
  · simp [hi, show i + 256 - 1 = i + 255 by omega]
  · simp [hi]

theorem evolve_spec (m : Nat) :
    ∀ s p, s ≤ p → p + s < 256 * m →
      (evolve s (pack 256 (fun _ => encodeRow row) m)).testBit p =
        (encodeRow (iterRow s row)).testBit (p % 256) := by
  have hlt : encodeRow row < 2 ^ 256 := hrow ▸ encodeRow_lt' row
  intro s
  induction s with
  | zero =>
    intro p _ hp
    rw [show evolve 0 (pack 256 (fun _ => encodeRow row) m) = pack 256 (fun _ => encodeRow row) m from rfl,
      testBit_pack 256 (by decide) _ m (fun _ _ => hlt)]
    have : p / 256 < m := (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [Nat.mul_comm]; omega)
    simp [this]
    rfl
  | succ s ih =>
    intro p h1 h2
    rw [evolve_succ', testBit_stepT _ _ (by omega), ih p (by omega) (by omega), ih (p + 1) (by omega) (by omega),
      ih (p - 1) (by omega) (by omega), rowBit_succ row hrow, decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,
      show (p - 1) % 256 = (p % 256 + 255) % 256 by omega, show (p + 1) % 256 = (p % 256 + 1) % 256 by omega]

end

theorem initRowFor_getD (seed j : Nat) :
    (initRowFor seed).getD j false =
      (decide (j < 256) && (j == 0 || (decide (2 ≤ j) && (caMix32 (seed + (j + 1) * 0x9e3779b9)).testBit 31))) := by
  unfold initRowFor ruleWidth
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < 256
  · simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
    by_cases h0 : j = 0
    · subst h0; rfl
    · by_cases h1 : j = 1
      · subst h1; rfl
      · simp [h0, h1, hj, show 2 ≤ j by omega]
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [hj]

theorem initRow_spec (seed : Nat) (hs : seed < 2 ^ 32) : initRow seed = encodeRow (initRowFor seed) := by
  unfold initRow
  rw [shl_one, initRowCore_eq _ seed (by rfl) hs]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_encodeRow, initRowFor_getD, Nat.testBit_or,
    testBit_pack 1 (by decide) _ 256 (fun i _ => bL_lt seed i), Nat.div_one, Nat.mod_one]
  have one_bit : (1 : Nat).testBit j = decide (j = 0) := by
    cases j with
    | zero => rfl
    | succ j => simp [Nat.testBit_succ]
  rw [one_bit]
  by_cases hj : j < 256
  · have hmix : (caMix32 (seed + (j + 1) * 0x9e3779b9)).testBit 31 = (uL seed j * 0x846ca68b).testBit 31 := by
      unfold uL yL; exact mix_bit _ (xL_lt seed j hs hj)
    rw [hmix]
    unfold bL
    by_cases h0 : j = 0
    · subst h0; simp
    · by_cases h2 : 2 ≤ j
      · by_cases hb : (uL seed j * 0x846ca68b).testBit 31 = true
        · simp [hj, h0, h2, hb]
        · simp [hj, h0, h2, hb]
      · have : j = 1 := by omega
        subst this; simp
  · simp [hj, show j ≠ 0 by omega]


theorem length_initRowFor (seed : Nat) : (initRowFor seed).length = 256 := by
  simp [initRowFor, ruleWidth]

theorem implRef_correct : ∀ n, implRef n = caSpecN n := by
  intro n
  have hs : n &&& 0xffffffff < 2 ^ 32 := Nat.and_lt_two_pow _ (by decide)
  have e : implRef n = (evolve (n >>> 32) (initRow (n &&& 0xffffffff) *
      ((2 ^ (256 * (2 * ((n >>> 32) / 256 + 1) + 1)) - 1) / (2 ^ 256 - 1))) >>>
        (256 * ((n >>> 32) / 256 + 1))) &&& (2 ^ 256 - 1) := by
    unfold implRef
    dsimp only
    simp only [shl_one]
    rfl
  rw [e]
  unfold caSpecN caSteps caSeed
  generalize n >>> 32 = t
  generalize n &&& 0xffffffff = seed at hs ⊢
  generalize hq : t / 256 + 1 = q
  have htq : t < 256 * q := by omega
  have hrow := length_initRowFor seed
  rw [← pack_one_eq 256 (2 * q + 1) (by decide), Nat.mul_comm, pack_mul, initRow_spec seed hs]
  rw [show (fun _ => 1 * encodeRow (initRowFor seed)) = (fun _ => encodeRow (initRowFor seed)) by
    funext _; rw [Nat.one_mul]]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 256
  · rw [evolve_spec (initRowFor seed) hrow (2 * q + 1) t (256 * q + i) (by omega) (by omega),
      show (256 * q + i) % 256 = i by omega]
    simp [hi]
  · have hlt := encodeRow_lt' (iterRow t (initRowFor seed))
    rw [length_iterRow, hrow] at hlt
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [hi]


/-! ### Lemmas for the permuted 65-bit lanes -/

/-- Cell index held by lane `l`. -/
def sig (l : Nat) : Nat := 65 * l % 256

theorem pack_single (d m : Nat) : ∀ k, m < k →
    pack d (fun i => if i = m then 1 else 0) k = 2 ^ (d * m) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro h
    simp only [pack]
    rcases Nat.lt_or_ge m k with hm | hm
    · rw [ih hm, ite_eq_right (by omega)]; simp
    · have e : m = k := by omega
      subst e
      rw [ite_eq_left rfl, Nat.one_mul,
        pack_tail d _ 0 m (by omega) (fun i _ h2 => by rw [ite_eq_right (by omega)])]
      simp [pack]

/-- Lanewise `(x ^^^ (x >>> s)) &&& (2^w - 1)`. -/
theorem pack_xorshr_mask (d : Nat) (hd : 1 ≤ d) (k : Nat) (f : Nat → Nat)
    (hf : ∀ i < k, f i < 2 ^ d) (s w : Nat) (hsw : s + w ≤ d) (hw : w ≤ d) :
    (pack d f k ^^^ (pack d f k >>> s)) &&& pack d (fun _ => 2 ^ w - 1) k =
      pack d (fun i => (f i ^^^ (f i >>> s)) &&& (2 ^ w - 1)) k := by
  have hw' : 2 ^ w - 1 < 2 ^ d := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw
    have := Nat.one_le_two_pow (n := w)
    omega
  rw [Nat.and_xor_distrib_right, pack_land d hd k f _ hf (fun _ _ => hw'),
    pack_shift_mask d hd k f hf s w hsw,
    pack_xor d hd k _ _ (fun i _ => Nat.and_lt_two_pow _ hw')
      (fun i _ => Nat.and_lt_two_pow _ hw')]
  apply pack_congr; intro i _
  rw [Nat.and_xor_distrib_right]

theorem pow_mod_rep (a : Nat) : 2 ^ a % (2 ^ 256 - 1) = 2 ^ (a % 256) % (2 ^ 256 - 1) := by
  have e1 : (2 : Nat) ^ 256 % (2 ^ 256 - 1) = 1 := by decide
  conv => lhs; rw [← Nat.div_add_mod a 256, Nat.pow_add, Nat.pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, e1, Nat.one_pow, Nat.one_mod, Nat.one_mul, Nat.mod_mod]

/-- Sum of `c i * 2^(d i mod 256)`. -/
def psum (d : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => psum d c k + c k * 2 ^ (d * k % 256)

theorem pack_mod_rep (d : Nat) (c : Nat → Nat) (k : Nat) :
    pack d c k % (2 ^ 256 - 1) = psum d c k % (2 ^ 256 - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pack, psum]
    rw [Nat.add_mod, ih, Nat.mul_mod, pow_mod_rep, ← Nat.mul_mod, ← Nat.add_mod]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psum_perm (c : Nat → Nat) :
    psum 65 c 256 = pack 1 (fun j => c (193 * j % 256)) 256 := by
  simp only [psum, pack, Nat.reduceMul, Nat.reduceMod, Nat.reducePow, Nat.zero_add]
  ac_rfl

set_option maxRecDepth 100000 in
theorem sig_inv : ∀ j < 256, sig (193 * j % 256) = j := by
  unfold sig; decide

theorem sig_lt (l : Nat) : sig l < 256 := Nat.mod_lt _ (by decide)

/-- Raw output bit of cell `c` (no special cases). -/
def rawB (seed c : Nat) : Nat := if (uL seed c * 0x846ca68b).testBit 31 then 1 else 0

theorem xL_sig_lt (seed l : Nat) (hs : seed < 2 ^ 32) : xL seed (sig l) < 2 ^ 41 :=
  xL_lt seed _ hs (sig_lt l)

theorem yL_alt (x : Nat) :
    (((x ^^^ (x >>> 16)) &&& (2 ^ 32 - 1)) * 0x7feb352d) &&& (2 ^ 32 - 1) =
      ((x ^^^ ((x >>> 16) &&& (2 ^ 32 - 1))) * 0x7feb352d) &&& (2 ^ 32 - 1) := by
  simp only [Nat.and_two_pow_sub_one_eq_mod]
  have e : (x ^^^ ((x >>> 16) % 2 ^ 32)) % 2 ^ 32 = (x ^^^ (x >>> 16)) % 2 ^ 32 := by
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor]
    by_cases h : j < 32 <;> simp [h]
  rw [← e, Nat.mod_mul_mod]

theorem uL_alt (y : Nat) (hy : y < 2 ^ 32) :
    (y ^^^ (y >>> 15)) &&& (2 ^ 32 - 1) = y ^^^ ((y >>> 15) &&& (2 ^ 32 - 1)) := by
  have h1 : y >>> 15 < 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hy
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.xor_lt_two_pow hy h1),
    Nat.and_two_pow_sub_one_of_lt_two_pow h1]

/-! ## Proof of the rotated two-copy design -/

/-! ### The 4-op step: `x - h = W ^^^ ((W &&& h) <<< 1)` for `x = W ^^^ h`, `h = W >>> 1` -/

theorem add_eq_or_of_and (a b : Nat) (h : a &&& b = 0) : a + b = a ||| b := by
  have ha : a < 2 ^ (a + b) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : b < 2 ^ (a + b) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  have hx : (BitVec.ofNat (a + b) a &&& BitVec.ofNat (a + b) b) = 0#(a + b) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb, h]; rfl
  have e := BitVec.toNat_add_of_and_eq_zero hx
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hx, BitVec.toNat_or, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
  omega

theorem submask_add (a b : Nat) (h : a &&& b = b) : (a ^^^ b) + b = a := by
  have hb : ∀ j, b.testBit j = true → a.testBit j = true := by
    intro j hj
    have := congrArg (fun x => x.testBit j) h
    simp only [Nat.testBit_and] at this
    rw [hj] at this; cases ha : a.testBit j <;> simp_all
  rw [add_eq_or_of_and]
  · apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_or, Nat.testBit_xor]
    have := hb j
    cases ha : a.testBit j <;> cases hb' : b.testBit j <;> simp_all
  · apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    have := hb j
    cases ha : a.testBit j <;> cases hb' : b.testBit j <;> simp_all

theorem sub_submask (a b : Nat) (h : a &&& b = b) : a - b = a ^^^ b := by
  have := submask_add a b h; omega

theorem step_sub (W : Nat) :
    (W ^^^ (W >>> 1)) - (W >>> 1) = W ^^^ ((W &&& (W >>> 1)) <<< 1) := by
  generalize hh : W >>> 1 = h
  have hc1 : (W ^^^ (W &&& h)) + (W &&& h) = W := by
    apply submask_add
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_and]; cases W.testBit j <;> cases h.testBit j <;> rfl
  have hc2 : (h ^^^ (W &&& h)) + (W &&& h) = h := by
    apply submask_add
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_and]; cases W.testBit j <;> cases h.testBit j <;> rfl
  have hx : W ^^^ h = (W ^^^ (W &&& h)) + (h ^^^ (W &&& h)) := by
    rw [add_eq_or_of_and]
    · apply Nat.eq_of_testBit_eq; intro j
      simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
      cases W.testBit j <;> cases h.testBit j <;> rfl
    · apply Nat.eq_of_testBit_eq; intro j
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases W.testBit j <;> cases h.testBit j <;> rfl
  have hsub : (W &&& h) <<< 1 ≤ W := by
    have : W &&& ((W &&& h) <<< 1) = (W &&& h) <<< 1 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and, ← hh, Nat.testBit_shiftRight]
      by_cases hj : j ≥ 1
      · simp only [hj, decide_true, Bool.true_and, show 1 + (j - 1) = j by omega]
        cases W.testBit j <;> cases W.testBit (j - 1) <;> rfl
      · simp [hj]
    rw [← this]; exact Nat.and_le_left
  have e2 : (W &&& h) <<< 1 = 2 * (W &&& h) := by rw [Nat.shiftLeft_eq]; omega
  rw [← sub_submask W ((W &&& h) <<< 1)]
  · omega
  · apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and, ← hh, Nat.testBit_shiftRight]
    by_cases hj : j ≥ 1
    · simp only [hj, decide_true, Bool.true_and, show 1 + (j - 1) = j by omega]
      cases W.testBit j <;> cases W.testBit (j - 1) <;> rfl
    · simp [hj]


theorem testBit_step4 (W p : Nat) (hp : 1 ≤ p) :
    (step4 W).testBit p = rule110 (W.testBit (p - 1)) (W.testBit p) (W.testBit (p + 1)) := by
  have e : step4 W = (W ^^^ (W >>> 1)) ||| (W ^^^ ((W &&& (W >>> 1)) <<< 1)) := by
    unfold step4; dsimp only; rw [p_shr, p_xor, p_lor, p_sub, step_sub]
  rw [e, rule110_eq, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_comm 1 p,
    show 1 + (p - 1) = p by omega]
  simp only [decide_eq_true hp, Bool.true_and]
  cases W.testBit (p - 1) <;> cases W.testBit p <;> cases W.testBit (p + 1) <;> rfl

theorem evolve4_succ (f T : Nat) : evolve4 (f + 1) T = evolve4 f (step4 T) := rfl

theorem evolve4_succ' (s : Nat) : ∀ T, evolve4 (s + 1) T = step4 (evolve4 s T) := by
  induction s with
  | zero => intro T; rfl
  | succ s ih => intro T; rw [evolve4_succ, ih, ← evolve4_succ]

/-- Evolution of a row laid out with offset `o` (bit `p` holds cell `(p + o) mod 256`) on the
first `N` bits: bit `p` is exact while `s ≤ p` and `p + s < N`. -/
theorem evolve4_spec (row : List Bool) (hrow : row.length = 256) (o N T : Nat)
    (hT : ∀ p < N, T.testBit p = (encodeRow row).testBit ((p + o) % 256)) :
    ∀ s p, s ≤ p → p + s < N →
      (evolve4 s T).testBit p = (encodeRow (iterRow s row)).testBit ((p + o) % 256) := by
  intro s
  induction s with
  | zero => intro p _ hp; exact hT p (by omega)
  | succ s ih =>
    intro p h1 h2
    rw [evolve4_succ', testBit_step4 _ _ (by omega), ih p (by omega) (by omega),
      ih (p + 1) (by omega) (by omega), ih (p - 1) (by omega) (by omega), rowBit_succ row hrow,
      decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,
      show (p - 1 + o) % 256 = ((p + o) % 256 + 255) % 256 by omega,
      show (p + 1 + o) % 256 = ((p + o) % 256 + 1) % 256 by omega]

/-! ### Rotation by 31 through the fold -/

theorem rot_mod (r : Nat) (hr : r < 2 ^ 256 - 1) :
    r * 2 ^ 31 % (2 ^ 256 - 1) = 2 ^ 31 * (r % 2 ^ 225) + r / 2 ^ 225 := by
  have hd := Nat.div_add_mod r (2 ^ 225)
  have hm := Nat.mod_lt r (show 2 ^ 225 > 0 from Nat.two_pow_pos _)
  generalize r / 2 ^ 225 = q at hd ⊢
  generalize r % 2 ^ 225 = m at hd hm ⊢
  subst hd
  have e : (2 ^ 225 * q + m) * 2 ^ 31 = (2 ^ 31 * m + q) + q * (2 ^ 256 - 1) := by
    rw [Nat.add_mul, Nat.mul_comm (2 ^ 225) q, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm m,
      Nat.mul_sub, Nat.mul_one]
    have : q ≤ q * 2 ^ 256 := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  have hq : q < 2 ^ 31 := by
    have : 2 ^ 225 * q < 2 ^ 225 * 2 ^ 31 := by
      rw [← Nat.pow_add]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
  have h1 : m ≤ 2 ^ 225 - 1 := by omega
  have h2 : q ≤ 2 ^ 31 - 1 := by omega
  have h3 : 2 ^ 31 * m ≤ 2 ^ 31 * (2 ^ 225 - 1) := Nat.mul_le_mul_left _ h1
  have h4 : (2 : Nat) ^ 31 * (2 ^ 225 - 1) = 2 ^ 256 - 2 ^ 31 := by decide
  by_cases hmax : m = 2 ^ 225 - 1
  · subst hmax
    have : q ≠ 2 ^ 31 - 1 := by
      intro hq'; subst hq'; exact absurd hr (by decide)
    omega
  · have h5 : 2 ^ 31 * m < 2 ^ 31 * (2 ^ 225 - 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    omega

theorem rot_lt (r : Nat) (hr : r < 2 ^ 256) : r / 2 ^ 225 < 2 ^ 31 := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
  rw [← Nat.pow_add]; exact hr

theorem rot_bit (r j : Nat) (hr' : r < 2 ^ 256) (hj : j < 256) :
    (2 ^ 31 * (r % 2 ^ 225) + r / 2 ^ 225).testBit j = r.testBit ((j + 225) % 256) := by
  have hr := rot_lt r hr'
  rw [Nat.testBit_two_pow_mul_add _ hr]
  by_cases h : j < 31
  · rw [ite_eq_left h, Nat.testBit_div_two_pow, show (j + 225) % 256 = j + 225 by omega]
  · rw [ite_eq_right h, Nat.testBit_mod_two_pow, show (j + 225) % 256 = j - 31 by omega]
    simp; omega

/-- The two-copy window at offset 31 is exact for `t ≤ 31`. -/
theorem window (row : List Bool) (hrow : row.length = 256) (hr : encodeRow row < 2 ^ 256 - 1)
    (t : Nat) (ht : t ≤ 31) :
    (evolve4 t (encodeRow row * 2 ^ 31 % (2 ^ 256 - 1) * (1 + 2 ^ 256)) >>> 31) &&& (2 ^ 256 - 1) =
      encodeRow (iterRow t row) := by
  rw [rot_mod _ hr]
  have hq := rot_lt (encodeRow row) (by omega)
  generalize hs : 2 ^ 31 * (encodeRow row % 2 ^ 225) + encodeRow row / 2 ^ 225 = s
  have hsb : ∀ j < 256, s.testBit j = (encodeRow row).testBit ((j + 225) % 256) := by
    intro j hj; rw [← hs]; exact rot_bit _ j (by omega) hj
  have hslt : s < 2 ^ 256 := by
    have := rot_mod _ hr
    rw [hs] at this
    rw [← this]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.sub_le _ _)
  have hT : ∀ p < 512, (s * (1 + 2 ^ 256)).testBit p = (encodeRow row).testBit ((p + 225) % 256) := by
    intro p hp
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hslt]
    by_cases h : p < 256
    · rw [ite_eq_left h, hsb p h]
    · rw [ite_eq_right h, hsb (p - 256) (by omega), show (p - 256 + 225) % 256 = (p + 225) % 256 by omega]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 256
  · rw [evolve4_spec row hrow 225 512 _ hT t (31 + i) (by omega) (by omega),
      show (31 + i + 225) % 256 = i by omega]
    simp [hi]
  · have hlt := encodeRow_lt' (iterRow t row)
    rw [length_iterRow, hrow] at hlt
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [hi]

/-! ### The seeded row with a constant lane -/

def aF (x : Nat) : Nat := (x ^^^ (x >>> 16)) &&& (2 ^ 32 - 1)
def yF (x : Nat) : Nat := (aF x * 0x7feb352d) &&& (2 ^ 32 - 1)
def uF (x : Nat) : Nat := (yF x ^^^ (yF x >>> 15)) &&& (2 ^ 32 - 1)
def rbF (x : Nat) : Nat := if (uF x * 0x846ca68b).testBit 31 then 1 else 0
/-- Lane `l` input: lane 0 is the constant 2 (cell 0), lane `l ≥ 1` holds cell `sig l`. -/
def laneF (seed l : Nat) : Nat := if l = 0 then 2 else xL seed (sig l)
/-- The row's bits. -/
def gR (seed j : Nat) : Nat := if j = 0 then 1 else if j = 1 then 0 else rawB seed j

theorem uF_lt (x : Nat) : uF x < 2 ^ 32 := Nat.and_lt_two_pow _ (by decide)

theorem yF_xL (seed c : Nat) : yF (xL seed c) = yL seed c := by
  unfold yF aF yL; exact yL_alt _

theorem uF_xL (seed c : Nat) : uF (xL seed c) = uL seed c := by
  unfold uF uL; rw [yF_xL]; exact uL_alt _ (Nat.and_lt_two_pow _ (by decide))

theorem rbF_two : rbF 2 = 1 := by decide

theorem rbF_xL (seed c : Nat) : rbF (xL seed c) = rawB seed c := by
  unfold rbF rawB; rw [uF_xL]

theorem gR_lt2 (seed j : Nat) : gR seed j < 2 := by
  unfold gR rawB; split; omega; split; omega; split <;> omega

theorem gR_row (seed : Nat) (hs : seed < 2 ^ 32) : pack 1 (gR seed) 256 = encodeRow (initRowFor seed) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_encodeRow, initRowFor_getD, testBit_pack 1 (by decide) _ 256 (fun i _ => gR_lt2 seed i),
    Nat.div_one, Nat.mod_one]
  by_cases hj : j < 256
  · have hmix : (caMix32 (seed + (j + 1) * 0x9e3779b9)).testBit 31 = (uL seed j * 0x846ca68b).testBit 31 := by
      unfold uL yL; exact mix_bit _ (xL_lt seed j hs hj)
    rw [hmix]
    unfold gR rawB
    by_cases h0 : j = 0
    · subst h0; simp
    · by_cases h1 : j = 1
      · subst h1; simp
      · rw [ite_eq_right h0, ite_eq_right h1]
        by_cases hb : (uL seed j * 0x846ca68b).testBit 31 = true
        · simp [hj, h0, hb, show 2 ≤ j by omega]
        · simp [hj, h0, hb]
  · simp [hj]

theorem initRowFor_lt (seed : Nat) : encodeRow (initRowFor seed) < 2 ^ 256 - 1 := by
  have h1 := encodeRow_lt' (initRowFor seed)
  rw [length_initRowFor] at h1
  have h0 : (encodeRow (initRowFor seed)).testBit 1 = false := by
    rw [testBit_encodeRow, initRowFor_getD]; rfl
  have hne : encodeRow (initRowFor seed) ≠ 2 ^ 256 - 1 := by
    intro h; rw [h] at h0; exact absurd h0 (by decide)
  omega

theorem coreRot_eq (t seed : Nat) (hs : seed < 2 ^ 32) :
    coreRot t seed =
      (evolve4 t (pack 1 (gR seed) 256 * 2 ^ 31 % (2 ^ 256 - 1) * (1 + 2 ^ 256)) >>> 31) &&& (2 ^ 256 - 1) := by
  have hd : (1 : Nat) ≤ 65 := by decide
  have h32 : (2 : Nat) ^ 32 - 1 < 2 ^ 65 := by decide
  have hG : (2 ^ (65 * 256) - 1) / (2 ^ 65 - 1) = pack 65 (fun _ => 1) 256 := by
    rw [pack_one_eq 65 256 hd]
  have hH : (256 * 2 ^ (65 * 256) - pack 65 (fun _ => 1) 256) / (2 ^ 65 - 1) =
      pack 65 (fun i => i + 1) 256 := by
    rw [pack_succ_eq 65 256 hd]
  have hHG : pack 65 (fun i => i + 1) 256 - pack 65 (fun _ => 1) 256 = pack 65 (fun i => i) 256 := by
    rw [← pack_add]; omega
  have hQ : 0x9e3779b9 * (65 * pack 65 (fun i => i) 256 &&& 255 * pack 65 (fun _ => 1) 256) =
      pack 65 (fun l => sig l * 0x9e3779b9) 256 := by
    rw [Nat.mul_comm 65, Nat.mul_comm 255, pack_mul, pack_mul,
      pack_land 65 hd 256 _ _ (fun i hi => by omega) (fun _ _ => by decide),
      Nat.mul_comm, pack_mul]
    apply pack_congr; intro i _
    rw [Nat.one_mul, show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mul_comm i 65]
    rfl
  have hGm : pack 65 (fun _ => 1) 256 - 1 = pack 65 (fun l => if l = 0 then 0 else 1) 256 := by
    have e1 : pack 65 (fun _ => 1) 256 = pack 65 (fun l => if l = 0 then 0 else 1) 256 +
        pack 65 (fun i => if i = 0 then 1 else 0) 256 := by
      rw [pack_add]; apply pack_congr; intro i _; split <;> rfl
    rw [e1, pack_single 65 0 256 (by decide)]
    simp
  have h2 : pack 65 (fun l => if l = 0 then 1 else 0) 256 * 2 = 2 := by
    rw [pack_single 65 0 256 (by decide)]
  have hX : seed * pack 65 (fun l => if l = 0 then 0 else 1) 256 +
      (pack 65 (fun l => sig l * 0x9e3779b9) 256 + 0x9e3779b9 * pack 65 (fun l => if l = 0 then 0 else 1) 256 + 2) =
      pack 65 (laneF seed) 256 := by
    rw [← h2, Nat.mul_comm seed, Nat.mul_comm 0x9e3779b9, pack_mul, pack_mul, pack_mul, pack_add,
      pack_add, pack_add]
    apply pack_congr; intro i _
    unfold laneF xL
    by_cases h : i = 0
    · subst h; simp [sig]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; omega
  have hM : 0xffffffff * pack 65 (fun _ => 1) 256 = pack 65 (fun _ => 2 ^ 32 - 1) 256 := by
    rw [Nat.mul_comm, pack_mul]
  have hxb : ∀ i < 256, laneF seed i < 2 ^ 65 := by
    intro i _
    unfold laneF
    split
    · decide
    · exact Nat.lt_of_lt_of_le (xL_sig_lt seed i hs) (by decide)
  have hA : (pack 65 (laneF seed) 256 ^^^ (pack 65 (laneF seed) 256 >>> 16)) &&&
      pack 65 (fun _ => 2 ^ 32 - 1) 256 = pack 65 (fun l => aF (laneF seed l)) 256 :=
    pack_xorshr_mask 65 hd 256 _ hxb 16 32 (by decide) (by decide)
  have hY : (pack 65 (fun l => aF (laneF seed l)) 256 * 0x7feb352d) &&& pack 65 (fun _ => 2 ^ 32 - 1) 256 =
      pack 65 (fun l => yF (laneF seed l)) 256 := by
    rw [pack_mul, pack_land 65 hd 256 _ _
      (fun i _ => by
        have : aF (laneF seed i) < 2 ^ 32 := Nat.and_lt_two_pow _ (by decide)
        omega) (fun _ _ => h32)]
    rfl
  have hyb : ∀ i < 256, yF (laneF seed i) < 2 ^ 65 := fun i _ =>
    Nat.lt_of_lt_of_le (Nat.and_lt_two_pow _ (show 2 ^ 32 - 1 < 2 ^ 32 by decide)) (by decide)
  have hU : (pack 65 (fun l => yF (laneF seed l)) 256 ^^^ (pack 65 (fun l => yF (laneF seed l)) 256 >>> 15)) &&&
      pack 65 (fun _ => 2 ^ 32 - 1) 256 = pack 65 (fun l => uF (laneF seed l)) 256 :=
    pack_xorshr_mask 65 hd 256 _ hyb 15 32 (by decide) (by decide)
  have hmask : pack 65 (fun _ => 1) 256 - 2 ^ (65 * 193) = pack 65 (fun i => if i = 193 then 0 else 1) 256 := by
    have e1 : pack 65 (fun _ => 1) 256 = pack 65 (fun i => if i = 193 then 0 else 1) 256 +
        pack 65 (fun i => if i = 193 then 1 else 0) 256 := by
      rw [pack_add]; apply pack_congr; intro i _; split <;> rfl
    rw [e1, pack_single 65 193 256 (by decide)]; omega
  have hV : (pack 65 (fun l => uF (laneF seed l)) 256 * 0x846ca68b) &&&
      (0x80000000 * pack 65 (fun i => if i = 193 then 0 else 1) 256) =
      pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 * 2 ^ 31 := by
    rw [Nat.mul_comm 0x80000000, pack_mul, pack_mul,
      pack_land 65 hd 256 _ _ (fun i _ => by have := uF_lt (laneF seed i); omega)
        (fun i _ => by split <;> decide), pack_mul]
    apply pack_congr; intro i _
    rw [show (0x80000000 : Nat) = 2 ^ 31 by decide]
    unfold rbF
    by_cases h : i = 193
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right h, Nat.one_mul, and_pow_eq]
      split <;> simp
  have hgath : pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 % (2 ^ 256 - 1) =
      pack 1 (gR seed) 256 := by
    have hlt : pack 1 (gR seed) 256 < 2 ^ 256 - 1 := by
      have := initRowFor_lt seed; rwa [← gR_row seed hs] at this
    have hcell : ∀ j < 256, (fun l => if l = 193 then 0 else rbF (laneF seed l)) (193 * j % 256) = gR seed j := by
      intro j hj
      dsimp only
      have hsig := sig_inv j hj
      generalize hl : 193 * j % 256 = l at hsig
      unfold gR
      by_cases h0 : j = 0
      · subst h0
        have : l = 0 := by rw [← hl]
        subst this; simp [laneF, rbF_two]
      · by_cases h1 : j = 1
        · subst h1
          have : l = 193 := by rw [← hl]
          subst this; simp
        · have hl193 : l ≠ 193 := by intro h; subst h; exact h1 (by rw [← hsig]; decide)
          have hl0 : l ≠ 0 := by intro h; subst h; exact h0 (by rw [← hsig]; decide)
          rw [ite_eq_right hl193, ite_eq_right h0, ite_eq_right h1]
          unfold laneF
          rw [ite_eq_right hl0, hsig, rbF_xL]
    have hc : pack 1 (fun j => (fun l => if l = 193 then 0 else rbF (laneF seed l)) (193 * j % 256)) 256 =
        pack 1 (gR seed) 256 := by
      apply pack_congr; intro j hj
      exact hcell j hj
    rw [pack_mod_rep, psum_perm, hc, Nat.mod_eq_of_lt hlt]
  have hmod : pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 * 2 ^ 31 % (2 ^ 256 - 1) =
      pack 1 (gR seed) 256 * 2 ^ 31 % (2 ^ 256 - 1) := by
    rw [Nat.mul_mod, hgath, Nat.mul_mod (pack 1 (gR seed) 256), Nat.mod_mod]
  unfold coreRot
  dsimp only
  simp only [shl_one, p_add, p_mul, p_sub, p_div, p_mod, p_land, p_lor, p_xor, p_shr]
  rw [Nat.mul_comm 2146121005, Nat.mul_comm 2221713035]
  rw [hG, hH, hHG, hQ, hGm, hX, hM, hA, hY, hU, hmask, hV, hmod]

theorem coreRot_spec (t seed : Nat) (ht : t ≤ 31) (hs : seed < 2 ^ 32) :
    coreRot t seed = encodeRow (iterRow t (initRowFor seed)) := by
  rw [coreRot_eq t seed hs, gR_row seed hs]
  exact window _ (length_initRowFor seed) (initRowFor_lt seed) t ht


/-! ## The drifting core `coreN` (cycle r5c) -/

theorem stepU_eq (W : Nat) : stepU W = step4 (2 * W) := by
  have h : (2 * W) >>> 1 = W := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
  unfold stepU step4
  dsimp only
  rw [p_shr, h, p_mul, show Nat.xor (2 * W) W = Nat.xor W (2 * W) from Nat.xor_comm _ _]

theorem testBit_two_mul (W j : Nat) (hj : 1 ≤ j) : (2 * W).testBit j = W.testBit (j - 1) := by
  rw [show 2 * W = W <<< 1 by rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm], Nat.testBit_shiftLeft]
  simp [hj]

theorem testBit_stepU (W p : Nat) (hp : 2 ≤ p) :
    (stepU W).testBit p = rule110 (W.testBit (p - 2)) (W.testBit (p - 1)) (W.testBit p) := by
  rw [stepU_eq, testBit_step4 _ _ (by omega), testBit_two_mul W (p - 1) (by omega),
    testBit_two_mul W p (by omega), testBit_two_mul W (p + 1) (by omega),
    show p - 1 - 1 = p - 2 by omega, show p + 1 - 1 = p by omega]

theorem evolveU_succ (f T : Nat) : evolveU (f + 1) T = evolveU f (stepU T) := rfl

theorem evolveU_succ' (s : Nat) : ∀ T, evolveU (s + 1) T = stepU (evolveU s T) := by
  induction s with
  | zero => intro T; rfl
  | succ s ih => intro T; rw [evolveU_succ, ih, ← evolveU_succ]

/-- Drifting evolution: after `s` steps bit `p` holds cell `(p - s + o) mod 256`, exact while
`2 s ≤ p < N`. -/
theorem evolveU_spec (row : List Bool) (hrow : row.length = 256) (o N T : Nat)
    (hT : ∀ p < N, T.testBit p = (encodeRow row).testBit ((p + o) % 256)) :
    ∀ s p, 2 * s ≤ p → p < N →
      (evolveU s T).testBit p = (encodeRow (iterRow s row)).testBit ((p - s + o) % 256) := by
  intro s
  induction s with
  | zero => intro p _ hp; rw [Nat.sub_zero]; exact hT p hp
  | succ s ih =>
    intro p h1 h2
    rw [evolveU_succ', testBit_stepU _ _ (by omega), ih (p - 2) (by omega) (by omega),
      ih (p - 1) (by omega) (by omega), ih p (by omega) (by omega), rowBit_succ row hrow,
      decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,
      show (p - 2 - s + o) % 256 = ((p - (s + 1) + o) % 256 + 255) % 256 by omega,
      show (p - 1 - s + o) % 256 = (p - (s + 1) + o) % 256 by omega,
      show (p - s + o) % 256 = ((p - (s + 1) + o) % 256 + 1) % 256 by omega]

/-- The drifting two-copy window: read at `31 + t` after `t ≤ 31` steps. -/
theorem windowU (row : List Bool) (hrow : row.length = 256) (hr : encodeRow row < 2 ^ 256 - 1)
    (t : Nat) (ht : t ≤ 31) :
    (2 ^ 256 - 1) &&& (evolveU t ((1 + 2 ^ 256) * (encodeRow row * 2 ^ 31 % (2 ^ 256 - 1))) >>> (31 + t)) =
      encodeRow (iterRow t row) := by
  rw [rot_mod _ hr]
  have hq := rot_lt (encodeRow row) (by omega)
  generalize hs : 2 ^ 31 * (encodeRow row % 2 ^ 225) + encodeRow row / 2 ^ 225 = s
  have hsb : ∀ j < 256, s.testBit j = (encodeRow row).testBit ((j + 225) % 256) := by
    intro j hj; rw [← hs]; exact rot_bit _ j (by omega) hj
  have hslt : s < 2 ^ 256 := by
    have := rot_mod _ hr
    rw [hs] at this
    rw [← this]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.sub_le _ _)
  have hT : ∀ p < 512, ((1 + 2 ^ 256) * s).testBit p = (encodeRow row).testBit ((p + 225) % 256) := by
    intro p hp
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hslt]
    by_cases h : p < 256
    · rw [ite_eq_left h, hsb p h]
    · rw [ite_eq_right h, hsb (p - 256) (by omega), show (p - 256 + 225) % 256 = (p + 225) % 256 by omega]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.and_comm, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 256
  · rw [evolveU_spec row hrow 225 512 _ hT t (31 + t + i) (by omega) (by omega),
      show (31 + t + i - t + 225) % 256 = i by omega]
    simp [hi]
  · have hlt := encodeRow_lt' (iterRow t row)
    rw [length_iterRow, hrow] at hlt
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [hi]

theorem testBit_add_two_pow_lo (x k i : Nat) (h : i < k) : (x + 2 ^ k).testBit i = x.testBit i := by
  have e := congrArg (fun y => y.testBit i) (Nat.add_mod_right x (2 ^ k))
  simp only [Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and] at e
  exact e

/-- `caMix32` reads only bits `0..47` of its input. -/
theorem aF_add48 (x : Nat) : aF (x + 2 ^ 48) = aF x := by
  unfold aF
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 32
  · rw [testBit_add_two_pow_lo x 48 i (by omega), testBit_add_two_pow_lo x 48 (16 + i) (by omega)]
  · simp [hi]

theorem xL_add48 (seed c : Nat) : xL (seed + 2 ^ 48) c = xL seed c + 2 ^ 48 := by
  unfold xL; omega

theorem coreN_eq (t n seed : Nat) (ht : t ≤ 31) (hs : seed < 2 ^ 32) (hn : n = t * 2 ^ 32 + seed) :
    coreN t n =
      (2 ^ 256 - 1) &&& (evolveU t ((1 + 2 ^ 256) * (pack 1 (gR seed) 256 * 2 ^ 31 % (2 ^ 256 - 1))) >>> (31 + t)) := by
  have hd : (1 : Nat) ≤ 65 := by decide
  have h32 : (2 : Nat) ^ 32 - 1 < 2 ^ 65 := by decide
  have hG : (2 ^ (65 * 256) - 1) / (2 ^ 65 - 1) = pack 65 (fun _ => 1) 256 := by
    rw [pack_one_eq 65 256 hd]
  have hH : (256 * 2 ^ (65 * 256) - pack 65 (fun _ => 1) 256) / (2 ^ 65 - 1) =
      pack 65 (fun i => i + 1) 256 := by
    rw [pack_succ_eq 65 256 hd]
  have hHG : pack 65 (fun i => i + 1) 256 - pack 65 (fun _ => 1) 256 = pack 65 (fun i => i) 256 := by
    rw [← pack_add]; omega
  have hQ : 0x9e3779b9 * (65 * pack 65 (fun i => i) 256 &&& 255 * pack 65 (fun _ => 1) 256) =
      pack 65 (fun l => sig l * 0x9e3779b9) 256 := by
    rw [Nat.mul_comm 65, Nat.mul_comm 255, pack_mul, pack_mul,
      pack_land 65 hd 256 _ _ (fun i hi => by omega) (fun _ _ => by decide),
      Nat.mul_comm, pack_mul]
    apply pack_congr; intro i _
    rw [Nat.one_mul, show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mul_comm i 65]
    rfl
  have hGm : pack 65 (fun _ => 1) 256 - 1 = pack 65 (fun l => if l = 0 then 0 else 1) 256 := by
    have e1 : pack 65 (fun _ => 1) 256 = pack 65 (fun l => if l = 0 then 0 else 1) 256 +
        pack 65 (fun i => if i = 0 then 1 else 0) 256 := by
      rw [pack_add]; apply pack_congr; intro i _; split <;> rfl
    rw [e1, pack_single 65 0 256 (by decide)]
    simp
  have h2 : pack 65 (fun l => if l = 0 then 1 else 0) 256 * 2 = 2 := by
    rw [pack_single 65 0 256 (by decide)]
  -- the lanes with the 2^48 offset
  have hX : ∀ s : Nat, s * pack 65 (fun l => if l = 0 then 0 else 1) 256 +
      (pack 65 (fun l => sig l * 0x9e3779b9) 256 + 0x9e3779b9 * pack 65 (fun l => if l = 0 then 0 else 1) 256 + 2) =
      pack 65 (laneF s) 256 := by
    intro s
    rw [← h2, Nat.mul_comm s, Nat.mul_comm 0x9e3779b9, pack_mul, pack_mul, pack_mul, pack_add,
      pack_add, pack_add]
    apply pack_congr; intro i _
    unfold laneF xL
    by_cases h : i = 0
    · subst h; simp [sig]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; omega
  have hle : t * 2 ^ 32 ≤ 2 ^ 48 :=
    Nat.le_trans (Nat.mul_le_mul_right _ ht) (by decide)
  have hK : ∀ P : Nat, (2 ^ 48 - t * 2 ^ 32) * P + P * n = (seed + 2 ^ 48) * P := by
    intro P
    have h1 : t * 2 ^ 32 * P ≤ 2 ^ 48 * P := Nat.mul_le_mul_right _ hle
    rw [hn, Nat.mul_add, Nat.sub_mul, Nat.add_mul, Nat.mul_comm P (t * 2 ^ 32), Nat.mul_comm P seed]
    omega
  have hXN : pack 65 (fun l => sig l * 0x9e3779b9) 256 + 0x9e3779b9 * pack 65 (fun l => if l = 0 then 0 else 1) 256 + 2 +
      (2 ^ 48 - t * 2 ^ 32) * pack 65 (fun l => if l = 0 then 0 else 1) 256 +
      pack 65 (fun l => if l = 0 then 0 else 1) 256 * n = pack 65 (laneF (seed + 2 ^ 48)) 256 := by
    rw [Nat.add_assoc _ ((2 ^ 48 - t * 2 ^ 32) * _), hK, Nat.add_comm]
    exact hX (seed + 2 ^ 48)
  have hM : 0xffffffff * pack 65 (fun _ => 1) 256 = pack 65 (fun _ => 2 ^ 32 - 1) 256 := by
    rw [Nat.mul_comm, pack_mul]
  have hxb : ∀ i < 256, laneF (seed + 2 ^ 48) i < 2 ^ 65 := by
    intro i _
    unfold laneF
    split
    · decide
    · rw [xL_add48]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (xL_sig_lt seed i hs) _) (by decide)
  have hA : pack 65 (fun _ => 2 ^ 32 - 1) 256 &&& (pack 65 (laneF (seed + 2 ^ 48)) 256 ^^^
      (pack 65 (laneF (seed + 2 ^ 48)) 256 >>> 16)) = pack 65 (fun l => aF (laneF seed l)) 256 := by
    rw [Nat.and_comm, pack_xorshr_mask 65 hd 256 _ hxb 16 32 (by decide) (by decide)]
    apply pack_congr; intro i _
    show aF (laneF (seed + 2 ^ 48) i) = aF (laneF seed i)
    unfold laneF
    split
    · rfl
    · rw [xL_add48, aF_add48]
  have hY : pack 65 (fun _ => 2 ^ 32 - 1) 256 &&& (0x7feb352d * pack 65 (fun l => aF (laneF seed l)) 256) =
      pack 65 (fun l => yF (laneF seed l)) 256 := by
    rw [Nat.and_comm, Nat.mul_comm, pack_mul, pack_land 65 hd 256 _ _
      (fun i _ => by
        have : aF (laneF seed i) < 2 ^ 32 := Nat.and_lt_two_pow _ (by decide)
        omega) (fun _ _ => h32)]
    rfl
  have hyb : ∀ i < 256, yF (laneF seed i) < 2 ^ 65 := fun i _ =>
    Nat.lt_of_lt_of_le (Nat.and_lt_two_pow _ (show 2 ^ 32 - 1 < 2 ^ 32 by decide)) (by decide)
  have hU : pack 65 (fun _ => 2 ^ 32 - 1) 256 &&& (pack 65 (fun l => yF (laneF seed l)) 256 ^^^
      (pack 65 (fun l => yF (laneF seed l)) 256 >>> 15)) = pack 65 (fun l => uF (laneF seed l)) 256 := by
    rw [Nat.and_comm]
    exact pack_xorshr_mask 65 hd 256 _ hyb 15 32 (by decide) (by decide)
  have hmask : pack 65 (fun _ => 1) 256 - 2 ^ (65 * 193) = pack 65 (fun i => if i = 193 then 0 else 1) 256 := by
    have e1 : pack 65 (fun _ => 1) 256 = pack 65 (fun i => if i = 193 then 0 else 1) 256 +
        pack 65 (fun i => if i = 193 then 1 else 0) 256 := by
      rw [pack_add]; apply pack_congr; intro i _; split <;> rfl
    rw [e1, pack_single 65 193 256 (by decide)]; omega
  have hV : (0x80000000 * pack 65 (fun i => if i = 193 then 0 else 1) 256) &&&
      (0x846ca68b * pack 65 (fun l => uF (laneF seed l)) 256) =
      pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 * 2 ^ 31 := by
    rw [Nat.and_comm, Nat.mul_comm 0x846ca68b, Nat.mul_comm 0x80000000, pack_mul, pack_mul,
      pack_land 65 hd 256 _ _ (fun i _ => by have := uF_lt (laneF seed i); omega)
        (fun i _ => by split <;> decide), pack_mul]
    apply pack_congr; intro i _
    rw [show (0x80000000 : Nat) = 2 ^ 31 by decide]
    unfold rbF
    by_cases h : i = 193
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right h, Nat.one_mul, and_pow_eq]
      split <;> simp
  have hgath : pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 % (2 ^ 256 - 1) =
      pack 1 (gR seed) 256 := by
    have hlt : pack 1 (gR seed) 256 < 2 ^ 256 - 1 := by
      have := initRowFor_lt seed; rwa [← gR_row seed hs] at this
    have hcell : ∀ j < 256, (fun l => if l = 193 then 0 else rbF (laneF seed l)) (193 * j % 256) = gR seed j := by
      intro j hj
      dsimp only
      have hsig := sig_inv j hj
      generalize hl : 193 * j % 256 = l at hsig
      unfold gR
      by_cases h0 : j = 0
      · subst h0
        have : l = 0 := by rw [← hl]
        subst this; simp [laneF, rbF_two]
      · by_cases h1 : j = 1
        · subst h1
          have : l = 193 := by rw [← hl]
          subst this; simp
        · have hl193 : l ≠ 193 := by intro h; subst h; exact h1 (by rw [← hsig]; decide)
          have hl0 : l ≠ 0 := by intro h; subst h; exact h0 (by rw [← hsig]; decide)
          rw [ite_eq_right hl193, ite_eq_right h0, ite_eq_right h1]
          unfold laneF
          rw [ite_eq_right hl0, hsig, rbF_xL]
    have hc : pack 1 (fun j => (fun l => if l = 193 then 0 else rbF (laneF seed l)) (193 * j % 256)) 256 =
        pack 1 (gR seed) 256 := by
      apply pack_congr; intro j hj
      exact hcell j hj
    rw [pack_mod_rep, psum_perm, hc, Nat.mod_eq_of_lt hlt]
  have hmod : pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 * 2 ^ 31 % (2 ^ 256 - 1) =
      pack 1 (gR seed) 256 * 2 ^ 31 % (2 ^ 256 - 1) := by
    rw [Nat.mul_mod, hgath, Nat.mul_mod (pack 1 (gR seed) 256), Nat.mod_mod]
  unfold coreN
  dsimp only
  simp only [shl_one, p_add, p_mul, p_sub, p_div, p_mod, p_land, p_lor, p_xor, p_shr]
  rw [hG, hH, hHG, hQ, hGm, hXN, hM, hA, hY, hU, hmask, hV, hmod]

theorem coreN_spec (t n : Nat) (ht : t ≤ 31) (hn : Nat.shiftRight n 32 = t) :
    coreN t n = encodeRow (iterRow t (initRowFor (Nat.land n 0xffffffff))) := by
  have hs : Nat.land n 0xffffffff < 2 ^ 32 := Nat.and_lt_two_pow _ (by decide)
  have hnd : n = t * 2 ^ 32 + Nat.land n 0xffffffff := by
    rw [← hn, p_shr, p_land, Nat.shiftRight_eq_div_pow, show (0xffffffff : Nat) = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact (Nat.div_add_mod' n (2 ^ 32)).symm
  rw [coreN_eq t n _ ht hs hnd, gR_row _ hs]
  exact windowU _ (length_initRowFor _) (initRowFor_lt _) t ht


/-! ### Layout L (cycle r5n): the core with multiplies by `2^16` and `2^15` -/

theorem land_two_pow_mul (s a b : Nat) : 2 ^ s * a &&& 2 ^ s * b = 2 ^ s * (a &&& b) := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_and, Nat.testBit_two_pow_mul]
  cases decide (j ≥ s) <;> simp

/-- A xor-shift computed with a left shift in place of a right shift, masked: the result is the
right-shift form moved up by `r + s`. -/
theorem xs3 (r s q M Y : Nat) (h : r + s = q) :
    2 ^ q * M &&& (2 ^ r * Y ^^^ 2 ^ s * (2 ^ r * Y)) = 2 ^ q * (M &&& (Y ^^^ Y >>> s)) := by
  subst h
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_mul, Nat.testBit_shiftRight]
  by_cases h1 : j ≥ r + s
  · have e1 : j ≥ r := by omega
    have e2 : j ≥ s := by omega
    have e3 : j - s ≥ r := by omega
    have e4 : j - s - r = j - (r + s) := by omega
    have e5 : s + (j - (r + s)) = j - r := by omega
    simp only [h1, e1, e2, e3, e4, e5, decide_true, Bool.true_and]
    rw [Bool.xor_comm]
  · simp [h1]

theorem xs1 (s M X : Nat) : 2 ^ s * M &&& (X ^^^ 2 ^ s * X) = 2 ^ s * (M &&& (X ^^^ X >>> s)) := by
  have h := xs3 0 s s M X (Nat.zero_add s)
  simp only [Nat.pow_zero, Nat.one_mul] at h
  exact h

theorem rot62_mod (r : Nat) (hr : r < 2 ^ 256 - 1) :
    r * 2 ^ 62 % (2 ^ 256 - 1) = 2 ^ 62 * (r % 2 ^ 194) + r / 2 ^ 194 := by
  have hd := Nat.div_add_mod r (2 ^ 194)
  have hm := Nat.mod_lt r (show 2 ^ 194 > 0 from Nat.two_pow_pos _)
  generalize r / 2 ^ 194 = q at hd ⊢
  generalize r % 2 ^ 194 = m at hd hm ⊢
  subst hd
  have e : (2 ^ 194 * q + m) * 2 ^ 62 = (2 ^ 62 * m + q) + q * (2 ^ 256 - 1) := by
    rw [Nat.add_mul, Nat.mul_comm (2 ^ 194) q, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm m,
      Nat.mul_sub, Nat.mul_one]
    have : q ≤ q * 2 ^ 256 := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  have hq : q < 2 ^ 62 := by
    have : 2 ^ 194 * q < 2 ^ 194 * 2 ^ 62 := by
      rw [← Nat.pow_add]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
  have h1 : m ≤ 2 ^ 194 - 1 := by omega
  have h2 : q ≤ 2 ^ 62 - 1 := by omega
  have h3 : 2 ^ 62 * m ≤ 2 ^ 62 * (2 ^ 194 - 1) := Nat.mul_le_mul_left _ h1
  have h4 : (2 : Nat) ^ 62 * (2 ^ 194 - 1) = 2 ^ 256 - 2 ^ 62 := by decide
  by_cases hmax : m = 2 ^ 194 - 1
  · subst hmax
    have : q ≠ 2 ^ 62 - 1 := by
      intro hq'; subst hq'; exact absurd hr (by decide)
    omega
  · have h5 : 2 ^ 62 * m < 2 ^ 62 * (2 ^ 194 - 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    omega

theorem rot62_lt (r : Nat) (hr : r < 2 ^ 256) : r / 2 ^ 194 < 2 ^ 62 := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
  rw [← Nat.pow_add]; exact hr

theorem rot62_bit (r j : Nat) (hr' : r < 2 ^ 256) (hj : j < 256) :
    (2 ^ 62 * (r % 2 ^ 194) + r / 2 ^ 194).testBit j = r.testBit ((j + 194) % 256) := by
  have hr := rot62_lt r hr'
  rw [Nat.testBit_two_pow_mul_add _ hr]
  by_cases h : j < 62
  · rw [ite_eq_left h, Nat.testBit_div_two_pow, show (j + 194) % 256 = j + 194 by omega]
  · rw [ite_eq_right h, Nat.testBit_mod_two_pow, show (j + 194) % 256 = j - 62 by omega]
    simp; omega

/-- The drifting two-copy window with the row rotated by 62: read at `62 + t` after `t ≤ 31` steps. -/
theorem windowU62 (row : List Bool) (hrow : row.length = 256) (hr : encodeRow row < 2 ^ 256 - 1)
    (t : Nat) (ht : t ≤ 31) :
    (2 ^ 256 - 1) &&& (evolveU t ((1 + 2 ^ 256) * (encodeRow row * 2 ^ 62 % (2 ^ 256 - 1))) >>> (62 + t)) =
      encodeRow (iterRow t row) := by
  rw [rot62_mod _ hr]
  have hq := rot62_lt (encodeRow row) (by omega)
  generalize hs : 2 ^ 62 * (encodeRow row % 2 ^ 194) + encodeRow row / 2 ^ 194 = s
  have hsb : ∀ j < 256, s.testBit j = (encodeRow row).testBit ((j + 194) % 256) := by
    intro j hj; rw [← hs]; exact rot62_bit _ j (by omega) hj
  have hslt : s < 2 ^ 256 := by
    have := rot62_mod _ hr
    rw [hs] at this
    rw [← this]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.sub_le _ _)
  have hT : ∀ p < 512, ((1 + 2 ^ 256) * s).testBit p = (encodeRow row).testBit ((p + 194) % 256) := by
    intro p hp
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hslt]
    by_cases h : p < 256
    · rw [ite_eq_left h, hsb p h]
    · rw [ite_eq_right h, hsb (p - 256) (by omega), show (p - 256 + 194) % 256 = (p + 194) % 256 by omega]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.and_comm, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 256
  · rw [evolveU_spec row hrow 194 512 _ hT t (62 + t + i) (by omega) (by omega),
      show (62 + t + i - t + 194) % 256 = i by omega]
    simp [hi]
  · have hlt := encodeRow_lt' (iterRow t row)
    rw [length_iterRow, hrow] at hlt
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [hi]

theorem coreL_eq (t n seed : Nat) (ht : t ≤ 31) (hs : seed < 2 ^ 32) (hn : n = t * 2 ^ 32 + seed) :
    coreL t n =
      (2 ^ 256 - 1) &&& (evolveU t ((1 + 2 ^ 256) * (pack 1 (gR seed) 256 * 2 ^ 62 % (2 ^ 256 - 1))) >>> (62 + t)) := by
  have hd : (1 : Nat) ≤ 65 := by decide
  have h32 : (2 : Nat) ^ 32 - 1 < 2 ^ 65 := by decide
  have hG : (2 ^ (65 * 256) - 1) / (2 ^ 65 - 1) = pack 65 (fun _ => 1) 256 := by
    rw [pack_one_eq 65 256 hd]
  have hH : (256 * 2 ^ (65 * 256) - pack 65 (fun _ => 1) 256) / (2 ^ 65 - 1) =
      pack 65 (fun i => i + 1) 256 := by
    rw [pack_succ_eq 65 256 hd]
  have hHG : pack 65 (fun i => i + 1) 256 - pack 65 (fun _ => 1) 256 = pack 65 (fun i => i) 256 := by
    rw [← pack_add]; omega
  have hQ : 0x9e3779b9 * (65 * pack 65 (fun i => i) 256 &&& 255 * pack 65 (fun _ => 1) 256) =
      pack 65 (fun l => sig l * 0x9e3779b9) 256 := by
    rw [Nat.mul_comm 65, Nat.mul_comm 255, pack_mul, pack_mul,
      pack_land 65 hd 256 _ _ (fun i hi => by omega) (fun _ _ => by decide),
      Nat.mul_comm, pack_mul]
    apply pack_congr; intro i _
    rw [Nat.one_mul, show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mul_comm i 65]
    rfl
  have hGm : pack 65 (fun _ => 1) 256 - 1 = pack 65 (fun l => if l = 0 then 0 else 1) 256 := by
    have e1 : pack 65 (fun _ => 1) 256 = pack 65 (fun l => if l = 0 then 0 else 1) 256 +
        pack 65 (fun i => if i = 0 then 1 else 0) 256 := by
      rw [pack_add]; apply pack_congr; intro i _; split <;> rfl
    rw [e1, pack_single 65 0 256 (by decide)]
    simp
  have h2 : pack 65 (fun l => if l = 0 then 1 else 0) 256 * 2 = 2 := by
    rw [pack_single 65 0 256 (by decide)]
  -- the lanes with the 2^48 offset
  have hX : ∀ s : Nat, s * pack 65 (fun l => if l = 0 then 0 else 1) 256 +
      (pack 65 (fun l => sig l * 0x9e3779b9) 256 + 0x9e3779b9 * pack 65 (fun l => if l = 0 then 0 else 1) 256 + 2) =
      pack 65 (laneF s) 256 := by
    intro s
    rw [← h2, Nat.mul_comm s, Nat.mul_comm 0x9e3779b9, pack_mul, pack_mul, pack_mul, pack_add,
      pack_add, pack_add]
    apply pack_congr; intro i _
    unfold laneF xL
    by_cases h : i = 0
    · subst h; simp [sig]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; omega
  have hle : t * 2 ^ 32 ≤ 2 ^ 48 :=
    Nat.le_trans (Nat.mul_le_mul_right _ ht) (by decide)
  have hK : ∀ P : Nat, (2 ^ 48 - t * 2 ^ 32) * P + P * n = (seed + 2 ^ 48) * P := by
    intro P
    have h1 : t * 2 ^ 32 * P ≤ 2 ^ 48 * P := Nat.mul_le_mul_right _ hle
    rw [hn, Nat.mul_add, Nat.sub_mul, Nat.add_mul, Nat.mul_comm P (t * 2 ^ 32), Nat.mul_comm P seed]
    omega
  have hXN : pack 65 (fun l => sig l * 0x9e3779b9) 256 + 0x9e3779b9 * pack 65 (fun l => if l = 0 then 0 else 1) 256 + 2 +
      (2 ^ 48 - t * 2 ^ 32) * pack 65 (fun l => if l = 0 then 0 else 1) 256 +
      pack 65 (fun l => if l = 0 then 0 else 1) 256 * n = pack 65 (laneF (seed + 2 ^ 48)) 256 := by
    rw [Nat.add_assoc _ ((2 ^ 48 - t * 2 ^ 32) * _), hK, Nat.add_comm]
    exact hX (seed + 2 ^ 48)
  have hM : 0xffffffff * pack 65 (fun _ => 1) 256 = pack 65 (fun _ => 2 ^ 32 - 1) 256 := by
    rw [Nat.mul_comm, pack_mul]
  have hxb : ∀ i < 256, laneF (seed + 2 ^ 48) i < 2 ^ 65 := by
    intro i _
    unfold laneF
    split
    · decide
    · rw [xL_add48]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (xL_sig_lt seed i hs) _) (by decide)
  have hA : pack 65 (fun _ => 2 ^ 32 - 1) 256 &&& (pack 65 (laneF (seed + 2 ^ 48)) 256 ^^^
      (pack 65 (laneF (seed + 2 ^ 48)) 256 >>> 16)) = pack 65 (fun l => aF (laneF seed l)) 256 := by
    rw [Nat.and_comm, pack_xorshr_mask 65 hd 256 _ hxb 16 32 (by decide) (by decide)]
    apply pack_congr; intro i _
    show aF (laneF (seed + 2 ^ 48) i) = aF (laneF seed i)
    unfold laneF
    split
    · rfl
    · rw [xL_add48, aF_add48]
  have hY : pack 65 (fun _ => 2 ^ 32 - 1) 256 &&& (0x7feb352d * pack 65 (fun l => aF (laneF seed l)) 256) =
      pack 65 (fun l => yF (laneF seed l)) 256 := by
    rw [Nat.and_comm, Nat.mul_comm, pack_mul, pack_land 65 hd 256 _ _
      (fun i _ => by
        have : aF (laneF seed i) < 2 ^ 32 := Nat.and_lt_two_pow _ (by decide)
        omega) (fun _ _ => h32)]
    rfl
  have hyb : ∀ i < 256, yF (laneF seed i) < 2 ^ 65 := fun i _ =>
    Nat.lt_of_lt_of_le (Nat.and_lt_two_pow _ (show 2 ^ 32 - 1 < 2 ^ 32 by decide)) (by decide)
  have hU : pack 65 (fun _ => 2 ^ 32 - 1) 256 &&& (pack 65 (fun l => yF (laneF seed l)) 256 ^^^
      (pack 65 (fun l => yF (laneF seed l)) 256 >>> 15)) = pack 65 (fun l => uF (laneF seed l)) 256 := by
    rw [Nat.and_comm]
    exact pack_xorshr_mask 65 hd 256 _ hyb 15 32 (by decide) (by decide)
  have hmask : pack 65 (fun _ => 1) 256 - 2 ^ (65 * 193) = pack 65 (fun i => if i = 193 then 0 else 1) 256 := by
    have e1 : pack 65 (fun _ => 1) 256 = pack 65 (fun i => if i = 193 then 0 else 1) 256 +
        pack 65 (fun i => if i = 193 then 1 else 0) 256 := by
      rw [pack_add]; apply pack_congr; intro i _; split <;> rfl
    rw [e1, pack_single 65 193 256 (by decide)]; omega
  have hV : (0x80000000 * pack 65 (fun i => if i = 193 then 0 else 1) 256) &&&
      (0x846ca68b * pack 65 (fun l => uF (laneF seed l)) 256) =
      pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 * 2 ^ 31 := by
    rw [Nat.and_comm, Nat.mul_comm 0x846ca68b, Nat.mul_comm 0x80000000, pack_mul, pack_mul,
      pack_land 65 hd 256 _ _ (fun i _ => by have := uF_lt (laneF seed i); omega)
        (fun i _ => by split <;> decide), pack_mul]
    apply pack_congr; intro i _
    rw [show (0x80000000 : Nat) = 2 ^ 31 by decide]
    unfold rbF
    by_cases h : i = 193
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right h, Nat.one_mul, and_pow_eq]
      split <;> simp
  have hgath : pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 % (2 ^ 256 - 1) =
      pack 1 (gR seed) 256 := by
    have hlt : pack 1 (gR seed) 256 < 2 ^ 256 - 1 := by
      have := initRowFor_lt seed; rwa [← gR_row seed hs] at this
    have hcell : ∀ j < 256, (fun l => if l = 193 then 0 else rbF (laneF seed l)) (193 * j % 256) = gR seed j := by
      intro j hj
      dsimp only
      have hsig := sig_inv j hj
      generalize hl : 193 * j % 256 = l at hsig
      unfold gR
      by_cases h0 : j = 0
      · subst h0
        have : l = 0 := by rw [← hl]
        subst this; simp [laneF, rbF_two]
      · by_cases h1 : j = 1
        · subst h1
          have : l = 193 := by rw [← hl]
          subst this; simp
        · have hl193 : l ≠ 193 := by intro h; subst h; exact h1 (by rw [← hsig]; decide)
          have hl0 : l ≠ 0 := by intro h; subst h; exact h0 (by rw [← hsig]; decide)
          rw [ite_eq_right hl193, ite_eq_right h0, ite_eq_right h1]
          unfold laneF
          rw [ite_eq_right hl0, hsig, rbF_xL]
    have hc : pack 1 (fun j => (fun l => if l = 193 then 0 else rbF (laneF seed l)) (193 * j % 256)) 256 =
        pack 1 (gR seed) 256 := by
      apply pack_congr; intro j hj
      exact hcell j hj
    rw [pack_mod_rep, psum_perm, hc, Nat.mod_eq_of_lt hlt]
  have hmodL : 2 ^ 31 * (pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 * 2 ^ 31) % (2 ^ 256 - 1) =
      pack 1 (gR seed) 256 * 2 ^ 62 % (2 ^ 256 - 1) := by
    have e : 2 ^ 31 * (pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 * 2 ^ 31) =
        pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 * 2 ^ 62 := by
      rw [show (2 : Nat) ^ 62 = 2 ^ 31 * 2 ^ 31 by decide, Nat.mul_left_comm]
    rw [e, Nat.mul_mod, hgath, Nat.mul_mod (pack 1 (gR seed) 256), Nat.mod_mod]
  have hMa : 0xffffffff0000 * pack 65 (fun _ => 1) 256 = 2 ^ 16 * pack 65 (fun _ => 2 ^ 32 - 1) 256 := by
    rw [show (0xffffffff0000 : Nat) = 2 ^ 16 * 0xffffffff by decide, Nat.mul_assoc, hM]
  have hMu : 0x7fffffff80000000 * pack 65 (fun _ => 1) 256 = 2 ^ 31 * pack 65 (fun _ => 2 ^ 32 - 1) 256 := by
    rw [show (0x7fffffff80000000 : Nat) = 2 ^ 31 * 0xffffffff by decide, Nat.mul_assoc, hM]
  unfold coreL
  dsimp only
  simp only [shl_one, p_add, p_mul, p_sub, p_div, p_mod, p_land, p_lor, p_xor, p_shr]
  rw [hG, hH, hHG, hQ, hGm, hXN, hMa, hMu, show (65536 : Nat) = 2 ^ 16 by decide, xs1, hA,
    Nat.mul_left_comm 0x7feb352d (2 ^ 16), land_two_pow_mul, hY,
    show (32768 : Nat) = 2 ^ 15 by decide, xs3 16 15 31 _ _ rfl, hU, hmask,
    show (0x4000000000000000 : Nat) = 2 ^ 31 * 0x80000000 by decide, Nat.mul_assoc (2 ^ 31) 0x80000000,
    Nat.mul_left_comm 0x846ca68b (2 ^ 31), land_two_pow_mul, hV, hmodL]

theorem coreL_spec (t n : Nat) (ht : t ≤ 31) (hn : Nat.shiftRight n 32 = t) :
    coreL t n = encodeRow (iterRow t (initRowFor (Nat.land n 0xffffffff))) := by
  have hs : Nat.land n 0xffffffff < 2 ^ 32 := Nat.and_lt_two_pow _ (by decide)
  have hnd : n = t * 2 ^ 32 + Nat.land n 0xffffffff := by
    rw [← hn, p_shr, p_land, Nat.shiftRight_eq_div_pow, show (0xffffffff : Nat) = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact (Nat.div_add_mod' n (2 ^ 32)).symm
  rw [coreL_eq t n _ ht hs hnd, gR_row _ hs]
  exact windowU62 _ (length_initRowFor _) (initRowFor_lt _) t ht

/-! ## Design D8 (cycle r5r, CA8-O): `t = 8` on 17-bit slots, 2 ops per step

The gathered row of `coreL` (cell `c` at bit `(c + 62) mod 256`) is copied 18 times side by side, cut
into 17 blocks of 16 bits at 272-bit spacing, and each block is spread to 16 slots of 17 bits: slot `s`
holds row bit `(s + 54) mod 256`, that is cell `(s - 8) mod 256`. Each slot then carries `cell + 8`.
One step is `Nat.mul (dM ()) X` (`(dM ()) = 2^35 + 2^20 + 15`: lane value `2 l + 8 c + 15 r + 200`, no carry
between slots) and `Nat.land` with bit 4 (the new cell) and bit 7 (the next constant bit) on the slots
that are still valid; the cells move up one slot per step. The read-out gathers 17 slots per block with
one multiply, masks, and folds the blocks with `mod (2^272 - 1)` (`289 = 17 mod 272`). -/

/-- The gathered row of `coreL` (lanes, then `mod (2^256 - 1)`). -/
def genR (t n : Nat) : Nat :=
  let P := Nat.shiftLeft 1 (Nat.mul 65 256)
  let D := Nat.sub (Nat.shiftLeft 1 65) 1
  let G := Nat.div (Nat.sub P 1) D
  let H := Nat.div (Nat.sub (Nat.mul 256 P) G) D
  let C := Nat.add (Nat.add (Nat.mul 0x9e3779b9 (Nat.land (Nat.mul 65 (Nat.sub H G)) (Nat.mul 255 G)))
    (Nat.mul 0x9e3779b9 (Nat.sub G 1))) 2
  let Ct := Nat.add C (Nat.mul (Nat.sub (Nat.shiftLeft 1 48) (Nat.mul t (Nat.shiftLeft 1 32))) (Nat.sub G 1))
  let X := Nat.add Ct (Nat.mul (Nat.sub G 1) n)
  let Ma := Nat.mul 0xffffffff0000 G
  let Mu := Nat.mul 0x7fffffff80000000 G
  let A := Nat.land Ma (Nat.xor X (Nat.mul 65536 X))
  let Y := Nat.land Ma (Nat.mul 0x7feb352d A)
  let U := Nat.land Mu (Nat.xor Y (Nat.mul 32768 Y))
  let V := Nat.land (Nat.mul 0x4000000000000000 (Nat.sub G (Nat.shiftLeft 1 (Nat.mul 65 193)))) (Nat.mul 0x846ca68b U)
  Nat.mod V (Nat.sub (Nat.shiftLeft 1 256) 1)

/-- 18 copies of a 256-bit row. -/
def dG (_ : Unit) : Nat := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 256 18)) 1) (Nat.sub (Nat.shiftLeft 1 256) 1)
/-- 17 fields of 16 bits at 272-bit spacing, from bit 54. -/
def dT1 (_ : Unit) : Nat := Nat.shiftLeft (Nat.mul (Nat.sub (Nat.shiftLeft 1 16) 1)
  (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 272 17)) 1) (Nat.sub (Nat.shiftLeft 1 272) 1))) 54
/-- 16 copies at 16-bit spacing. -/
def dK2 (_ : Unit) : Nat := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 16)) 1) (Nat.sub (Nat.shiftLeft 1 16) 1)
/-- Bit 0 of the 272 slots (17 bits each), from bit 54. -/
def dT2 (_ : Unit) : Nat := Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 17 272)) 1)
  (Nat.sub (Nat.shiftLeft 1 17) 1)) 54
/-- The constant 8 in every slot. -/
def dK8 (_ : Unit) : Nat := Nat.mul 8 (dT2 ())
/-- The step multiplier `2^35 + 2^20 + 15` (weights 2, 8, 15 on the left, centre and right cells). -/
def dM (_ : Unit) : Nat := Nat.add (Nat.shiftLeft 1 35) (Nat.add (Nat.shiftLeft 1 20) 15)
/-- The mask after step `k + 1`: `lane` in the slots `2 k + 2 .. 271`, slots based at bit `54 + 4 k`. -/
def dMask (lane k : Nat) : Nat :=
  Nat.shiftLeft (Nat.mul lane (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 17 (Nat.sub 270 (Nat.mul 2 k)))) 1)
    (Nat.sub (Nat.shiftLeft 1 17) 1))) (Nat.add (Nat.add 54 (Nat.mul 4 k)) (Nat.mul 17 (Nat.add (Nat.mul 2 k) 2)))
/-- Read-out multiplier: 17 copies at 16-bit spacing, from bit 202. -/
def dKR (_ : Unit) : Nat := Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 17)) 1)
  (Nat.sub (Nat.shiftLeft 1 16) 1)) 202
/-- Read-out mask: 16 fields of 17 bits at 289-bit spacing, from bit `816 = 3 * 272`. -/
def dTR (_ : Unit) : Nat := Nat.shiftLeft (Nat.mul (Nat.sub (Nat.shiftLeft 1 17) 1)
  (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 289 16)) 1) (Nat.sub (Nat.shiftLeft 1 289) 1))) 816
def dMR (_ : Unit) : Nat := Nat.sub (Nat.shiftLeft 1 272) 1

/-- Spread, 8 steps of 2 ops (one more add before the first), read-out. -/
def tailD (R : Nat) : Nat :=
  let X := Nat.land (dT2 ()) (Nat.mul (dK2 ()) (Nat.land (dT1 ()) (Nat.mul (dG ()) R)))
  let X := Nat.add (dK8 ()) X
  let X := Nat.land (dMask 144 0) (Nat.mul (dM ()) X)
  let X := Nat.land (dMask 144 1) (Nat.mul (dM ()) X)
  let X := Nat.land (dMask 144 2) (Nat.mul (dM ()) X)
  let X := Nat.land (dMask 144 3) (Nat.mul (dM ()) X)
  let X := Nat.land (dMask 144 4) (Nat.mul (dM ()) X)
  let X := Nat.land (dMask 144 5) (Nat.mul (dM ()) X)
  let X := Nat.land (dMask 144 6) (Nat.mul (dM ()) X)
  let X := Nat.land (dMask 16 7) (Nat.mul (dM ()) X)
  Nat.mod (Nat.land (dTR ()) (Nat.mul (dKR ()) X)) (dMR ())

/-- The `t = 8` core of design D8. -/
def coreD8 (n : Nat) : Nat := tailD (genR 8 n)

/-! ### Proof of design D8 -/

theorem shl_eq (a b : Nat) : Nat.shiftLeft a b = 2 ^ b * a := by
  rw [show Nat.shiftLeft a b = a <<< b from rfl, Nat.shiftLeft_eq, Nat.mul_comm]

theorem tbt (b : Bool) (i : Nat) : b.toNat.testBit i = (decide (i = 0) && b) := by
  cases b <;> rcases i with _ | i <;> simp [Nat.testBit_succ]

theorem one_tb (i : Nat) : (1 : Nat).testBit i = decide (i = 0) := by
  have := tbt true i; simpa using this

theorem pack_zero (d : Nat) (f : Nat → Nat) (k : Nat) (h : ∀ i < k, f i = 0) : pack d f k = 0 :=
  pack_tail d f 0 k (Nat.zero_le _) (fun i _ hi => h i hi)

theorem pack_append (d : Nat) (f : Nat → Nat) (a : Nat) : ∀ b,
    pack d f (a + b) = pack d f a + 2 ^ (d * a) * pack d (fun j => f (a + j)) b := by
  intro b
  induction b with
  | zero => simp [pack]
  | succ b ih =>
    show pack d f (a + b) + f (a + b) * 2 ^ (d * (a + b)) =
      pack d f a + 2 ^ (d * a) * (pack d (fun j => f (a + j)) b + f (a + b) * 2 ^ (d * b))
    rw [ih, Nat.mul_add d a b, Nat.pow_add, Nat.mul_add, Nat.mul_left_comm (2 ^ (d * a)) (f (a + b))]
    omega

theorem pack_append' (d : Nat) (f : Nat → Nat) (a b n : Nat) (h : a + b = n) :
    pack d f n = pack d f a + 2 ^ (d * a) * pack d (fun j => f (a + j)) b := by
  subst h; exact pack_append d f a b

theorem pack_const (d c k : Nat) : c * pack d (fun _ => 1) k = pack d (fun _ => c) k := by
  rw [Nat.mul_comm, pack_mul]; simp only [Nat.one_mul]

theorem ones_eq (d k : Nat) (hd : 1 ≤ d) : (2 ^ (d * k) - 1) / (2 ^ d - 1) = pack d (fun _ => 1) k :=
  (pack_one_eq d k hd).symm

/-- Lanes moved up by one. -/
def sh (f : Nat → Nat) (s : Nat) : Nat := if s = 0 then 0 else f (s - 1)

theorem pack_sh (d : Nat) (f : Nat → Nat) : ∀ k, pack d (sh f) (k + 1) = pack d f k * 2 ^ d := by
  intro k
  induction k with
  | zero => simp [pack, sh]
  | succ k ih =>
    have e : sh f (k + 1) = f k := by simp [sh]
    show pack d (sh f) (k + 1) + sh f (k + 1) * 2 ^ (d * (k + 1)) = (pack d f k + f k * 2 ^ (d * k)) * 2 ^ d
    rw [ih, e, Nat.add_mul, Nat.mul_assoc (f k), ← Nat.pow_add, Nat.mul_add_one]

theorem pack_sh' (d : Nat) (f : Nat → Nat) (N : Nat) (hN : 1 ≤ N) (h : f (N - 1) = 0) :
    pack d f N * 2 ^ d = pack d (sh f) N := by
  rw [← pack_sh, pack_tail d (sh f) N (N + 1) (by omega) (fun i h1 h2 => by
    rw [show i = N by omega]; simp [sh, show N ≠ 0 by omega, h])]

theorem dG_pk : (dG ()) = pack 256 (fun _ => 1) 18 := by
  rw [← ones_eq 256 18 (by decide)]; unfold dG; simp only [shl_eq, p_div, p_sub, p_mul, Nat.mul_one]

theorem dK2_pk : (dK2 ()) = pack 16 (fun _ => 1) 16 := by
  rw [← ones_eq 16 16 (by decide)]; unfold dK2; simp only [shl_eq, p_div, p_sub, p_mul, Nat.mul_one]

theorem dT1_pk : (dT1 ()) = 2 ^ 54 * pack 272 (fun _ => 2 ^ 16 - 1) 17 := by
  rw [← pack_const, ← ones_eq 272 17 (by decide)]; unfold dT1; simp only [shl_eq, p_div, p_sub, p_mul, Nat.mul_one]

theorem dT2_pk : (dT2 ()) = 2 ^ 54 * pack 17 (fun _ => 1) 272 := by
  rw [← ones_eq 17 272 (by decide)]; unfold dT2; simp only [shl_eq, p_div, p_sub, p_mul, Nat.mul_one]

theorem dK8_pk : (dK8 ()) = 2 ^ 54 * pack 17 (fun _ => 8) 272 := by
  rw [← pack_const, Nat.mul_left_comm, ← dT2_pk]; rfl

theorem dKR_pk : (dKR ()) = 2 ^ 202 * pack 16 (fun _ => 1) 17 := by
  rw [← ones_eq 16 17 (by decide)]; unfold dKR; simp only [shl_eq, p_div, p_sub, p_mul, Nat.mul_one]

theorem dTR_pk : (dTR ()) = 2 ^ 816 * pack 289 (fun _ => 2 ^ 17 - 1) 16 := by
  rw [← pack_const, ← ones_eq 289 16 (by decide)]; unfold dTR; simp only [shl_eq, p_div, p_sub, p_mul, Nat.mul_one]

theorem dMR_eq : (dMR ()) = 2 ^ 272 - 1 := by unfold dMR; simp only [shl_eq, p_sub, Nat.mul_one]

theorem dM_eq : (dM ()) = 2 ^ 35 + 2 ^ 20 + 15 := by unfold dM; simp only [shl_eq, p_add, Nat.mul_one]

theorem dMask_pk (lane k : Nat) (hk : k ≤ 7) :
    dMask lane k = 2 ^ (54 + 4 * k) * pack 17 (fun s => if 2 * k + 2 ≤ s ∧ s < 272 then lane else 0) 274 := by
  have h1 : pack 17 (fun s => if 2 * k + 2 ≤ s ∧ s < 272 then lane else 0) 274 =
      2 ^ (17 * (2 * k + 2)) * pack 17 (fun _ => lane) (270 - 2 * k) := by
    rw [pack_tail 17 _ 272 274 (by decide) (fun i h1 _ => ite_eq_right (by omega)),
      pack_append' 17 _ (2 * k + 2) (270 - 2 * k) 272 (by omega),
      pack_zero 17 _ (2 * k + 2) (fun i hi => ite_eq_right (by omega)), Nat.zero_add]
    congr 1
    apply pack_congr; intro j hj
    rw [ite_eq_left ⟨by omega, by omega⟩]
  rw [h1, ← pack_const, ← ones_eq 17 _ (by decide), ← Nat.mul_assoc, ← Nat.pow_add]
  unfold dMask
  simp only [shl_eq, p_div, p_sub, p_mul, p_add, Nat.mul_one]

theorem two_le_pow (d : Nat) (hd : 1 ≤ d) : 2 ≤ 2 ^ d :=
  Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hd)

theorem tb_bool_pack (d : Nat) (hd : 1 ≤ d) (g : Nat → Bool) (k j : Nat) :
    (pack d (fun i => (g i).toNat) k).testBit j = (decide (j / d < k) && (decide (j % d = 0) && g (j / d))) := by
  rw [testBit_pack d hd _ k (fun i _ => Nat.lt_of_lt_of_le (Bool.toNat_lt _) (two_le_pow d hd)), tbt]

/-! #### The spread -/

/-- Block `b` of the spread: row bits `16 b + 54 .. 16 b + 69` (mod 256). -/
def spF (R b : Nat) : Nat := pack 1 (fun j => (R.testBit ((16 * b + j + 54) % 256)).toNat) 16

theorem spF_lt (R b : Nat) : spF R b < 2 ^ 16 := by
  have := pack_lt 1 (fun j => (R.testBit ((16 * b + j + 54) % 256)).toNat) 16 (fun i _ => Bool.toNat_lt _)
  unfold spF; simpa using this

theorem spF_tb (R b j : Nat) : (spF R b).testBit j = (decide (j < 16) && R.testBit ((16 * b + j + 54) % 256)) := by
  unfold spF
  rw [tb_bool_pack 1 (by decide) (fun j => R.testBit ((16 * b + j + 54) % 256))]
  simp [Nat.div_one, Nat.mod_one]

theorem spread (R : Nat) (hR : R < 2 ^ 256) :
    (dT2 ()) &&& (dK2 ()) * ((dT1 ()) &&& (dG ()) * R) = 2 ^ 54 * pack 17 (fun s => (R.testBit ((s + 54) % 256)).toNat) 272 := by
  rw [dG_pk, dT1_pk, dK2_pk, dT2_pk]
  have hY : pack 256 (fun _ => 1) 18 * R = pack 256 (fun _ => R) 18 := by rw [pack_mul]; simp only [Nat.one_mul]
  have hZ : 2 ^ 54 * pack 272 (fun _ => 2 ^ 16 - 1) 17 &&& pack 256 (fun _ => R) 18 =
      2 ^ 54 * pack 272 (spF R) 17 := by
    apply Nat.eq_of_testBit_eq; intro q
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
      testBit_pack 272 (by decide) (fun _ => 2 ^ 16 - 1) 17 (fun _ _ => by decide),
      testBit_pack 256 (by decide) (fun _ => R) 18 (fun _ _ => hR),
      testBit_pack 272 (by decide) (spF R) 17 (fun b _ => Nat.lt_of_lt_of_le (spF_lt R b) (by decide)),
      spF_tb, Nat.testBit_two_pow_sub_one]
    by_cases h1 : 54 ≤ q
    · by_cases h2 : (q - 54) / 272 < 17
      · by_cases h3 : (q - 54) % 272 < 16
        · have e1 : q / 256 < 18 := by omega
          have e2 : (16 * ((q - 54) / 272) + (q - 54) % 272 + 54) % 256 = q % 256 := by omega
          simp [h1, h2, h3, e1, e2]
        · simp [h1, h2, h3]
      · simp [h1, h2]
    · simp [h1]
  rw [hY, hZ, Nat.mul_left_comm, Nat.mul_comm (pack 16 _ 16), pack_mul]
  have hL : ∀ b, spF R b * pack 16 (fun _ => 1) 16 = pack 16 (fun _ => spF R b) 16 := by
    intro b; rw [Nat.mul_comm, pack_mul]; simp only [Nat.one_mul]
  simp only [hL]
  have hlt2 : ∀ b, pack 16 (fun _ => spF R b) 16 < 2 ^ 272 := fun b =>
    Nat.lt_of_lt_of_le (pack_lt 16 _ 16 (fun _ _ => spF_lt R b)) (by decide)
  apply Nat.eq_of_testBit_eq; intro q
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    testBit_pack 17 (by decide) (fun _ => 1) 272 (fun _ _ => by decide), one_tb,
    testBit_pack 272 (by decide) (fun b => pack 16 (fun _ => spF R b) 16) 17 (fun b _ => hlt2 b),
    testBit_pack 16 (by decide) (fun _ => spF R ((q - 54) / 272)) 16 (fun _ _ => spF_lt R _), spF_tb,
    tb_bool_pack 17 (by decide) (fun s => R.testBit ((s + 54) % 256)) 272]
  by_cases h1 : 54 ≤ q
  · by_cases h2 : (q - 54) / 17 < 272
    · by_cases h3 : (q - 54) % 17 = 0
      · have e1 : (q - 54) / 272 < 17 := by omega
        have e2 : (q - 54) % 272 / 16 < 16 := by omega
        have e3 : (q - 54) % 272 % 16 < 16 := by omega
        obtain ⟨a, j, hj, hq⟩ : ∃ a j, j < 16 ∧ q - 54 = 17 * j + 272 * a :=
          ⟨(q - 54) / 17 / 16, (q - 54) / 17 % 16, Nat.mod_lt _ (by decide), by omega⟩
        have tj : ∀ j < 16, 17 * j / 16 = j ∧ 17 * j % 16 = j ∧ 17 * j < 272 := by decide
        have f1 : (17 * j + 272 * a) / 272 = a := by
          rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (tj j hj).2.2, Nat.zero_add]
        have f2 : (17 * j + 272 * a) % 272 = 17 * j := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (tj j hj).2.2]
        have f5 : (17 * j + 272 * a) / 17 = j + 16 * a := by
          rw [show 272 * a = 17 * (16 * a) by omega, Nat.add_mul_div_left _ _ (by decide),
            Nat.mul_div_cancel_left _ (by decide)]
        have f6 : (17 * j + 272 * a) % 16 = j := by
          rw [show 272 * a = 16 * (17 * a) by omega, Nat.add_mul_mod_self_left, (tj j hj).2.1]
        rw [hq] at e1 e2 e3 ⊢
        rw [f1, f2, (tj j hj).1, (tj j hj).2.1, f5]
        have ha : a < 17 := by omega
        have e7 : (16 * a + j + 54) % 256 = (j + 16 * a + 54) % 256 := by rw [Nat.add_comm (16 * a) j]
        simp [h1, ha, hj, e7, Bool.and_assoc]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

/-! #### The steps -/

/-- Cell bit held by slot `s` after `k` steps (cell `(s - 8 - k) mod 256`). -/
def cb (row : List Bool) (k s : Nat) : Bool := (encodeRow (iterRow k row)).testBit ((s + 504 - k) % 256)

/-- Slot values after `k ≤ 7` steps: `cell + 8` on the valid slots `2 k .. 271`. -/
def stA (row : List Bool) (k s : Nat) : Nat := if 2 * k ≤ s ∧ s < 272 then (cb row k s).toNat + 8 else 0

/-- Slot values after the last step: the cell on slots `16 .. 271`. -/
def stF (row : List Bool) (s : Nat) : Nat := if 16 ≤ s ∧ s < 272 then (cb row 8 s).toNat else 0

/-- The state after `k` steps (slots based at bit `54 + 4 k`). -/
def Xs (row : List Bool) (k : Nat) : Nat := 2 ^ (54 + 4 * k) * pack 17 (stA row k) 274

theorem cb_succ (row : List Bool) (hrow : row.length = 256) (k s : Nat) (hs : 2 ≤ s) (hk : k ≤ 7) :
    cb row (k + 1) s = rule110 (cb row k (s - 2)) (cb row k (s - 1)) (cb row k s) := by
  unfold cb
  rw [rowBit_succ row hrow, decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,
    show ((s + 504 - (k + 1)) % 256 + 255) % 256 = (s - 2 + 504 - k) % 256 by omega,
    show (s + 504 - (k + 1)) % 256 = (s - 1 + 504 - k) % 256 by omega,
    show ((s - 1 + 504 - k) % 256 + 1) % 256 = (s + 504 - k) % 256 by omega]

theorem lane144 (l c r : Bool) :
    ((l.toNat + 8) * 2 + (c.toNat + 8) * 8 + (r.toNat + 8) * 15) &&& 144 = ((rule110 l c r).toNat + 8) * 2 ^ 4 := by
  cases l <;> cases c <;> cases r <;> decide

theorem lane16 (l c r : Bool) :
    ((l.toNat + 8) * 2 + (c.toNat + 8) * 8 + (r.toNat + 8) * 15) &&& 16 = (rule110 l c r).toNat * 2 ^ 4 := by
  cases l <;> cases c <;> cases r <;> decide

theorem init_state (row : List Bool) (hr : encodeRow row < 2 ^ 256 - 1) :
    (dK8 ()) + 2 ^ 54 * pack 17 (fun s => ((encodeRow row * 2 ^ 62 % (2 ^ 256 - 1)).testBit ((s + 54) % 256)).toNat) 272 =
      Xs row 0 := by
  rw [dK8_pk, ← Nat.mul_add, pack_add]
  unfold Xs
  rw [show 54 + 4 * 0 = 54 from rfl]
  refine congrArg (fun x => 2 ^ 54 * x) ?_
  rw [pack_tail 17 (stA row 0) 272 274 (by decide) (fun i h1 _ => by unfold stA; rw [ite_eq_right (by omega)])]
  apply pack_congr; intro s hs
  unfold stA cb
  rw [ite_eq_left ⟨by omega, hs⟩, rot62_mod _ hr, rot62_bit _ _ (by omega) (Nat.mod_lt _ (by decide)),
    show ((s + 54) % 256 + 194) % 256 = (s + 504 - 0) % 256 by omega, show iterRow 0 row = row from rfl]
  omega

theorem dstep_gen (k lane : Nat) (hk : k ≤ 7) (hl : lane < 2 ^ 17) (f : Nat → Nat)
    (hf0 : ∀ s, 272 ≤ s → f s = 0) (hfb : ∀ s, f s ≤ 9) :
    dMask lane k &&& (dM ()) * (2 ^ (54 + 4 * k) * pack 17 f 274) =
      2 ^ (54 + 4 * k) * pack 17 (fun s => if 2 * k + 2 ≤ s ∧ s < 272 then
        (f (s - 2) * 2 + f (s - 1) * 8 + f s * 15) &&& lane else 0) 274 := by
  have hP1 : pack 17 f 274 * 2 ^ 17 = pack 17 (sh f) 274 := pack_sh' 17 f 274 (by decide) (hf0 _ (by decide))
  have hP2 : pack 17 (sh f) 274 * 2 ^ 17 = pack 17 (sh (sh f)) 274 :=
    pack_sh' 17 (sh f) 274 (by decide) (by simp [sh, hf0 272 (by decide)])
  have hsb : ∀ s, sh f s ≤ 9 := fun s => by
    unfold sh; split
    · omega
    · exact hfb _
  have hssb : ∀ s, sh (sh f) s ≤ 9 := fun s => by
    unfold sh; split
    · omega
    · exact hsb _
  have h17 : (2 : Nat) ^ 17 = 131072 := by decide
  have hmul : (dM ()) * (2 ^ (54 + 4 * k) * pack 17 f 274) = 2 ^ (54 + 4 * k) *
      pack 17 (fun s => sh (sh f) s * 2 + sh f s * 8 + f s * 15) 274 := by
    rw [← pack_add, ← pack_add, ← pack_mul, ← pack_mul, ← pack_mul, ← hP2, ← hP1, dM_eq,
      show (2 : Nat) ^ 35 = 2 ^ 17 * 2 ^ 17 * 2 by decide, show (2 : Nat) ^ 20 = 2 ^ 17 * 8 by decide]
    generalize 2 ^ (54 + 4 * k) = A
    generalize pack 17 f 274 = P
    generalize (2 : Nat) ^ 17 = B
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl
  rw [dMask_pk lane k hk, hmul, land_two_pow_mul,
    pack_land 17 (by decide) 274 _ _ (fun s _ => by split <;> omega)
      (fun s _ => by have := hssb s; have := hsb s; have := hfb s; omega)]
  refine congrArg (fun x => 2 ^ (54 + 4 * k) * x) ?_
  apply pack_congr; intro s hs
  by_cases h : 2 * k + 2 ≤ s ∧ s < 272
  · rw [ite_eq_left h, ite_eq_left h, Nat.and_comm]
    simp [sh, show s ≠ 0 by omega, show s - 1 ≠ 0 by omega, show s - 1 - 1 = s - 2 by omega]
  · rw [ite_eq_right h, ite_eq_right h, Nat.zero_and]

theorem stA_lt (row : List Bool) (k : Nat) :
    (∀ s, 272 ≤ s → stA row k s = 0) ∧ (∀ s, stA row k s ≤ 9) := by
  refine ⟨fun s hs => by unfold stA; rw [ite_eq_right (by omega)], fun s => ?_⟩
  unfold stA; split
  · have := Bool.toNat_lt (cb row k s); omega
  · omega

theorem dstep (row : List Bool) (hrow : row.length = 256) (k : Nat) (hk : k ≤ 6) (k' : Nat) (hk' : k' = k + 1) :
    dMask 144 k &&& (dM ()) * Xs row k = Xs row k' := by
  subst hk'
  unfold Xs
  rw [dstep_gen k 144 (by omega) (by decide) (stA row k) (stA_lt row k).1 (stA_lt row k).2,
    show (2 : Nat) ^ (54 + 4 * (k + 1)) = 2 ^ (54 + 4 * k) * 2 ^ 4 by rw [← Nat.pow_add, show 54 + 4 * k + 4 = 54 + 4 * (k + 1) by omega], Nat.mul_assoc]
  refine congrArg (fun x => 2 ^ (54 + 4 * k) * x) ?_
  rw [Nat.mul_comm (2 ^ 4) (pack 17 (stA row (k + 1)) 274), pack_mul]
  apply pack_congr; intro s hs
  by_cases h : 2 * k + 2 ≤ s ∧ s < 272
  · rw [ite_eq_left h]
    unfold stA
    rw [ite_eq_left (show 2 * k ≤ s - 2 ∧ s - 2 < 272 by omega), ite_eq_left (show 2 * k ≤ s - 1 ∧ s - 1 < 272 by omega),
      ite_eq_left (show 2 * k ≤ s ∧ s < 272 by omega), ite_eq_left (show 2 * (k + 1) ≤ s ∧ s < 272 by omega),
      cb_succ row hrow k s (by omega) (by omega), lane144]
  · rw [ite_eq_right h]
    unfold stA
    rw [ite_eq_right (by omega), Nat.zero_mul]

theorem dstep_last (row : List Bool) (hrow : row.length = 256) :
    dMask 16 7 &&& (dM ()) * Xs row 7 = 2 ^ 86 * pack 17 (stF row) 274 := by
  unfold Xs
  rw [dstep_gen 7 16 (by omega) (by decide) (stA row 7) (stA_lt row 7).1 (stA_lt row 7).2,
    show (2 : Nat) ^ 86 = 2 ^ (54 + 4 * 7) * 2 ^ 4 by decide, Nat.mul_assoc]
  refine congrArg (fun x => 2 ^ (54 + 4 * 7) * x) ?_
  rw [Nat.mul_comm (2 ^ 4) (pack 17 (stF row) 274), pack_mul]
  apply pack_congr; intro s hs
  by_cases h : 2 * 7 + 2 ≤ s ∧ s < 272
  · rw [ite_eq_left h]
    unfold stA stF
    rw [ite_eq_left (show 2 * 7 ≤ s - 2 ∧ s - 2 < 272 by omega), ite_eq_left (show 2 * 7 ≤ s - 1 ∧ s - 1 < 272 by omega),
      ite_eq_left (show 2 * 7 ≤ s ∧ s < 272 by omega), ite_eq_left (show 16 ≤ s ∧ s < 272 by omega),
      cb_succ row hrow 7 s (by omega) (by omega), lane16]
  · rw [ite_eq_right h]
    unfold stF
    rw [ite_eq_right (by omega), Nat.zero_mul]

/-! #### The read-out -/

/-- Cell `i` of the final row as held by slot `16 + i` (false from `i = 256` on). -/
def xb (row : List Bool) (i : Nat) : Bool := decide (i < 256) && cb row 8 (16 + i)

/-- Copies of `XC` at 16-bit spacing: bits never collide when the bits of `XC` sit at multiples of 17. -/
theorem sbit (XC : Nat) (hX : ∀ a, XC.testBit a = true → a % 17 = 0) : ∀ m, m ≤ 17 → ∀ q,
    ((pack 16 (fun _ => XC) m).testBit q = true ↔ ∃ k, k < m ∧ 16 * k ≤ q ∧ XC.testBit (q - 16 * k) = true) := by
  intro m
  induction m with
  | zero => intro _ q; simp [pack]
  | succ m ih =>
    intro hm q
    have hdis : pack 16 (fun _ => XC) m &&& XC * 2 ^ (16 * m) = 0 := by
      apply Nat.eq_of_testBit_eq; intro p
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_mul_two_pow]
      cases h1 : (pack 16 (fun _ => XC) m).testBit p
      · rfl
      · obtain ⟨k, hk, hk1, hk2⟩ := (ih (by omega) p).1 h1
        by_cases hp : 16 * m ≤ p
        · simp only [hp, decide_true, Bool.true_and]
          cases h2 : XC.testBit (p - 16 * m)
          · rfl
          · exfalso
            have a1 := hX _ hk2
            have a2 := hX _ h2
            omega
        · simp [hp]
    show (pack 16 (fun _ => XC) m + XC * 2 ^ (16 * m)).testBit q = true ↔ _
    rw [add_eq_or_of_and _ _ hdis, Nat.testBit_or, Bool.or_eq_true, ih (by omega), Nat.testBit_mul_two_pow]
    constructor
    · rintro (⟨k, hk, h1, h2⟩ | h)
      · exact ⟨k, by omega, h1, h2⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨m, by omega, h.1, h.2⟩
    · rintro ⟨k, hk, h1, h2⟩
      by_cases hkm : k < m
      · exact Or.inl ⟨k, hkm, h1, h2⟩
      · have : k = m := by omega
        subst this
        exact Or.inr (by simp [h1, h2])

theorem pow272 (a : Nat) : 2 ^ a % (2 ^ 272 - 1) = 2 ^ (a % 272) % (2 ^ 272 - 1) := by
  have e1 : (2 : Nat) ^ 272 % (2 ^ 272 - 1) = 1 := by decide
  conv => lhs; rw [← Nat.div_add_mod a 272, Nat.pow_add, Nat.pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, e1, Nat.one_pow, Nat.mod_eq_of_lt (show 1 < 2 ^ 272 - 1 by decide), Nat.one_mul,
    Nat.mod_mod]

theorem pack289_mod (g : Nat → Nat) (k : Nat) :
    pack 289 g k % (2 ^ 272 - 1) = pack 17 g k % (2 ^ 272 - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pack]
    rw [Nat.add_mod, ih, Nat.mul_mod (g k), pow272 (289 * k), show 289 * k % 272 = 17 * k % 272 by omega,
      ← pow272, ← Nat.mul_mod, ← Nat.add_mod]

theorem pack_regroup17 (h : Nat → Nat) : ∀ k,
    pack 17 (fun b => pack 1 (fun j => h (17 * b + j)) 17) k = pack 1 h (17 * k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show pack 17 (fun b => pack 1 (fun j => h (17 * b + j)) 17) k + pack 1 (fun j => h (17 * k + j)) 17 * 2 ^ (17 * k) = _
    rw [ih, pack_append' 1 h (17 * k) 17 (17 * (k + 1)) (by omega), Nat.one_mul,
      Nat.mul_comm (pack 1 (fun j => h (17 * k + j)) 17)]

theorem readout (row : List Bool) (hrow : row.length = 256) :
    ((dTR ()) &&& (dKR ()) * (2 ^ 86 * pack 17 (stF row) 274)) % (dMR ()) = encodeRow (iterRow 8 row) := by
  -- the 256 final cells, slots 16 .. 271
  have ha : pack 17 (stF row) 274 = 2 ^ (17 * 16) * pack 17 (fun i => (xb row i).toNat) 256 := by
    rw [pack_tail 17 _ 272 274 (by decide) (fun i h1 _ => by unfold stF; rw [ite_eq_right (by omega)]),
      pack_append' 17 _ 16 256 272 rfl,
      pack_zero 17 _ 16 (fun i hi => by unfold stF; rw [ite_eq_right (by omega)]), Nat.zero_add]
    refine congrArg (fun x => 2 ^ (17 * 16) * x) ?_
    apply pack_congr; intro i hi
    unfold stF xb
    rw [ite_eq_left ⟨by omega, by omega⟩]
    simp [hi]
  generalize hXC : pack 17 (fun i => (xb row i).toNat) 256 = XC at ha
  have hXtb : ∀ a, XC.testBit a = (decide (a / 17 < 256) && (decide (a % 17 = 0) && xb row (a / 17))) := by
    intro a; rw [← hXC, tb_bool_pack 17 (by decide)]
  have hX : ∀ a, XC.testBit a = true → a % 17 = 0 := by
    intro a h; rw [hXtb] at h; simp at h; exact h.2.1
  have hb : (dKR ()) * (2 ^ 86 * pack 17 (stF row) 274) = 2 ^ 560 * pack 16 (fun _ => XC) 17 := by
    rw [dKR_pk, ha, show (2 : Nat) ^ 560 = 2 ^ 202 * (2 ^ 86 * 2 ^ (17 * 16)) by rw [← Nat.pow_add, ← Nat.pow_add]]
    have hK : pack 16 (fun _ => 1) 17 * XC = pack 16 (fun _ => XC) 17 := by rw [pack_mul]; simp only [Nat.one_mul]
    rw [← hK]
    generalize pack 16 (fun _ => 1) 17 = K
    generalize (2 : Nat) ^ 202 = A
    generalize (2 : Nat) ^ 86 = B
    generalize (2 : Nat) ^ (17 * 16) = C
    ac_rfl
  have gtb : ∀ b j, (pack 1 (fun j => (xb row (17 * b + j)).toNat) 17).testBit j = (decide (j < 17) && xb row (17 * b + j)) := by
    intro b j
    rw [tb_bool_pack 1 (by decide) (fun j => xb row (17 * b + j))]
    simp [Nat.div_one, Nat.mod_one]
  have glt : ∀ b, pack 1 (fun j => (xb row (17 * b + j)).toNat) 17 < 2 ^ 289 := fun b =>
    Nat.lt_of_lt_of_le (pack_lt 1 _ 17 (fun _ _ => Bool.toNat_lt _)) (by decide)
  have hd : 2 ^ 816 * pack 289 (fun _ => 2 ^ 17 - 1) 16 &&& 2 ^ 560 * pack 16 (fun _ => XC) 17 =
      2 ^ 816 * pack 289 (fun b => pack 1 (fun j => (xb row (17 * b + j)).toNat) 17) 16 := by
    apply Nat.eq_of_testBit_eq; intro q
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
      testBit_pack 289 (by decide) (fun _ => 2 ^ 17 - 1) 16 (fun _ _ => by decide), Nat.testBit_two_pow_sub_one,
      testBit_pack 289 (by decide) _ 16 (fun b _ => glt b), gtb]
    by_cases h : 816 ≤ q ∧ (q - 816) / 289 < 16 ∧ (q - 816) % 289 < 17
    · have h560 : 560 ≤ q := by omega
      simp only [ge_iff_le, h.1, h.2.1, h.2.2, h560, decide_true, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      rw [sbit XC hX 17 (Nat.le_refl _)]
      constructor
      · rintro ⟨k, hk, h1, h2⟩
        rw [hXtb] at h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        have e : (q - 560 - 16 * k) / 17 = 17 * ((q - 816) / 289) + (q - 816) % 289 := by omega
        rw [e] at h2
        exact h2.2.2
      · intro hx
        have hlt : 17 * ((q - 816) / 289) + (q - 816) % 289 < 256 := by
          unfold xb at hx; simp only [Bool.and_eq_true, decide_eq_true_eq] at hx; exact hx.1
        refine ⟨16 - (q - 816) % 289, by omega, by omega, ?_⟩
        have e : (q - 560 - 16 * (16 - (q - 816) % 289)) / 17 = 17 * ((q - 816) / 289) + (q - 816) % 289 := by
          omega
        have e2 : (q - 560 - 16 * (16 - (q - 816) % 289)) % 17 = 0 := by omega
        rw [hXtb, e, e2]
        simp [hx, hlt]
    · by_cases h1 : 816 ≤ q
      · by_cases h2 : (q - 816) / 289 < 16
        · have h3 : ¬ (q - 816) % 289 < 17 := fun h3 => h ⟨h1, h2, h3⟩
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
  have hlt : pack 1 (fun i => (xb row i).toNat) 256 < 2 ^ 272 - 1 :=
    Nat.lt_of_lt_of_le (pack_lt 1 _ 256 (fun _ _ => Bool.toNat_lt _)) (by decide)
  rw [hb, dTR_pk, hd, dMR_eq, Nat.mul_mod, pow272, show 816 % 272 = 0 by decide, Nat.pow_zero,
    show (1 : Nat) % (2 ^ 272 - 1) = 1 by decide, Nat.one_mul, Nat.mod_mod, pack289_mod,
    pack_regroup17 (fun i => (xb row i).toNat) 16,
    pack_tail 1 _ 256 (17 * 16) (by decide) (fun i h1 _ => by simp [xb, show ¬ i < 256 by omega]),
    Nat.mod_eq_of_lt hlt]
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_bool_pack 1 (by decide)]
  simp only [Nat.div_one, Nat.mod_one]
  by_cases hi : i < 256
  · unfold xb cb
    rw [show (16 + i + 504 - 8) % 256 = i by omega]
    simp [hi]
  · have hl := encodeRow_lt' (iterRow 8 row)
    rw [length_iterRow, hrow] at hl
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [hi]

/-! #### Assembly -/

theorem tailD_spec (row : List Bool) (hrow : row.length = 256) (hr : encodeRow row < 2 ^ 256 - 1) :
    tailD (encodeRow row * 2 ^ 62 % (2 ^ 256 - 1)) = encodeRow (iterRow 8 row) := by
  have hR : encodeRow row * 2 ^ 62 % (2 ^ 256 - 1) < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.sub_le _ _)
  unfold tailD
  dsimp only
  simp only [p_land, p_mul, p_add, p_mod]
  rw [spread _ hR, init_state row hr, dstep row hrow 0 (by decide) 1 rfl, dstep row hrow 1 (by decide) 2 rfl,
    dstep row hrow 2 (by decide) 3 rfl, dstep row hrow 3 (by decide) 4 rfl, dstep row hrow 4 (by decide) 5 rfl,
    dstep row hrow 5 (by decide) 6 rfl, dstep row hrow 6 (by decide) 7 rfl, dstep_last row hrow, readout row hrow]

/-- The generator of `coreL` (copied proof of `coreL_eq`, ending at the gathered row). -/
theorem genR_eq (t n seed : Nat) (ht : t ≤ 31) (hs : seed < 2 ^ 32) (hn : n = t * 2 ^ 32 + seed) :
    genR t n = pack 1 (gR seed) 256 * 2 ^ 62 % (2 ^ 256 - 1) := by
  have hd : (1 : Nat) ≤ 65 := by decide
  have h32 : (2 : Nat) ^ 32 - 1 < 2 ^ 65 := by decide
  have hG : (2 ^ (65 * 256) - 1) / (2 ^ 65 - 1) = pack 65 (fun _ => 1) 256 := by
    rw [pack_one_eq 65 256 hd]
  have hH : (256 * 2 ^ (65 * 256) - pack 65 (fun _ => 1) 256) / (2 ^ 65 - 1) =
      pack 65 (fun i => i + 1) 256 := by
    rw [pack_succ_eq 65 256 hd]
  have hHG : pack 65 (fun i => i + 1) 256 - pack 65 (fun _ => 1) 256 = pack 65 (fun i => i) 256 := by
    rw [← pack_add]; omega
  have hQ : 0x9e3779b9 * (65 * pack 65 (fun i => i) 256 &&& 255 * pack 65 (fun _ => 1) 256) =
      pack 65 (fun l => sig l * 0x9e3779b9) 256 := by
    rw [Nat.mul_comm 65, Nat.mul_comm 255, pack_mul, pack_mul,
      pack_land 65 hd 256 _ _ (fun i hi => by omega) (fun _ _ => by decide),
      Nat.mul_comm, pack_mul]
    apply pack_congr; intro i _
    rw [Nat.one_mul, show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mul_comm i 65]
    rfl
  have hGm : pack 65 (fun _ => 1) 256 - 1 = pack 65 (fun l => if l = 0 then 0 else 1) 256 := by
    have e1 : pack 65 (fun _ => 1) 256 = pack 65 (fun l => if l = 0 then 0 else 1) 256 +
        pack 65 (fun i => if i = 0 then 1 else 0) 256 := by
      rw [pack_add]; apply pack_congr; intro i _; split <;> rfl
    rw [e1, pack_single 65 0 256 (by decide)]
    simp
  have h2 : pack 65 (fun l => if l = 0 then 1 else 0) 256 * 2 = 2 := by
    rw [pack_single 65 0 256 (by decide)]
  -- the lanes with the 2^48 offset
  have hX : ∀ s : Nat, s * pack 65 (fun l => if l = 0 then 0 else 1) 256 +
      (pack 65 (fun l => sig l * 0x9e3779b9) 256 + 0x9e3779b9 * pack 65 (fun l => if l = 0 then 0 else 1) 256 + 2) =
      pack 65 (laneF s) 256 := by
    intro s
    rw [← h2, Nat.mul_comm s, Nat.mul_comm 0x9e3779b9, pack_mul, pack_mul, pack_mul, pack_add,
      pack_add, pack_add]
    apply pack_congr; intro i _
    unfold laneF xL
    by_cases h : i = 0
    · subst h; simp [sig]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; omega
  have hle : t * 2 ^ 32 ≤ 2 ^ 48 :=
    Nat.le_trans (Nat.mul_le_mul_right _ ht) (by decide)
  have hK : ∀ P : Nat, (2 ^ 48 - t * 2 ^ 32) * P + P * n = (seed + 2 ^ 48) * P := by
    intro P
    have h1 : t * 2 ^ 32 * P ≤ 2 ^ 48 * P := Nat.mul_le_mul_right _ hle
    rw [hn, Nat.mul_add, Nat.sub_mul, Nat.add_mul, Nat.mul_comm P (t * 2 ^ 32), Nat.mul_comm P seed]
    omega
  have hXN : pack 65 (fun l => sig l * 0x9e3779b9) 256 + 0x9e3779b9 * pack 65 (fun l => if l = 0 then 0 else 1) 256 + 2 +
      (2 ^ 48 - t * 2 ^ 32) * pack 65 (fun l => if l = 0 then 0 else 1) 256 +
      pack 65 (fun l => if l = 0 then 0 else 1) 256 * n = pack 65 (laneF (seed + 2 ^ 48)) 256 := by
    rw [Nat.add_assoc _ ((2 ^ 48 - t * 2 ^ 32) * _), hK, Nat.add_comm]
    exact hX (seed + 2 ^ 48)
  have hM : 0xffffffff * pack 65 (fun _ => 1) 256 = pack 65 (fun _ => 2 ^ 32 - 1) 256 := by
    rw [Nat.mul_comm, pack_mul]
  have hxb : ∀ i < 256, laneF (seed + 2 ^ 48) i < 2 ^ 65 := by
    intro i _
    unfold laneF
    split
    · decide
    · rw [xL_add48]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (xL_sig_lt seed i hs) _) (by decide)
  have hA : pack 65 (fun _ => 2 ^ 32 - 1) 256 &&& (pack 65 (laneF (seed + 2 ^ 48)) 256 ^^^
      (pack 65 (laneF (seed + 2 ^ 48)) 256 >>> 16)) = pack 65 (fun l => aF (laneF seed l)) 256 := by
    rw [Nat.and_comm, pack_xorshr_mask 65 hd 256 _ hxb 16 32 (by decide) (by decide)]
    apply pack_congr; intro i _
    show aF (laneF (seed + 2 ^ 48) i) = aF (laneF seed i)
    unfold laneF
    split
    · rfl
    · rw [xL_add48, aF_add48]
  have hY : pack 65 (fun _ => 2 ^ 32 - 1) 256 &&& (0x7feb352d * pack 65 (fun l => aF (laneF seed l)) 256) =
      pack 65 (fun l => yF (laneF seed l)) 256 := by
    rw [Nat.and_comm, Nat.mul_comm, pack_mul, pack_land 65 hd 256 _ _
      (fun i _ => by
        have : aF (laneF seed i) < 2 ^ 32 := Nat.and_lt_two_pow _ (by decide)
        omega) (fun _ _ => h32)]
    rfl
  have hyb : ∀ i < 256, yF (laneF seed i) < 2 ^ 65 := fun i _ =>
    Nat.lt_of_lt_of_le (Nat.and_lt_two_pow _ (show 2 ^ 32 - 1 < 2 ^ 32 by decide)) (by decide)
  have hU : pack 65 (fun _ => 2 ^ 32 - 1) 256 &&& (pack 65 (fun l => yF (laneF seed l)) 256 ^^^
      (pack 65 (fun l => yF (laneF seed l)) 256 >>> 15)) = pack 65 (fun l => uF (laneF seed l)) 256 := by
    rw [Nat.and_comm]
    exact pack_xorshr_mask 65 hd 256 _ hyb 15 32 (by decide) (by decide)
  have hmask : pack 65 (fun _ => 1) 256 - 2 ^ (65 * 193) = pack 65 (fun i => if i = 193 then 0 else 1) 256 := by
    have e1 : pack 65 (fun _ => 1) 256 = pack 65 (fun i => if i = 193 then 0 else 1) 256 +
        pack 65 (fun i => if i = 193 then 1 else 0) 256 := by
      rw [pack_add]; apply pack_congr; intro i _; split <;> rfl
    rw [e1, pack_single 65 193 256 (by decide)]; omega
  have hV : (0x80000000 * pack 65 (fun i => if i = 193 then 0 else 1) 256) &&&
      (0x846ca68b * pack 65 (fun l => uF (laneF seed l)) 256) =
      pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 * 2 ^ 31 := by
    rw [Nat.and_comm, Nat.mul_comm 0x846ca68b, Nat.mul_comm 0x80000000, pack_mul, pack_mul,
      pack_land 65 hd 256 _ _ (fun i _ => by have := uF_lt (laneF seed i); omega)
        (fun i _ => by split <;> decide), pack_mul]
    apply pack_congr; intro i _
    rw [show (0x80000000 : Nat) = 2 ^ 31 by decide]
    unfold rbF
    by_cases h : i = 193
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right h, Nat.one_mul, and_pow_eq]
      split <;> simp
  have hgath : pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 % (2 ^ 256 - 1) =
      pack 1 (gR seed) 256 := by
    have hlt : pack 1 (gR seed) 256 < 2 ^ 256 - 1 := by
      have := initRowFor_lt seed; rwa [← gR_row seed hs] at this
    have hcell : ∀ j < 256, (fun l => if l = 193 then 0 else rbF (laneF seed l)) (193 * j % 256) = gR seed j := by
      intro j hj
      dsimp only
      have hsig := sig_inv j hj
      generalize hl : 193 * j % 256 = l at hsig
      unfold gR
      by_cases h0 : j = 0
      · subst h0
        have : l = 0 := by rw [← hl]
        subst this; simp [laneF, rbF_two]
      · by_cases h1 : j = 1
        · subst h1
          have : l = 193 := by rw [← hl]
          subst this; simp
        · have hl193 : l ≠ 193 := by intro h; subst h; exact h1 (by rw [← hsig]; decide)
          have hl0 : l ≠ 0 := by intro h; subst h; exact h0 (by rw [← hsig]; decide)
          rw [ite_eq_right hl193, ite_eq_right h0, ite_eq_right h1]
          unfold laneF
          rw [ite_eq_right hl0, hsig, rbF_xL]
    have hc : pack 1 (fun j => (fun l => if l = 193 then 0 else rbF (laneF seed l)) (193 * j % 256)) 256 =
        pack 1 (gR seed) 256 := by
      apply pack_congr; intro j hj
      exact hcell j hj
    rw [pack_mod_rep, psum_perm, hc, Nat.mod_eq_of_lt hlt]
  have hmodL : 2 ^ 31 * (pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 * 2 ^ 31) % (2 ^ 256 - 1) =
      pack 1 (gR seed) 256 * 2 ^ 62 % (2 ^ 256 - 1) := by
    have e : 2 ^ 31 * (pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 * 2 ^ 31) =
        pack 65 (fun l => if l = 193 then 0 else rbF (laneF seed l)) 256 * 2 ^ 62 := by
      rw [show (2 : Nat) ^ 62 = 2 ^ 31 * 2 ^ 31 by decide, Nat.mul_left_comm]
    rw [e, Nat.mul_mod, hgath, Nat.mul_mod (pack 1 (gR seed) 256), Nat.mod_mod]
  have hMa : 0xffffffff0000 * pack 65 (fun _ => 1) 256 = 2 ^ 16 * pack 65 (fun _ => 2 ^ 32 - 1) 256 := by
    rw [show (0xffffffff0000 : Nat) = 2 ^ 16 * 0xffffffff by decide, Nat.mul_assoc, hM]
  have hMu : 0x7fffffff80000000 * pack 65 (fun _ => 1) 256 = 2 ^ 31 * pack 65 (fun _ => 2 ^ 32 - 1) 256 := by
    rw [show (0x7fffffff80000000 : Nat) = 2 ^ 31 * 0xffffffff by decide, Nat.mul_assoc, hM]
  unfold genR
  dsimp only
  simp only [shl_one, p_add, p_mul, p_sub, p_div, p_mod, p_land, p_lor, p_xor, p_shr]
  rw [hG, hH, hHG, hQ, hGm, hXN, hMa, hMu, show (65536 : Nat) = 2 ^ 16 by decide, xs1, hA,
    Nat.mul_left_comm 0x7feb352d (2 ^ 16), land_two_pow_mul, hY,
    show (32768 : Nat) = 2 ^ 15 by decide, xs3 16 15 31 _ _ rfl, hU, hmask,
    show (0x4000000000000000 : Nat) = 2 ^ 31 * 0x80000000 by decide, Nat.mul_assoc (2 ^ 31) 0x80000000,
    Nat.mul_left_comm 0x846ca68b (2 ^ 31), land_two_pow_mul, hV, hmodL]

theorem coreD8_spec (n : Nat) (hn : Nat.shiftRight n 32 = 8) :
    coreD8 n = encodeRow (iterRow 8 (initRowFor (Nat.land n 0xffffffff))) := by
  have hs : Nat.land n 0xffffffff < 2 ^ 32 := Nat.and_lt_two_pow _ (by decide)
  have hnd : n = 8 * 2 ^ 32 + Nat.land n 0xffffffff := by
    rw [← hn, p_shr, p_land, Nat.shiftRight_eq_div_pow, show (0xffffffff : Nat) = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact (Nat.div_add_mod' n (2 ^ 32)).symm
  unfold coreD8
  rw [genR_eq 8 n _ (by decide) hs hnd, gR_row _ hs]
  exact tailD_spec _ (length_initRowFor _) (initRowFor_lt _)

/-- Closed literals of the permuted generator (lane `l` holds cell `(49 l + 128) % 256`; lane 128 is the
constant lane, lane 81 the masked lane of cell 1). -/
def eCt8 (_ : Unit) : Nat := 0x8014b8ab04e800004002ca2def59c000201162f2653fc0001006ccef4dd9500008027432b48960000400c0f6e1130c00020023ea33f0b400010091e3f564f100008039cdab8c440000401554ae3307c0002006e1434ff6c00010018c17c334d00007ffd3c6ef3720000401e99ee54dec000200b83e360e240001003dd67cbaa90000800fc6ef37200000400051500875c0002010268371cdc00010062eb7d420500008022516f7ace0000400996902a4cc000200102344b99400010088007dc96100008034dbefbe7c00004012dbd04c23c0002005a4d45c84c0001000ede0497bd000080476670022a0000401c21106dfac000200a47746d70400010033f3051f190000800ad53369580000402566508fd1c000200eea147e5bc000100590805a6750000801d5fb3ad06000040071db24368c0001fffc5c5582740001007e1d062dd10000802fea33f0b40000401062f2653fc000200468656912c00010004fa8cfc2d0000804274b4346200004019a8328716c00020090b0579fe40001002a0f8d838900008005e3779b9000004022ed72a8edc000200dada58ae9c0001004f248e0ae5000080186df7df3e00004004a4d45c84c000201250459bd5400010074398e92410000802af87822ec0000400dea147e5bc00020032bf675a0c0000fffb1715609d0000803d82f8669a000040172f54a032c0002007ce96868c4000100202c15e7f900008000f1bbcdc8000040207494c209c000200c71369777c0001004541166f55000080137c3c1176000040022bf675a0c000201113d6a86340001006a5616f6b10000802606bc55240000400b71369777c0002001ef87822ec0001008f6b177e0d00008038913c98d200004014b676b94ec00020069227931a400010016489e4c690000804b1bbcdc800000401dfbb6db25c000200b34c7a405c0001003b5d9ed3c50000800e8a8043ae00003fffb3188ebcc000200fd767b4f1400010060729f5b21000080211500875c00004008f858b093c0002000b3188ebcc00010085879fe27d000080339f80cb0a000040123d98d26ac000200555b89fa840001000c6526b0d9000080462a010eb80000401b82d8f441c0002009f858b093c000100317a2738350000800998c475e600004024c8191618c000200e9af8c17f4000100568f27bf910000801c2344b994000040067f7ac9afc0001fff76a99b4ac0001007ba42846ed0000802eadc4fd420000400fc4baeb86c00020041949ac3640001000281af154900008041384540f00000401909fb0d5dc0002008bbe9bd21c0001002796af9ca500008004a708a81e000040224f3b2f34c000200d5e89ce0d40001004cabb02401000080173188ebcc00004004069ce2cbc00020120129def8c00010071c0b0ab5d00008029bc092f7a0000400d4bdd04a2c0002002dcdab8c4400000000000000020000803c4689732800004016911d2679c00020077f7ac9afc0001001db338011500007fffb54cda560000401fd65d4850c000200c221ada9b400010042c8388871000080123fcd1e04000040018dbefbe7c0002010c4baeb86c00010067dd390fcd00008024ca4d61b20000400ad2ff1dbec0002001a06bc55240001008cf23997290000803754cda56000004014183f3f95c0002006430bd63dc00010013cfc0658500008049df4de90e0000401d5d7f616cc000200ae5abe729400010038e4c0ece10000800d4e11503c00003fff14e11503c000200f884bf814c0001005df9c1743d0000801fd89193ea000040085a2136dac000200063fcd1e04000100830ec1fb99000080326311d798000040119f6158b1c0002005069ce2cbc00010009ec48c9f500008044ed921b460000401ae4a17a88c0002009a93cf3b740001002f01495151000080085c5582740000402429e19c5fc000200e4bdd04a2c000100541649d8ad0000801ae6d5c62200004005e1434ff6c0001fff278dde6e4000100792b4a60090000802d715609d00000400f268371cdc0002003ca2def59c0001000008d12e650000803ffbd64d7e000040186bc393a4c00020086cce00454000100251dd1b5c1000080036a99b4ac00004021b103b57bc000200d0f6e1130c0001004a32d23d1d00008015f519f85a0000400368656912c0002011b20e221c40001006f47d2c479000080287f9a3c080000400cada58ae9c00020028dbefbe7c000100945cd34bd50000803b0a1a7fb600004015f2e5acc0c0002007305f0cd340001001b3a5a1a3100007ffe78dde6e40000401f3825ce97c000200bd2ff1dbec000100404f5aa18d00008011035e2a9200004000ef87822ec0002010759f2eaa400010065645b28e9000080238dde6e400000400a34c7a405c000200151500875c0001008a795bb04500008036185eb1ee000040137a07c5dcc0002005f3f0196140001001156e27ea100008048a2def59c0000401cbf47e7b3c000200a96902a4cc000100366be305fd0000800c11a25cca00003ffe76a99b4ac000200f39303b3840001005b80e38d590000801e9c22a07800004007bbe9bd21c000200014e11503c0001008095e414b50000803126a2e426000040110129def8c0002004b78125ef400010007736ae31100008043b12327d40000401a466a00cfc00020095a2136dac0001002c886b6a6d000080071fe68f02000040238baa22a6c000200dfcc147c64000100519d6bf1c900008019aa66d2b000004005430bd63dc00020129f6158b1c00010076b26c79250000802c34e7165e0000400e884bf814c00020037b12327d40000fffd8ff347810000803ebf675a0c00004017cd8c19ebc00020081db24368c00010022a4f3cedd000080022e2ac13a0000402112cc3bc2c000200cc0525454400010047b9f45639
def eCt4 (_ : Unit) : Nat := 0x8016b8ab04e800004003ca2def59c0002011e2f2653fc00010070cef4dd9500008029432b48960000400d0f6e1130c0002002bea33f0b400010095e3f564f10000803bcdab8c440000401654ae3307c000200761434ff6c0001001cc17c334d00007fff3c6ef3720000401f99ee54dec000200c03e360e2400010041d67cbaa900008011c6ef37200000400151500875c0002010a68371cdc00010066eb7d420500008024516f7ace0000400a96902a4cc000200182344b9940001008c007dc96100008036dbefbe7c00004013dbd04c23c000200624d45c84c00010012de0497bd000080496670022a0000401d21106dfac000200ac7746d70400010037f3051f190000800cd53369580000402666508fd1c000200f6a147e5bc0001005d0805a6750000801f5fb3ad06000040081db24368c000200045c558274000100821d062dd100008031ea33f0b40000401162f2653fc0002004e8656912c00010008fa8cfc2d0000804474b434620000401aa8328716c00020098b0579fe40001002e0f8d838900008007e3779b9000004023ed72a8edc000200e2da58ae9c00010053248e0ae50000801a6df7df3e00004005a4d45c84c0002012d0459bd5400010078398e92410000802cf87822ec0000400eea147e5bc0002003abf675a0c0000ffff1715609d0000803f82f8669a000040182f54a032c00020084e96868c4000100242c15e7f900008002f1bbcdc8000040217494c209c000200cf1369777c0001004941166f55000080157c3c1176000040032bf675a0c000201193d6a86340001006e5616f6b10000802806bc55240000400c71369777c00020026f87822ec000100936b177e0d0000803a913c98d200004015b676b94ec00020071227931a40001001a489e4c690000804d1bbcdc800000401efbb6db25c000200bb4c7a405c0001003f5d9ed3c5000080108a8043ae00004000b3188ebcc00020105767b4f1400010064729f5b21000080231500875c00004009f858b093c000200133188ebcc00010089879fe27d000080359f80cb0a000040133d98d26ac0002005d5b89fa84000100106526b0d9000080482a010eb80000401c82d8f441c000200a7858b093c000100357a2738350000800b98c475e600004025c8191618c000200f1af8c17f40001005a8f27bf910000801e2344b994000040077f7ac9afc0001ffff6a99b4ac0001007fa42846ed00008030adc4fd4200004010c4baeb86c00020049949ac3640001000681af154900008043384540f00000401a09fb0d5dc00020093be9bd21c0001002b96af9ca500008006a708a81e000040234f3b2f34c000200dde89ce0d400010050abb02401000080193188ebcc00004005069ce2cbc00020128129def8c00010075c0b0ab5d0000802bbc092f7a0000400e4bdd04a2c00020035cdab8c4400000000000000020000803e4689732800004017911d2679c0002007ff7ac9afc00010021b338011500008001b54cda5600004020d65d4850c000200ca21ada9b400010046c8388871000080143fcd1e04000040028dbefbe7c000201144baeb86c0001006bdd390fcd00008026ca4d61b20000400bd2ff1dbec0002002206bc552400010090f23997290000803954cda56000004015183f3f95c0002006c30bd63dc00010017cfc065850000804bdf4de90e0000401e5d7f616cc000200b65abe72940001003ce4c0ece10000800f4e11503c0000400014e11503c0002010084bf814c00010061f9c1743d00008021d89193ea000040095a2136dac0002000e3fcd1e04000100870ec1fb99000080346311d798000040129f6158b1c0002005869ce2cbc0001000dec48c9f500008046ed921b460000401be4a17a88c000200a293cf3b7400010033014951510000800a5c5582740000402529e19c5fc000200ecbdd04a2c000100581649d8ad0000801ce6d5c62200004006e1434ff6c0001fffa78dde6e40001007d2b4a60090000802f715609d000004010268371cdc00020044a2def59c0001000408d12e6500008041fbd64d7e000040196bc393a4c0002008ecce00454000100291dd1b5c1000080056a99b4ac00004022b103b57bc000200d8f6e1130c0001004e32d23d1d00008017f519f85a0000400468656912c0002012320e221c40001007347d2c4790000802a7f9a3c080000400dada58ae9c00020030dbefbe7c000100985cd34bd50000803d0a1a7fb600004016f2e5acc0c0002007b05f0cd340001001f3a5a1a310000800078dde6e4000040203825ce97c000200c52ff1dbec000100444f5aa18d00008013035e2a9200004001ef87822ec0002010f59f2eaa400010069645b28e9000080258dde6e400000400b34c7a405c0002001d1500875c0001008e795bb04500008038185eb1ee000040147a07c5dcc000200673f0196140001001556e27ea10000804aa2def59c0000401dbf47e7b3c000200b16902a4cc0001003a6be305fd0000800e11a25cca00003fff76a99b4ac000200fb9303b3840001005f80e38d59000080209c22a07800004008bbe9bd21c000200094e11503c0001008495e414b50000803326a2e426000040120129def8c0002005378125ef40001000b736ae31100008045b12327d40000401b466a00cfc0002009da2136dac00010030886b6a6d000080091fe68f02000040248baa22a6c000200e7cc147c64000100559d6bf1c90000801baa66d2b000004006430bd63dc00020131f6158b1c0001007ab26c79250000802e34e7165e0000400f884bf814c0002003fb12327d4000100018ff3478100008040bf675a0c00004018cd8c19ebc00020089db24368c00010026a4f3cedd000080042e2ac13a0000402212cc3bc2c000200d4052545440001004bb9f45639
def eGm (_ : Unit) : Nat := 0x8000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000000000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001
def eMa (_ : Unit) : Nat := 0x7fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff0000
def eMu (_ : Unit) : Nat := 0x3fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff80000000
def eVm (_ : Unit) : Nat := 0x20000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000000000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000

/-! ## Permuted gather (r11 CS-O): the spread in 3 ops, design D on `t = 4` and `t = 8`

The gather `mod (2^256 - 1)` places lane `l` at row bit `(65 l + 62) mod 256`; the lane-to-cell map is a free
closed choice. With lane `l` holding cell `(49 l + 128) mod 256`, slot `s` of the 17-bit frame reads row bit
`(17 s + 54) mod 256`, so 19 copies of the row at 256-bit spacing and one mask fill all 272 slots
(`17 * 256 = 0 mod 256` gives the halo slots for free). The spread is `land`, `mul`, `add K8`. -/

def eCell (l : Nat) : Nat := (49 * l + 128) % 256

/-- The generator of `coreL` with its closed operands passed as literals. -/
def genE (Ct Gm Ma Mu Vm n : Nat) : Nat :=
  let X := Nat.add Ct (Nat.mul Gm n)
  let A := Nat.land Ma (Nat.xor X (Nat.mul 65536 X))
  let Y := Nat.land Ma (Nat.mul 0x7feb352d A)
  let U := Nat.land Mu (Nat.xor Y (Nat.mul 32768 Y))
  let V := Nat.land Vm (Nat.mul 0x846ca68b U)
  Nat.mod V (Nat.sub (Nat.shiftLeft 1 256) 1)

/-- `genE` with separate A and Y masks (r18ca s4, unique operands): each arm passes its own mask literals, the shared
ones plus one garbage bit below `2^64`, where every generator operand is 0 (see `genU_eq`). -/
def genU (Ct Gm MaA MaY Mu Vm n : Nat) : Nat :=
  let X := Nat.add Ct (Nat.mul Gm n)
  let A := Nat.land MaA (Nat.xor X (Nat.mul 65536 X))
  let Y := Nat.land MaY (Nat.mul 0x7feb352d A)
  let U := Nat.land Mu (Nat.xor Y (Nat.mul 32768 Y))
  let V := Nat.land Vm (Nat.mul 0x846ca68b U)
  Nat.mod V (Nat.sub (Nat.shiftLeft 1 256) 1)

/-- 19 copies of a 256-bit row. -/
def eG (_ : Unit) : Nat := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 256 19)) 1) (Nat.sub (Nat.shiftLeft 1 256) 1)
/-- Read-out multiplier of the `t = 4` chain: 17 copies at 16-bit spacing, from bit 286. -/
def eKR4 (_ : Unit) : Nat := Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 17)) 1)
  (Nat.sub (Nat.shiftLeft 1 16) 1)) 286
/-- RO256 read-out multiplier of the C12 `t = 8` chain: 16 copies at 16-bit spacing, from bit 134. -/
def rKR8 (_ : Unit) : Nat := Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 16)) 1)
  (Nat.sub (Nat.shiftLeft 1 16) 1)) 134
/-- RO256 read-out multiplier of the SSB `t = 4` chain on its own frame (one bit up): 16 copies at 16-bit spacing,
from bit 237. -/
def rKR4 (_ : Unit) : Nat := Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 16)) 1)
  (Nat.sub (Nat.shiftLeft 1 16) 1)) 237
/-- RO256 read-out mask: 16 fields of 16 bits at 272-bit spacing, from bit `768 = 3 * 256`. -/
def rTR (_ : Unit) : Nat := Nat.shiftLeft (Nat.mul (Nat.sub (Nat.shiftLeft 1 16) 1)
  (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 272 16)) 1) (Nat.sub (Nat.shiftLeft 1 272) 1))) 768
def rMR (_ : Unit) : Nat := Nat.sub (Nat.shiftLeft 1 256) 1
/-- B63 step multiplier `2^63 + M` (r18ca s5): a literal of at least `2^63` is a one-limb big number in the kernel,
so no step converts a scalar operand. The extra `2^63 X` lands on slot bits 12 .. 16 three slots up, which no
mask keeps (see `plain_slot`). -/
def dM63 (_ : Unit) : Nat := Nat.add (Nat.shiftLeft 1 63) (dM ())

/-- `lane` in the `n` slots of 17 bits from slot `lo`, slots based at bit `b`. -/
def sMask (lane lo n b : Nat) : Nat := Nat.shiftLeft (Nat.mul lane (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 17 n)) 1)
  (Nat.sub (Nat.shiftLeft 1 17) 1))) (Nat.add b (Nat.mul 17 lo))
/-- Plain-step mask of the 274-slot frame after step `k + 1`: `lane` in slots `2 k + 2 .. 273`, based at `54 + 4 k`
(C12 uses `k = 0`). -/
def wMask (lane k : Nat) : Nat :=
  sMask lane (Nat.add (Nat.mul 2 k) 2) (Nat.sub 272 (Nat.mul 2 k)) (Nat.add 54 (Nat.mul 4 k))
/-- S1 multiplier `2^63 + 24 2^51 + 82 2^34 + 150 2^17 + 65` (r18ca s1, SSB): one step that also gives the AND pair of
the new cell and the next one. The B63 term `2^63` is folded into the weight 4120 of the left cell; it only reaches
slot bits 12 .. 16, which the mask does not keep. -/
def dS1 (_ : Unit) : Nat :=
  Nat.add (Nat.shiftLeft 4120 51) (Nat.add (Nat.shiftLeft 82 34) (Nat.add (Nat.shiftLeft 150 17) 65))
/-- Block B multiplier `2^68 + 96 2^51 + 150 2^34 + 231 2^17 + 129` (r18ca s1, SSB): two Rule 110 steps from
(cell, AND pair) slots, no constant, the result at bit 7. -/
def dB (_ : Unit) : Nat := Nat.add (Nat.shiftLeft 1 68) (Nat.add (Nat.shiftLeft 96 51)
  (Nat.add (Nat.shiftLeft 150 34) (Nat.add (Nat.shiftLeft 231 17) 129)))
/-- Block B'c multiplier `2^68 + 96 2^51 + 150 2^34 + 232 2^17 + 129` (r18ca s1, C12): two Rule 110 steps from
(cell, AND pair, constant 32) slots, the result at bit 7 and the constant 1 at bit 14. -/
def dBc (_ : Unit) : Nat := Nat.add (Nat.shiftLeft 1 68) (Nat.add (Nat.shiftLeft 96 51)
  (Nat.add (Nat.shiftLeft 150 34) (Nat.add (Nat.shiftLeft 232 17) 129)))
/-- Step S' multiplier `18 2^34 + 128 2^17 + 255` (r18ca s1, C12): one Rule 110 step from (cell, constant 128) slots,
the result at bit 8 and the constant 1 at bit 11. No `2^63` term: its input slot reaches 129. -/
def dSp (_ : Unit) : Nat := Nat.add (Nat.shiftLeft 18 34) (Nat.add (Nat.shiftLeft 128 17) 255)

/-! Unique operands (r18ca s4, SCU and C12U): every closed operand on an arm's path is its own literal in the export
(no hash-consed node shared between arms, so the kernel's instantiate cache misses less). Each change is inert:
an extra multiplier term `2^j X` lands on slot bits above every kept bit (slot sums stay below `2^17`), an extra
mask bit meets only zero bits, and the `t = 4` tail runs on its own frame one bit up. -/

/-- `t = 8` S1c multiplier `dS1 + 2^28`: the extra term lands on slot bit 11 one slot up, above the kept bits 4, 7, 9. -/
def dS1c (_ : Unit) : Nat := Nat.add (dS1 ()) (Nat.shiftLeft 1 28)
/-- `t = 4` plain-step multiplier `dM63 + 2^59` (slot bit 8 three slots up, above the kept bits 4 and 7). -/
def dM63u (_ : Unit) : Nat := Nat.add (dM63 ()) (Nat.shiftLeft 1 59)
/-- `t = 4` S1 multiplier `dS1 + 2^25` (slot bit 8 one slot up). -/
def dS1u (_ : Unit) : Nat := Nat.add (dS1 ()) (Nat.shiftLeft 1 25)
/-- `t = 4` block B multiplier `dB + 2^25` (slot bit 8 one slot up, above the kept bit 7). -/
def dBu (_ : Unit) : Nat := Nat.add (dB ()) (Nat.shiftLeft 1 25)
/-- `t = 4` spread multiplier: 19 copies of the row, one bit up (the `t = 4` frame is based one bit higher). -/
def eG4 (_ : Unit) : Nat := Nat.mul 2 (eG ())
/-- `t = 4` read-out mask: `rTR` plus a bit above every `t = 4` read-out product. -/
def rTR4 (_ : Unit) : Nat := Nat.add (rTR ()) (Nat.shiftLeft 1 5106)


/-! OR-spread literals (r19ca, f1 S1): fills `J` (ones below the frame top except the cell bits, written as a
difference so `inline%` folds it), first pieces P1 and second pieces P2 / P2c (S1 / S1c twins), read-out
multipliers moved with the masks. -/
def dJ4 (_ : Unit) : Nat := Nat.sub (Nat.sub (Nat.shiftLeft 1 4679) 1) (sMask 1 0 272 55)
def dJ8 (_ : Unit) : Nat := Nat.sub (Nat.sub (Nat.shiftLeft 1 4712) 1) (sMask 1 0 274 54)
def dP14 (_ : Unit) : Nat := Nat.add (Nat.shiftLeft 1 63) (Nat.add (Nat.shiftLeft 1 59)
  (Nat.add (Nat.shiftLeft 7 34) (Nat.add (Nat.shiftLeft 5 17) 69)))
def dP18 (_ : Unit) : Nat := Nat.add (Nat.shiftLeft 1 63) (Nat.add (Nat.shiftLeft 7 34) (Nat.add (Nat.shiftLeft 5 17) 69))
def dP24 (_ : Unit) : Nat := Nat.add (Nat.shiftLeft 63 51) (Nat.add (Nat.shiftLeft 37 34) (Nat.add (Nat.shiftLeft 29 17) 56))
def dP28 (_ : Unit) : Nat :=
  Nat.add (Nat.shiftLeft 255 51) (Nat.add (Nat.shiftLeft 37 34) (Nat.add (Nat.shiftLeft 221 17) 248))
/-- Second pieces scaled into `[2^63, 2^64)` (one-limb big): P2 times `2^7`, P2c times `2^5`; later masks and the
read-out multipliers move up by the same. -/
def dP24s (_ : Unit) : Nat := Nat.add (Nat.shiftLeft 63 58) (Nat.add (Nat.shiftLeft 37 41)
  (Nat.add (Nat.shiftLeft 29 24) (Nat.shiftLeft 56 7)))
def dP28s (_ : Unit) : Nat := Nat.add (Nat.shiftLeft 255 56) (Nat.add (Nat.shiftLeft 37 39)
  (Nat.add (Nat.shiftLeft 221 22) (Nat.shiftLeft 248 5)))
def rKR4o (_ : Unit) : Nat := Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 16)) 1)
  (Nat.sub (Nat.shiftLeft 1 16) 1)) 234
def rKR8o (_ : Unit) : Nat := Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 16)) 1)
  (Nat.sub (Nat.shiftLeft 1 16) 1)) 133

/-- `t = 8` (C12 with the OR-spread, r19ca): `X = J lor (eG R)`, P1 (`NOT y` and a constant), P2c (S1c twin on
complemented cells), block B'c, S', S1, block B, RO256 read-out (final cell grid at bit 395). -/
def tailE8 (R : Nat) : Nat :=
  let X := Nat.lor (dJ8 ()) (Nat.mul (eG ()) R)
  let X := Nat.land (sMask 36 2 272 54) (Nat.mul (dP18 ()) X)
  let X := Nat.land (sMask 656 5 269 59) (Nat.mul (dP28s ()) X)
  let X := Nat.land (sMask 16512 9 265 63) (Nat.mul (dBc ()) X)
  let X := Nat.land (sMask 2304 11 263 70) (Nat.mul (dSp ()) X)
  let X := Nat.land (sMask 144 14 260 78) (Nat.mul (dS1 ()) X)
  let X := Nat.land (sMask 128 18 256 82) (Nat.mul (dB ()) X)
  Nat.mod (Nat.land (rTR ()) (Nat.mul (rKR8o ()) X)) (rMR ())

/-- `t = 4` (OR-spread on its own frame, r19ca): `X = J lor (2 eG R)`, P1, P2 (S1 twin on complemented cells),
block B, RO256 read-out with its own mask (final cell grid at bit 294). -/
def tailE4 (R : Nat) : Nat :=
  let X := Nat.lor (dJ4 ()) (Nat.mul (eG4 ()) R)
  let X := Nat.land (sMask 36 2 270 55) (Nat.mul (dP14 ()) X)
  let X := Nat.land (sMask 144 5 267 62) (Nat.mul (dP24s ()) X)
  let X := Nat.land (sMask 128 13 256 66) (Nat.mul (dBu ()) X)
  Nat.mod (Nat.land (rTR4 ()) (Nat.mul (rKR4o ()) X)) (rMR ())

def coreE8 (n : Nat) : Nat := tailE8 (genE (eCt8 ()) (eGm ()) (eMa ()) (eMu ()) (eVm ()) n)
def coreE4 (n : Nat) : Nat := tailE4 (genE (eCt4 ()) (eGm ()) (eMa ()) (eMu ()) (eVm ()) n)

/-! ### Proof of the permuted designs -/

set_option maxRecDepth 100000 in
theorem eGm_pk : (eGm ()) = pack 65 (fun l => if l = 128 then 0 else 1) 256 := by decide +kernel
set_option maxRecDepth 100000 in
theorem eMa_pk : (eMa ()) = 2 ^ 16 * pack 65 (fun _ => 2 ^ 32 - 1) 256 := by decide +kernel
set_option maxRecDepth 100000 in
theorem eMu_pk : (eMu ()) = 2 ^ 31 * pack 65 (fun _ => 2 ^ 32 - 1) 256 := by decide +kernel
set_option maxRecDepth 100000 in
theorem eVm_pk : (eVm ()) = 2 ^ 31 * (0x80000000 * pack 65 (fun l => if l = 81 then 0 else 1) 256) := by decide +kernel
set_option maxRecDepth 100000 in
theorem eCt8_pk : (eCt8 ()) =
    pack 65 (fun l => if l = 128 then 2 else xL 0 (eCell l) + (2 ^ 48 - 8 * 2 ^ 32)) 256 := by decide +kernel
set_option maxRecDepth 100000 in
theorem eCt4_pk : (eCt4 ()) =
    pack 65 (fun l => if l = 128 then 2 else xL 0 (eCell l) + (2 ^ 48 - 4 * 2 ^ 32)) 256 := by decide +kernel

theorem eG_pk : (eG ()) = pack 256 (fun _ => 1) 19 := by
  rw [← ones_eq 256 19 (by decide)]; unfold eG; simp only [shl_eq, p_div, p_sub, p_mul, Nat.mul_one]

theorem eKR4_pk : (eKR4 ()) = 2 ^ 286 * pack 16 (fun _ => 1) 17 := by
  rw [← ones_eq 16 17 (by decide)]; unfold eKR4; simp only [shl_eq, p_div, p_sub, p_mul, Nat.mul_one]

/-- Lane value of the permuted generator. -/
def laneE (seed l : Nat) : Nat := if l = 128 then 2 else xL seed (eCell l)

theorem eCell_lt (l : Nat) : eCell l < 256 := Nat.mod_lt _ (by decide)

set_option maxRecDepth 100000 in
theorem eCell_facts : ∀ l < 256, (l = 128 ↔ eCell l = 0) ∧ (l = 81 ↔ eCell l = 1) := by
  decide +kernel

theorem pack1_lt_ones (g : Nat → Nat) (hg : ∀ i < 256, g i < 2) (j : Nat) (hj : j < 256) (h0 : g j = 0) :
    pack 1 g 256 < 2 ^ 256 - 1 := by
  have hg' : ∀ i < 256, g i < 2 ^ 1 := fun i hi => hg i hi
  have hlt : pack 1 g 256 < 2 ^ (1 * 256) := pack_lt 1 g 256 hg'
  have hne : pack 1 g 256 ≠ 2 ^ 256 - 1 := by
    intro h
    have h1 := testBit_pack 1 (by decide) g 256 hg' j
    rw [h, Nat.testBit_two_pow_sub_one] at h1
    simp [hj, h0] at h1
  rw [Nat.one_mul] at hlt
  generalize (2 : Nat) ^ 256 = M at *
  omega

theorem genE_eq (t n seed Ct : Nat) (ht : t ≤ 31) (hs : seed < 2 ^ 32) (hn : n = t * 2 ^ 32 + seed)
    (hCt : Ct = pack 65 (fun l => if l = 128 then 2 else xL 0 (eCell l) + (2 ^ 48 - t * 2 ^ 32)) 256) :
    genE Ct (eGm ()) (eMa ()) (eMu ()) (eVm ()) n =
      pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 * 2 ^ 62 % (2 ^ 256 - 1) := by
  have hd : (1 : Nat) ≤ 65 := by decide +kernel
  have h32 : (2 : Nat) ^ 32 - 1 < 2 ^ 65 := by decide +kernel
  have hle : t * 2 ^ 32 ≤ 2 ^ 48 :=
    Nat.le_trans (Nat.mul_le_mul_right _ ht) (by decide)
  have hXN : Ct + pack 65 (fun l => if l = 128 then 0 else 1) 256 * n = pack 65 (laneE (seed + 2 ^ 48)) 256 := by
    rw [hCt, pack_mul, pack_add]
    apply pack_congr; intro i _
    unfold laneE xL
    by_cases h : i = 128
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, hn]; omega
  have hxb : ∀ i < 256, laneE (seed + 2 ^ 48) i < 2 ^ 65 := by
    intro i _
    unfold laneE
    split
    · decide
    · rw [xL_add48]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (xL_lt seed _ hs (eCell_lt i)) _) (by decide)
  have hA : pack 65 (fun _ => 2 ^ 32 - 1) 256 &&& (pack 65 (laneE (seed + 2 ^ 48)) 256 ^^^
      (pack 65 (laneE (seed + 2 ^ 48)) 256 >>> 16)) = pack 65 (fun l => aF (laneE seed l)) 256 := by
    rw [Nat.and_comm, pack_xorshr_mask 65 hd 256 _ hxb 16 32 (by decide) (by decide)]
    apply pack_congr; intro i _
    show aF (laneE (seed + 2 ^ 48) i) = aF (laneE seed i)
    unfold laneE
    split
    · rfl
    · rw [xL_add48, aF_add48]
  have hY : pack 65 (fun _ => 2 ^ 32 - 1) 256 &&& (0x7feb352d * pack 65 (fun l => aF (laneE seed l)) 256) =
      pack 65 (fun l => yF (laneE seed l)) 256 := by
    rw [Nat.and_comm, Nat.mul_comm, pack_mul, pack_land 65 hd 256 _ _
      (fun i _ => by
        have : aF (laneE seed i) < 2 ^ 32 := Nat.and_lt_two_pow _ (by decide)
        omega) (fun _ _ => h32)]
    rfl
  have hyb : ∀ i < 256, yF (laneE seed i) < 2 ^ 65 := fun i _ =>
    Nat.lt_of_lt_of_le (Nat.and_lt_two_pow _ (show 2 ^ 32 - 1 < 2 ^ 32 by decide)) (by decide)
  have hU : pack 65 (fun _ => 2 ^ 32 - 1) 256 &&& (pack 65 (fun l => yF (laneE seed l)) 256 ^^^
      (pack 65 (fun l => yF (laneE seed l)) 256 >>> 15)) = pack 65 (fun l => uF (laneE seed l)) 256 := by
    rw [Nat.and_comm]
    exact pack_xorshr_mask 65 hd 256 _ hyb 15 32 (by decide) (by decide)
  have hV : (0x80000000 * pack 65 (fun i => if i = 81 then 0 else 1) 256) &&&
      (0x846ca68b * pack 65 (fun l => uF (laneE seed l)) 256) =
      pack 65 (fun l => if l = 81 then 0 else rbF (laneE seed l)) 256 * 2 ^ 31 := by
    rw [Nat.and_comm, Nat.mul_comm 0x846ca68b, Nat.mul_comm 0x80000000, pack_mul, pack_mul,
      pack_land 65 hd 256 _ _ (fun i _ => by have := uF_lt (laneE seed i); omega)
        (fun i _ => by split <;> decide), pack_mul]
    apply pack_congr; intro i _
    rw [show (0x80000000 : Nat) = 2 ^ 31 by decide]
    unfold rbF
    by_cases h : i = 81
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right h, Nat.one_mul, and_pow_eq]
      split <;> simp
  have hgath : pack 65 (fun l => if l = 81 then 0 else rbF (laneE seed l)) 256 % (2 ^ 256 - 1) =
      pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 := by
    have hlt : pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 < 2 ^ 256 - 1 :=
      pack1_lt_ones _ (fun i _ => gR_lt2 _ _) 145 (by decide) (by simp [gR, eCell])
    have hc : pack 1 (fun j => (fun l => if l = 81 then 0 else rbF (laneE seed l)) (193 * j % 256)) 256 =
        pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 := by
      apply pack_congr; intro j _
      dsimp only
      have hl : 193 * j % 256 < 256 := Nat.mod_lt _ (by decide)
      generalize 193 * j % 256 = l at hl ⊢
      have hf := eCell_facts l hl
      unfold gR
      by_cases h81 : l = 81
      · rw [ite_eq_left h81, ite_eq_right (by rw [hf.2.mp h81]; decide), ite_eq_left (hf.2.mp h81)]
      · by_cases h128 : l = 128
        · subst h128; simp [laneE, rbF_two, eCell]
        · have h0 : eCell l ≠ 0 := fun h => h128 (hf.1.mpr h)
          have h1 : eCell l ≠ 1 := fun h => h81 (hf.2.mpr h)
          rw [ite_eq_right h81, ite_eq_right h0, ite_eq_right h1]
          unfold laneE
          rw [ite_eq_right h128, rbF_xL]
    rw [pack_mod_rep, psum_perm, hc, Nat.mod_eq_of_lt hlt]
  have hmodL : 2 ^ 31 * (pack 65 (fun l => if l = 81 then 0 else rbF (laneE seed l)) 256 * 2 ^ 31) % (2 ^ 256 - 1) =
      pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 * 2 ^ 62 % (2 ^ 256 - 1) := by
    have e : 2 ^ 31 * (pack 65 (fun l => if l = 81 then 0 else rbF (laneE seed l)) 256 * 2 ^ 31) =
        pack 65 (fun l => if l = 81 then 0 else rbF (laneE seed l)) 256 * 2 ^ 62 := by
      rw [show (2 : Nat) ^ 62 = 2 ^ 31 * 2 ^ 31 by decide, Nat.mul_left_comm]
    rw [e, Nat.mul_mod, hgath, Nat.mul_mod (pack 1 _ 256), Nat.mod_mod]
  unfold genE
  dsimp only
  simp only [shl_one, p_add, p_mul, p_sub, p_mod, p_land, p_xor]
  rw [eGm_pk, hXN, eMa_pk, eMu_pk, eVm_pk, show (65536 : Nat) = 2 ^ 16 by decide, xs1, hA,
    Nat.mul_left_comm 0x7feb352d (2 ^ 16), land_two_pow_mul, hY,
    show (32768 : Nat) = 2 ^ 15 by decide, xs3 16 15 31 _ _ rfl, hU,
    Nat.mul_left_comm 0x846ca68b (2 ^ 31), land_two_pow_mul, hV, hmodL]

theorem spreadE (R : Nat) (hR : R < 2 ^ 256) :
    (dT2 ()) &&& (eG ()) * R = 2 ^ 54 * pack 17 (fun s => (R.testBit ((17 * s + 54) % 256)).toNat) 272 := by
  have hY : pack 256 (fun _ => 1) 19 * R = pack 256 (fun _ => R) 19 := by rw [pack_mul]; simp only [Nat.one_mul]
  rw [eG_pk, dT2_pk, hY]
  apply Nat.eq_of_testBit_eq; intro q
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    testBit_pack 17 (by decide) (fun _ => 1) 272 (fun _ _ => by decide),
    testBit_pack 256 (by decide) (fun _ => R) 19 (fun _ _ => hR),
    tb_bool_pack 17 (by decide)]
  simp only [one_tb]
  by_cases h1 : 54 ≤ q
  · by_cases h2 : (q - 54) / 17 < 272
    · by_cases h3 : (q - 54) % 17 = 0
      · have e1 : q / 256 < 19 := by omega
        have e2 : (17 * ((q - 54) / 17) + 54) % 256 = q % 256 := by omega
        simp [h1, h2, h3, e1, e2]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

set_option maxRecDepth 100000 in
theorem eKey : ∀ s < 272, eCell (193 * (((17 * s + 54) % 256 + 194) % 256) % 256) = ((s + 54) % 256 + 194) % 256 := by
  decide +kernel

/-- The permuted spread fills the slots exactly as the staged 5-op spread did. -/
theorem bridgeE (seed : Nat) (hs : seed < 2 ^ 32) :
    2 ^ 54 * pack 17 (fun s => ((pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 * 2 ^ 62 % (2 ^ 256 - 1)).testBit
      ((17 * s + 54) % 256)).toNat) 272 =
    2 ^ 54 * pack 17 (fun s => ((encodeRow (initRowFor seed) * 2 ^ 62 % (2 ^ 256 - 1)).testBit ((s + 54) % 256)).toNat) 272 := by
  have hg : ∀ i < 256, gR seed (eCell (193 * i % 256)) < 2 ^ 1 := fun i _ => gR_lt2 _ _
  have hg2 : ∀ i < 256, gR seed i < 2 ^ 1 := fun i _ => gR_lt2 _ _
  have hP : pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 < 2 ^ 256 - 1 :=
    pack1_lt_ones _ (fun i _ => gR_lt2 _ _) 145 (by decide) (by simp [gR, eCell])
  have hE : pack 1 (gR seed) 256 < 2 ^ 256 - 1 := by rw [gR_row seed hs]; exact initRowFor_lt seed
  rw [← gR_row seed hs]
  refine congrArg (fun x => 2 ^ 54 * x) ?_
  apply pack_congr; intro s hs'
  rw [rot62_mod _ hP, rot62_mod _ hE, rot62_bit _ _ (Nat.lt_of_lt_of_le hP (Nat.sub_le _ _)) (Nat.mod_lt _ (by decide)),
    rot62_bit _ _ (Nat.lt_of_lt_of_le hE (Nat.sub_le _ _)) (Nat.mod_lt _ (by decide)),
    testBit_pack 1 (by decide) _ 256 hg, testBit_pack 1 (by decide) _ 256 hg2]
  simp only [Nat.div_one, Nat.mod_one]
  rw [eKey s hs', decide_eq_true (Nat.mod_lt _ (by decide) : ((17 * s + 54) % 256 + 194) % 256 < 256),
    decide_eq_true (Nat.mod_lt _ (by decide) : ((s + 54) % 256 + 194) % 256 < 256)]

/-! #### RO256: the read-out folded mod `2^256 - 1`

`pack 272 F 16 = ∑ F_a 2^(272 a)` is congruent to `∑ F_a 2^(16 a)` mod `2^256 - 1`, so the read-out is the row
mod `2^256 - 1`, which is the row itself since no row is all ones after three or more steps (R-401). -/

theorem rKR8_pk : (rKR8 ()) = 2 ^ 134 * pack 16 (fun _ => 1) 16 := by
  rw [← ones_eq 16 16 (by decide)]; unfold rKR8; simp only [shl_eq, p_div, p_sub, p_mul, Nat.mul_one]

theorem rKR4_pk : (rKR4 ()) = 2 ^ 237 * pack 16 (fun _ => 1) 16 := by
  rw [← ones_eq 16 16 (by decide)]; unfold rKR4; simp only [shl_eq, p_div, p_sub, p_mul, Nat.mul_one]

theorem rTR_pk : (rTR ()) = 2 ^ 768 * pack 272 (fun _ => 2 ^ 16 - 1) 16 := by
  rw [← pack_const, ← ones_eq 272 16 (by decide)]; unfold rTR; simp only [shl_eq, p_div, p_sub, p_mul, Nat.mul_one]

theorem rMR_eq : (rMR ()) = 2 ^ 256 - 1 := by unfold rMR; simp only [shl_eq, p_sub, Nat.mul_one]

/-- Cell `i mod 256` of a row. -/
def cyc (row : List Bool) (i : Nat) : Bool := row.getD (i % 256) false

theorem cyc_step (row : List Bool) (hrow : row.length = 256) (a b c : Nat) (hb : b = a + 1) (hc : c = a + 2) :
    cyc (stepRow row) b = rule110 (cyc row a) (cyc row b) (cyc row c) := by
  unfold cyc
  rw [getD_stepRow, hrow, ite_eq_left (Nat.mod_lt _ (by decide)), show (b % 256 + 256 - 1) % 256 = a % 256 by omega,
    show (b % 256 + 1) % 256 = c % 256 by omega]

/-- Three Rule 110 steps as a function of seven neighbouring cells. -/
def F3 (a b c d e f g : Bool) : Bool :=
  rule110 (rule110 (rule110 a b c) (rule110 b c d) (rule110 c d e))
    (rule110 (rule110 b c d) (rule110 c d e) (rule110 d e f))
    (rule110 (rule110 c d e) (rule110 d e f) (rule110 e f g))

theorem cyc3 (row : List Bool) (hrow : row.length = 256) (j : Nat) :
    cyc (iterRow 3 row) (j + 3) = F3 (cyc row j) (cyc row (j + 1)) (cyc row (j + 2)) (cyc row (j + 3))
      (cyc row (j + 4)) (cyc row (j + 5)) (cyc row (j + 6)) := by
  have h1 : (stepRow row).length = 256 := by rw [length_stepRow, hrow]
  have h2 : (stepRow (stepRow row)).length = 256 := by rw [length_stepRow, h1]
  show cyc (stepRow (stepRow (stepRow row))) (j + 3) = _
  unfold F3
  rw [cyc_step _ h2 (j + 2) (j + 3) (j + 4) (by omega) (by omega),
    cyc_step _ h1 (j + 1) (j + 2) (j + 3) (by omega) (by omega),
    cyc_step _ h1 (j + 2) (j + 3) (j + 4) (by omega) (by omega),
    cyc_step _ h1 (j + 3) (j + 4) (j + 5) (by omega) (by omega),
    cyc_step _ hrow j (j + 1) (j + 2) (by omega) (by omega),
    cyc_step _ hrow (j + 1) (j + 2) (j + 3) (by omega) (by omega),
    cyc_step _ hrow (j + 2) (j + 3) (j + 4) (by omega) (by omega),
    cyc_step _ hrow (j + 3) (j + 4) (j + 5) (by omega) (by omega),
    cyc_step _ hrow (j + 4) (j + 5) (j + 6) (by omega) (by omega)]

/-- A 6-cell window as a number, leftmost cell most significant. -/
def enc6 (a b c d e f : Bool) : Nat :=
  32 * a.toNat + 16 * b.toNat + 8 * c.toNat + 4 * d.toNat + 2 * e.toNat + f.toNat

/-- Rank and phase of R-401 (py/potential.py): along every window whose 3-step cell is 1 the rank does not
drop, and where it stays the phase gains 1 mod 5. -/
def RK : List Nat := [48, 49, 54, 50, 45, 55, 51, 35, 46, 34, 32, 30, 51, 29, 28, 36, 26, 47, 24, 22, 33, 21, 19,
  31, 51, 52, 18, 17, 16, 15, 37, 13, 12, 27, 53, 51, 11, 25, 23, 10, 42, 41, 9, 8, 20, 7, 38, 37, 6, 51, 5, 4, 40,
  3, 2, 37, 44, 1, 39, 37, 43, 37, 14, 0]
def PH : List Nat := [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 3, 0, 2, 0, 0]

theorem cert : ∀ a b c d e f g : Bool, F3 a b c d e f g = true →
    RK.getD (enc6 a b c d e f) 0 ≤ RK.getD (enc6 b c d e f g) 0 ∧
      (RK.getD (enc6 b c d e f g) 0 = RK.getD (enc6 a b c d e f) 0 →
        PH.getD (enc6 b c d e f g) 0 = (PH.getD (enc6 a b c d e f) 0 + 1) % 5) := by
  decide +kernel

def st6 (c : Nat → Bool) (j : Nat) : Nat := enc6 (c j) (c (j + 1)) (c (j + 2)) (c (j + 3)) (c (j + 4)) (c (j + 5))

/-- Around a cyclic row of 256 cells the windows cannot all be good: the rank would be constant and the
phase would gain `256 = 1` mod 5. -/
theorem not_good (row : List Bool) (h : ∀ j, F3 (cyc row j) (cyc row (j + 1)) (cyc row (j + 2))
    (cyc row (j + 3)) (cyc row (j + 4)) (cyc row (j + 5)) (cyc row (j + 6)) = true) : False := by
  have hc : ∀ j, RK.getD (st6 (cyc row) j) 0 ≤ RK.getD (st6 (cyc row) (j + 1)) 0 ∧
      (RK.getD (st6 (cyc row) (j + 1)) 0 = RK.getD (st6 (cyc row) j) 0 →
        PH.getD (st6 (cyc row) (j + 1)) 0 = (PH.getD (st6 (cyc row) j) 0 + 1) % 5) := fun j => cert _ _ _ _ _ _ _ (h j)
  have key : ∀ m, RK.getD (st6 (cyc row) 0) 0 ≤ RK.getD (st6 (cyc row) m) 0 ∧
      (RK.getD (st6 (cyc row) m) 0 = RK.getD (st6 (cyc row) 0) 0 →
        PH.getD (st6 (cyc row) m) 0 % 5 = (PH.getD (st6 (cyc row) 0) 0 + m) % 5) := by
    intro m
    induction m with
    | zero => exact ⟨Nat.le_refl _, fun _ => by omega⟩
    | succ m ih =>
      obtain ⟨i1, i2⟩ := ih
      obtain ⟨h1, h2⟩ := hc m
      refine ⟨Nat.le_trans i1 h1, fun e => ?_⟩
      have := i2 (by omega)
      have := h2 (by omega)
      omega
  have hp : st6 (cyc row) 256 = st6 (cyc row) 0 := rfl
  have := (key 256).2 (by rw [hp])
  rw [hp] at this
  omega

theorem iter_add3 (s : Nat) : ∀ row, iterRow (s + 3) row = iterRow 3 (iterRow s row) := by
  induction s with
  | zero => intro row; rfl
  | succ s ih => intro row; exact ih (stepRow row)

/-- No row of 256 cells is all ones after three or more steps. -/
theorem ones_lt (row : List Bool) (hrow : row.length = 256) (s : Nat) :
    encodeRow (iterRow (s + 3) row) < 2 ^ 256 - 1 := by
  have hr : (iterRow s row).length = 256 := by rw [length_iterRow, hrow]
  have hl := encodeRow_lt' (iterRow (s + 3) row)
  rw [length_iterRow, hrow] at hl
  refine Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hl) (fun hE => not_good (iterRow s row) (fun j => ?_))
  rw [← cyc3 _ hr, ← iter_add3]
  unfold cyc
  rw [← testBit_encodeRow, hE, Nat.testBit_two_pow_sub_one, decide_eq_true (Nat.mod_lt _ (by decide))]

theorem pack272_mod (g : Nat → Nat) (k : Nat) :
    pack 272 g k % (2 ^ 256 - 1) = pack 16 g k % (2 ^ 256 - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pack]
    rw [Nat.add_mod, ih, Nat.mul_mod (g k), pow_mod_rep (272 * k), show 272 * k % 256 = 16 * k % 256 by omega,
      ← pow_mod_rep, ← Nat.mul_mod, ← Nat.add_mod]

theorem pack_regroup16 (h : Nat → Nat) : ∀ k,
    pack 16 (fun b => pack 1 (fun j => h (16 * b + j)) 16) k = pack 1 h (16 * k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show pack 16 (fun b => pack 1 (fun j => h (16 * b + j)) 16) k + pack 1 (fun j => h (16 * k + j)) 16 * 2 ^ (16 * k) = _
    rw [ih, pack_append' 1 h (16 * k) 16 (16 * (k + 1)) (by omega), Nat.one_mul,
      Nat.mul_comm (pack 1 (fun j => h (16 * k + j)) 16)]

/-- The RO256 read-out of 256 cells held at 17-bit spacing (cell `i` at bit `17 i`), copied 16 times at
16-bit spacing: copy `15 - r` puts cell `16 a + r` in field `a`, bit `r`. -/
theorem ro_fin (g : Nat → Bool) (E : Nat) (hg : ∀ i < 256, g i = E.testBit i) (hE : E < 2 ^ 256 - 1) :
    (2 ^ 768 * pack 272 (fun _ => 2 ^ 16 - 1) 16 &&& 2 ^ 528 * pack 16 (fun _ => pack 17 (fun i => (g i).toNat) 256) 16)
      % (2 ^ 256 - 1) = E := by
  generalize hXC : pack 17 (fun i => (g i).toNat) 256 = XC
  have hXtb : ∀ a, XC.testBit a = (decide (a / 17 < 256) && (decide (a % 17 = 0) && g (a / 17))) := by
    intro a; rw [← hXC, tb_bool_pack 17 (by decide)]
  have hX : ∀ a, XC.testBit a = true → a % 17 = 0 := by
    intro a h; rw [hXtb] at h; simp at h; exact h.2.1
  have gtb : ∀ b j, (pack 1 (fun j => (g (16 * b + j)).toNat) 16).testBit j = (decide (j < 16) && g (16 * b + j)) := by
    intro b j
    rw [tb_bool_pack 1 (by decide) (fun j => g (16 * b + j))]
    simp [Nat.div_one, Nat.mod_one]
  have glt : ∀ b, pack 1 (fun j => (g (16 * b + j)).toNat) 16 < 2 ^ 272 := fun b =>
    Nat.lt_of_lt_of_le (pack_lt 1 _ 16 (fun _ _ => Bool.toNat_lt _)) (by decide)
  have hd : 2 ^ 768 * pack 272 (fun _ => 2 ^ 16 - 1) 16 &&& 2 ^ 528 * pack 16 (fun _ => XC) 16 =
      2 ^ 768 * pack 272 (fun b => pack 1 (fun j => (g (16 * b + j)).toNat) 16) 16 := by
    apply Nat.eq_of_testBit_eq; intro q
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
      testBit_pack 272 (by decide) (fun _ => 2 ^ 16 - 1) 16 (fun _ _ => by decide), Nat.testBit_two_pow_sub_one,
      testBit_pack 272 (by decide) _ 16 (fun b _ => glt b), gtb]
    by_cases h : 768 ≤ q ∧ (q - 768) / 272 < 16 ∧ (q - 768) % 272 < 16
    · have h528 : 528 ≤ q := by omega
      simp only [ge_iff_le, h.1, h.2.1, h.2.2, h528, decide_true, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      rw [sbit XC hX 16 (by decide)]
      constructor
      · rintro ⟨k, hk, h1, h2⟩
        rw [hXtb] at h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        have e : (q - 528 - 16 * k) / 17 = 16 * ((q - 768) / 272) + (q - 768) % 272 := by omega
        rw [e] at h2
        exact h2.2.2
      · intro hx
        refine ⟨15 - (q - 768) % 272, by omega, by omega, ?_⟩
        have e : (q - 528 - 16 * (15 - (q - 768) % 272)) / 17 = 16 * ((q - 768) / 272) + (q - 768) % 272 := by
          omega
        have e2 : (q - 528 - 16 * (15 - (q - 768) % 272)) % 17 = 0 := by omega
        rw [hXtb, e, e2]
        simp [hx, show 16 * ((q - 768) / 272) + (q - 768) % 272 < 256 by omega]
    · by_cases h1 : 768 ≤ q
      · by_cases h2 : (q - 768) / 272 < 16
        · have h3 : ¬ (q - 768) % 272 < 16 := fun h3 => h ⟨h1, h2, h3⟩
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
  have hP : pack 1 (fun i => (g i).toNat) 256 = E := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bool_pack 1 (by decide)]
    simp only [Nat.div_one, Nat.mod_one]
    by_cases hi : i < 256
    · simp [hi, hg i hi]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hE (Nat.le_trans (Nat.sub_le _ _)
        (Nat.pow_le_pow_right (by decide) (by omega))))]
      simp [hi]
  rw [hd, Nat.mul_mod, pow_mod_rep, show 768 % 256 = 0 by decide, Nat.pow_zero,
    show (1 : Nat) % (2 ^ 256 - 1) = 1 by decide, Nat.one_mul, Nat.mod_mod, pack272_mod,
    pack_regroup16 (fun i => (g i).toNat) 16, hP, Nat.mod_eq_of_lt hE]

/-! #### B63: the step multiplier `2^63 + M`

`2^63 = 2^(3 * 17) * 2^12`, so `2^63 X` adds every slot value (at most 9) three slots up at bits 12 .. 16 of the
slot. The slot sums of `M X` stay below `2^8` and every mask lane is below `2^12`, so the masked step is unchanged.
The frame is widened to 277 slots so that the shifted top slots stay inside the packing. -/

theorem dM63_eq : (dM63 ()) = 2 ^ 63 + (dM ()) := by unfold dM63; simp only [shl_eq, p_add, Nat.mul_one]

/-- A lane below `2^12` does not see a multiple of `2^12` added to a value below `2^12`. -/
theorem and_low12 (a g c : Nat) (ha : a < 4096) (hg : g < 4096) : a &&& (g + c * 4096) = a &&& g := by
  have e : g + c * 4096 = 2 ^ 12 * c + g := by rw [show (2 : Nat) ^ 12 = 4096 by decide]; omega
  have hg' : g < 2 ^ 12 := by rw [show (2 : Nat) ^ 12 = 4096 by decide]; exact hg
  apply Nat.eq_of_testBit_eq; intro i
  rw [e, Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hg']
  by_cases h : i < 12
  · simp [h]
  · have ha' : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha
      (Nat.le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by decide) (by omega))))
    simp [ha']

/-! #### SSB (r18ca s1): S1 and block B in place of the last steps

A multiplier `c4 2^68 + c3 2^51 + c2 2^34 + c1 2^17 + c0` adds the slots `s - 4 .. s` of a 17-bit frame into slot `s`
(`stencil_mul`); every slot sum stays below `2^17`, so the mask acts slot by slot (`mstep`). S1 maps plain slots
(cell at bit 0, constant 8) to (next cell at bit 0, its AND pair with the cell after it at bit 3); block B maps those
to the cell two steps later at bit 7. Both are finite window identities proved by `decide`. `t = 8` (C12, below) uses
a 274-slot frame (1 plain step, then S1c, B'c, S', S1, B); `t = 4` uses the 272-slot frame one bit up (1 plain step,
S1, B, with its own multipliers; section "Unique operands"). -/

theorem sMask_pk (lane lo n b N : Nat) (hN : lo + n ≤ N) :
    sMask lane lo n b = 2 ^ b * pack 17 (fun s => if lo ≤ s ∧ s < lo + n then lane else 0) N := by
  have h1 : pack 17 (fun s => if lo ≤ s ∧ s < lo + n then lane else 0) N =
      2 ^ (17 * lo) * pack 17 (fun _ => lane) n := by
    rw [pack_tail 17 _ (lo + n) N hN (fun i h1 _ => ite_eq_right (by omega)),
      pack_append' 17 _ lo n (lo + n) rfl,
      pack_zero 17 _ lo (fun i hi => ite_eq_right (by omega)), Nat.zero_add]
    refine congrArg (fun x => 2 ^ (17 * lo) * x) ?_
    apply pack_congr; intro j hj
    rw [ite_eq_left ⟨by omega, by omega⟩]
  rw [h1, ← pack_const, ← ones_eq 17 _ (by decide), ← Nat.mul_assoc, ← Nat.pow_add]
  unfold sMask
  simp only [shl_eq, p_div, p_sub, p_mul, p_add, Nat.mul_one]

theorem wMask_pk (lane k : Nat) (hk : k ≤ 7) :
    wMask lane k = 2 ^ (54 + 4 * k) * pack 17 (fun s => if 2 * k + 2 ≤ s ∧ s < 274 then lane else 0) 280 := by
  unfold wMask
  simp only [p_add, p_mul, p_sub]
  rw [sMask_pk lane (2 * k + 2) (272 - 2 * k) (54 + 4 * k) 280 (by omega),
    show 2 * k + 2 + (272 - 2 * k) = 274 by omega]

theorem dM63_st : (dM63 ()) = 0 * 2 ^ 68 + 4096 * 2 ^ 51 + 2 * 2 ^ 34 + 8 * 2 ^ 17 + 15 := by
  rw [dM63_eq, dM_eq]

theorem dS1_st : (dS1 ()) = 0 * 2 ^ 68 + 4120 * 2 ^ 51 + 82 * 2 ^ 34 + 150 * 2 ^ 17 + 65 := by
  unfold dS1; simp only [shl_eq, p_add]

theorem dB_st : (dB ()) = 1 * 2 ^ 68 + 96 * 2 ^ 51 + 150 * 2 ^ 34 + 231 * 2 ^ 17 + 129 := by
  unfold dB; simp only [shl_eq, p_add]

theorem sh1_eq (f : Nat → Nat) (s : Nat) (hs : 1 ≤ s) : sh f s = f (s - 1) := by
  unfold sh; rw [ite_eq_right (by omega)]

theorem sh2_eq (f : Nat → Nat) (s : Nat) (hs : 2 ≤ s) : sh (sh f) s = f (s - 2) := by
  rw [sh1_eq _ s (by omega), sh1_eq f (s - 1) (by omega), show s - 1 - 1 = s - 2 by omega]

theorem sh3_eq (f : Nat → Nat) (s : Nat) (hs : 3 ≤ s) : sh (sh (sh f)) s = f (s - 3) := by
  rw [sh1_eq _ s (by omega), sh2_eq f (s - 1) (by omega), show s - 1 - 2 = s - 3 by omega]

theorem sh4_eq (f : Nat → Nat) (s : Nat) (hs : 4 ≤ s) : sh (sh (sh (sh f))) s = f (s - 4) := by
  rw [sh1_eq _ s (by omega), sh3_eq f (s - 1) (by omega), show s - 1 - 3 = s - 4 by omega]

theorem sh_le (f : Nat → Nat) (b : Nat) (h : ∀ s, f s ≤ b) (s : Nat) : sh f s ≤ b := by
  unfold sh; split
  · omega
  · exact h _

/-- A stencil multiplier on 17-bit slots adds slots `s - 4 .. s` of the frame, with weights `c4 .. c0`, into slot `s`. -/
theorem stencil_mul (a c0 c1 c2 c3 c4 : Nat) (f : Nat → Nat) (hf0 : ∀ s, 276 ≤ s → f s = 0) :
    (c4 * 2 ^ 68 + c3 * 2 ^ 51 + c2 * 2 ^ 34 + c1 * 2 ^ 17 + c0) * (2 ^ a * pack 17 f 280) =
      2 ^ a * pack 17 (fun s => sh (sh (sh (sh f))) s * c4 + sh (sh (sh f)) s * c3 + sh (sh f) s * c2 +
        sh f s * c1 + f s * c0) 280 := by
  have hP1 : pack 17 f 280 * 2 ^ 17 = pack 17 (sh f) 280 := pack_sh' 17 f 280 (by decide) (hf0 _ (by decide))
  have hP2 : pack 17 (sh f) 280 * 2 ^ 17 = pack 17 (sh (sh f)) 280 :=
    pack_sh' 17 (sh f) 280 (by decide) (by rw [sh1_eq _ _ (by decide)]; exact hf0 _ (by decide))
  have hP3 : pack 17 (sh (sh f)) 280 * 2 ^ 17 = pack 17 (sh (sh (sh f))) 280 :=
    pack_sh' 17 (sh (sh f)) 280 (by decide) (by rw [sh2_eq _ _ (by decide)]; exact hf0 _ (by decide))
  have hP4 : pack 17 (sh (sh (sh f))) 280 * 2 ^ 17 = pack 17 (sh (sh (sh (sh f)))) 280 :=
    pack_sh' 17 (sh (sh (sh f))) 280 (by decide) (by rw [sh3_eq _ _ (by decide)]; exact hf0 _ (by decide))
  rw [← pack_add, ← pack_add, ← pack_add, ← pack_add, ← pack_mul, ← pack_mul, ← pack_mul, ← pack_mul, ← pack_mul,
    ← hP4, ← hP3, ← hP2, ← hP1, show (2 : Nat) ^ 68 = 2 ^ 17 * 2 ^ 17 * 2 ^ 17 * 2 ^ 17 by decide,
    show (2 : Nat) ^ 51 = 2 ^ 17 * 2 ^ 17 * 2 ^ 17 by decide, show (2 : Nat) ^ 34 = 2 ^ 17 * 2 ^ 17 by decide]
  generalize 2 ^ a = A
  generalize pack 17 f 280 = P
  generalize (2 : Nat) ^ 17 = B
  simp only [Nat.add_mul, Nat.mul_add]
  ac_rfl

/-- A masked stencil step: on the slots `lo .. hi - 1` the slot sum is masked with `lane`; elsewhere 0. -/
theorem mstep (a lane lo hi c0 c1 c2 c3 c4 : Nat) (f : Nat → Nat) (hl : lane < 2 ^ 17)
    (hf0 : ∀ s, 276 ≤ s → f s = 0)
    (hG : ∀ s, sh (sh (sh (sh f))) s * c4 + sh (sh (sh f)) s * c3 + sh (sh f) s * c2 + sh f s * c1 + f s * c0 < 2 ^ 17) :
    2 ^ a * pack 17 (fun s => if lo ≤ s ∧ s < hi then lane else 0) 280 &&&
      (c4 * 2 ^ 68 + c3 * 2 ^ 51 + c2 * 2 ^ 34 + c1 * 2 ^ 17 + c0) * (2 ^ a * pack 17 f 280) =
    2 ^ a * pack 17 (fun s => if lo ≤ s ∧ s < hi then
      lane &&& (sh (sh (sh (sh f))) s * c4 + sh (sh (sh f)) s * c3 + sh (sh f) s * c2 + sh f s * c1 + f s * c0)
      else 0) 280 := by
  rw [stencil_mul a c0 c1 c2 c3 c4 f hf0, land_two_pow_mul,
    pack_land 17 (by decide) 280 _ _ (fun s _ => by split <;> omega) (fun s _ => hG s)]
  refine congrArg (fun x => 2 ^ a * x) ?_
  apply pack_congr; intro s _
  split
  · rfl
  · exact Nat.zero_and _

theorem cb_succ' (row : List Bool) (hrow : row.length = 256) (k s a b : Nat) (hs : 2 ≤ s) (hk : k ≤ 7)
    (ha : a = s - 2) (hb : b = s - 1) :
    cb row (k + 1) s = rule110 (cb row k a) (cb row k b) (cb row k s) := by
  subst ha hb; exact cb_succ row hrow k s hs hk

/-! #### Plain steps on an `N`-slot frame (`N = 274` for `t = 8`) -/

/-- Slot values after `k` plain steps on an `N`-slot frame: `cell + 8` on slots `2 k .. N - 1`. -/
def stW (N : Nat) (row : List Bool) (k s : Nat) : Nat := if 2 * k ≤ s ∧ s < N then (cb row k s).toNat + 8 else 0

/-- The state after `k` plain steps on an `N`-slot frame (slots based at bit `54 + 4 k`), packed in 280 slots. -/
def XW (N : Nat) (row : List Bool) (k : Nat) : Nat := 2 ^ (54 + 4 * k) * pack 17 (stW N row k) 280

theorem stW_le (N : Nat) (row : List Bool) (k s : Nat) : stW N row k s ≤ 9 := by
  unfold stW; split
  · have := Bool.toNat_lt (cb row k s); omega
  · omega

theorem stW_zero (N : Nat) (row : List Bool) (k s : Nat) (hs : N ≤ s) : stW N row k s = 0 := by
  unfold stW; rw [ite_eq_right (by omega)]

theorem Xs_XW (row : List Bool) (k : Nat) : Xs row k = XW 272 row k := by
  unfold Xs XW
  rw [pack_tail 17 (stW 272 row k) 274 280 (by decide) (fun i h1 _ => stW_zero 272 row k i (by omega))]
  rfl

/-- The plain B63 step drops the weight-4096 term (it only reaches slot bits 12 .. 16). -/
theorem plain_slot (lane w z x y v : Nat) (hl : lane < 4096) (hx : x ≤ 9) (hy : y ≤ 9) (hv : v ≤ 9) :
    lane &&& (w * 0 + z * 4096 + x * 2 + y * 8 + v * 15) = lane &&& (x * 2 + y * 8 + v * 15) := by
  rw [show w * 0 + z * 4096 + x * 2 + y * 8 + v * 15 = (x * 2 + y * 8 + v * 15) + z * 4096 by omega]
  exact and_low12 _ _ _ hl (by omega)

theorem wstep (row : List Bool) (hrow : row.length = 256) (k : Nat) (hk : k ≤ 6) (k' : Nat) (hk' : k' = k + 1) :
    wMask 144 k &&& (dM63 ()) * XW 274 row k = XW 274 row k' := by
  subst hk'
  have hb := stW_le 274 row k
  unfold XW
  rw [wMask_pk 144 k (by omega), dM63_st,
    mstep _ 144 _ _ 15 8 2 4096 0 _ (by decide) (fun s hs => stW_zero 274 row k s (by omega)) (fun s => by
      have := sh_le _ _ (sh_le _ _ (sh_le _ _ (sh_le _ _ hb))) s
      have := sh_le _ _ (sh_le _ _ (sh_le _ _ hb)) s
      have := sh_le _ _ (sh_le _ _ hb) s
      have := sh_le _ _ hb s
      have := hb s
      omega),
    show (2 : Nat) ^ (54 + 4 * (k + 1)) = 2 ^ (54 + 4 * k) * 2 ^ 4 by
      rw [← Nat.pow_add, show 54 + 4 * k + 4 = 54 + 4 * (k + 1) by omega], Nat.mul_assoc]
  refine congrArg (fun x => 2 ^ (54 + 4 * k) * x) ?_
  rw [Nat.mul_comm (2 ^ 4) (pack 17 (stW 274 row (k + 1)) 280), pack_mul]
  apply pack_congr; intro s hs
  by_cases h : 2 * k + 2 ≤ s ∧ s < 274
  · rw [ite_eq_left h, plain_slot _ _ _ _ _ _ (by decide) (sh_le _ _ (sh_le _ _ hb) s) (sh_le _ _ hb s) (hb s),
      sh2_eq _ s (by omega), sh1_eq _ s (by omega)]
    unfold stW
    rw [ite_eq_left (show 2 * k ≤ s - 2 ∧ s - 2 < 274 by omega), ite_eq_left (show 2 * k ≤ s - 1 ∧ s - 1 < 274 by omega),
      ite_eq_left (show 2 * k ≤ s ∧ s < 274 by omega), ite_eq_left (show 2 * (k + 1) ≤ s ∧ s < 274 by omega),
      cb_succ row hrow k s (by omega) (by omega), Nat.and_comm, lane144]
  · rw [ite_eq_right h]
    unfold stW
    rw [ite_eq_right (by omega), Nat.zero_mul]

/-! #### The 274-slot spread for `t = 8` -/

theorem spreadW (R : Nat) (hR : R < 2 ^ 256) :
    (sMask 1 0 274 54) &&& (eG ()) * R = 2 ^ 54 * pack 17 (fun s => (R.testBit ((17 * s + 54) % 256)).toNat) 274 := by
  have hY : pack 256 (fun _ => 1) 19 * R = pack 256 (fun _ => R) 19 := by rw [pack_mul]; simp only [Nat.one_mul]
  have hT : sMask 1 0 274 54 = 2 ^ 54 * pack 17 (fun _ => 1) 274 := by
    rw [sMask_pk 1 0 274 54 274 (by decide)]
    refine congrArg (fun x => 2 ^ 54 * x) ?_
    exact pack_congr _ _ _ _ (fun s hs => ite_eq_left ⟨Nat.zero_le _, by omega⟩)
  rw [eG_pk, hT, hY]
  apply Nat.eq_of_testBit_eq; intro q
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    testBit_pack 17 (by decide) (fun _ => 1) 274 (fun _ _ => by decide),
    testBit_pack 256 (by decide) (fun _ => R) 19 (fun _ _ => hR),
    tb_bool_pack 17 (by decide)]
  simp only [one_tb]
  by_cases h1 : 54 ≤ q
  · by_cases h2 : (q - 54) / 17 < 274
    · by_cases h3 : (q - 54) % 17 = 0
      · have e1 : q / 256 < 19 := by omega
        have e2 : (17 * ((q - 54) / 17) + 54) % 256 = q % 256 := by omega
        simp [h1, h2, h3, e1, e2]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

set_option maxRecDepth 100000 in
theorem eKeyW : ∀ s < 274, eCell (193 * (((17 * s + 54) % 256 + 194) % 256) % 256) = ((s + 54) % 256 + 194) % 256 := by
  decide +kernel

theorem bridgeW (seed : Nat) (hs : seed < 2 ^ 32) :
    2 ^ 54 * pack 17 (fun s => ((pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 * 2 ^ 62 % (2 ^ 256 - 1)).testBit
      ((17 * s + 54) % 256)).toNat) 274 =
    2 ^ 54 * pack 17 (fun s => ((encodeRow (initRowFor seed) * 2 ^ 62 % (2 ^ 256 - 1)).testBit ((s + 54) % 256)).toNat) 274 := by
  have hg : ∀ i < 256, gR seed (eCell (193 * i % 256)) < 2 ^ 1 := fun i _ => gR_lt2 _ _
  have hg2 : ∀ i < 256, gR seed i < 2 ^ 1 := fun i _ => gR_lt2 _ _
  have hP : pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 < 2 ^ 256 - 1 :=
    pack1_lt_ones _ (fun i _ => gR_lt2 _ _) 145 (by decide) (by simp [gR, eCell])
  have hE : pack 1 (gR seed) 256 < 2 ^ 256 - 1 := by rw [gR_row seed hs]; exact initRowFor_lt seed
  rw [← gR_row seed hs]
  refine congrArg (fun x => 2 ^ 54 * x) ?_
  apply pack_congr; intro s hs'
  rw [rot62_mod _ hP, rot62_mod _ hE, rot62_bit _ _ (Nat.lt_of_lt_of_le hP (Nat.sub_le _ _)) (Nat.mod_lt _ (by decide)),
    rot62_bit _ _ (Nat.lt_of_lt_of_le hE (Nat.sub_le _ _)) (Nat.mod_lt _ (by decide)),
    testBit_pack 1 (by decide) _ 256 hg, testBit_pack 1 (by decide) _ 256 hg2]
  simp only [Nat.div_one, Nat.mod_one]
  rw [eKeyW s hs', decide_eq_true (Nat.mod_lt _ (by decide) : ((17 * s + 54) % 256 + 194) % 256 < 256),
    decide_eq_true (Nat.mod_lt _ (by decide) : ((s + 54) % 256 + 194) % 256 < 256)]

theorem initW (row : List Bool) (hr : encodeRow row < 2 ^ 256 - 1) :
    (sMask 8 0 274 54) + 2 ^ 54 * pack 17 (fun s =>
      ((encodeRow row * 2 ^ 62 % (2 ^ 256 - 1)).testBit ((s + 54) % 256)).toNat) 274 = XW 274 row 0 := by
  rw [sMask_pk 8 0 274 54 274 (by decide), ← Nat.mul_add, pack_add]
  unfold XW
  rw [show 54 + 4 * 0 = 54 from rfl]
  refine congrArg (fun x => 2 ^ 54 * x) ?_
  rw [pack_tail 17 (stW 274 row 0) 274 280 (by decide) (fun i h1 _ => stW_zero 274 row 0 i h1)]
  apply pack_congr; intro s hs
  unfold stW cb
  rw [ite_eq_left (show 0 ≤ s ∧ s < 0 + 274 by omega), ite_eq_left (show 2 * 0 ≤ s ∧ s < 274 by omega), rot62_mod _ hr,
    rot62_bit _ _ (by omega) (Nat.mod_lt _ (by decide)),
    show ((s + 54) % 256 + 194) % 256 = (s + 504 - 0) % 256 by omega, show iterRow 0 row = row from rfl]
  omega

/-! #### C12 (r18ca s1): eight steps in six multiplies on the 274-slot frame

States carry a slot offset `d`: slot `s` holds the cell `cb row j (s - d)`. The plain step and S' keep the offset,
S1c and S1 raise it by one, a two-step block keeps it. Every step is a stencil multiply (`stencil_mul`) whose slot sums
stay below `2^17`, then a mask acting slot by slot (`mstep`); the slot values come from finite window identities
proved by `decide` (`s1c_win`, `bc_win`, `sp_win`, `s1_win0`, `b_win0`). Chain: plain step (`wstep`), S1c (`gS1`),
B'c (`gB`), S' (`gP`), S1 (`gS1`), B (`gB`), RO256 read-out (`readoutO`). Valid slots: 2, 5, 9, 11, 14, 18 up to 273,
so the final 256 cells sit on slots 18 .. 273 and 274 slots suffice. -/

/-- Slots `lo .. N - 1` hold the cell `cb row j (s - d)` plus the constant `c`. -/
def stO (N lo d c : Nat) (row : List Bool) (j s : Nat) : Nat :=
  if lo ≤ s ∧ s < N then (cb row j (s - d)).toNat + c else 0

/-- Slots `lo .. N - 1` hold the cell `cb row j (s - d)`, its AND pair with the next cell (at bit 3) and the
constant `c`. -/
def stQ (N lo d c : Nat) (row : List Bool) (j s : Nat) : Nat :=
  if lo ≤ s ∧ s < N then
    (cb row j (s - d)).toNat + 8 * (cb row j (s - d) && cb row j (s + 1 - d)).toNat + c else 0

theorem stO_le (N lo d c : Nat) (row : List Bool) (j s : Nat) : stO N lo d c row j s ≤ c + 1 := by
  unfold stO; split
  · have := Bool.toNat_le (cb row j (s - d)); omega
  · omega

theorem stO_zero (N lo d c : Nat) (row : List Bool) (j s : Nat) (hs : N ≤ s) : stO N lo d c row j s = 0 := by
  unfold stO; rw [ite_eq_right (by omega)]

theorem stQ_le (N lo d c : Nat) (row : List Bool) (j s : Nat) : stQ N lo d c row j s ≤ c + 9 := by
  unfold stQ; split
  · have := Bool.toNat_le (cb row j (s - d))
    have := Bool.toNat_le (cb row j (s - d) && cb row j (s + 1 - d))
    omega
  · omega

theorem stQ_zero (N lo d c : Nat) (row : List Bool) (j s : Nat) (hs : N ≤ s) : stQ N lo d c row j s = 0 := by
  unfold stQ; rw [ite_eq_right (by omega)]

theorem XW1_O (row : List Bool) : XW 274 row 1 = 2 ^ 58 * pack 17 (stO 274 2 0 8 row 1) 280 := by
  unfold XW
  show 2 ^ 58 * pack 17 (stW 274 row 1) 280 = _
  refine congrArg (fun x => 2 ^ 58 * x) (pack_congr _ _ _ _ (fun s _ => ?_))
  unfold stW stO
  simp only [Nat.sub_zero, Nat.mul_one]

theorem dBc_st : (dBc ()) = 1 * 2 ^ 68 + 96 * 2 ^ 51 + 150 * 2 ^ 34 + 232 * 2 ^ 17 + 129 := by
  unfold dBc; simp only [shl_eq, p_add]

theorem dSp_st : (dSp ()) = 0 * 2 ^ 68 + 0 * 2 ^ 51 + 18 * 2 ^ 34 + 128 * 2 ^ 17 + 255 := by
  unfold dSp; simp only [shl_eq, p_add]

/-- The S1c window (multiplier `dS1c`, weight `150 + 2^11` on the middle tap): bit 4 is the next cell, bit 7 its
AND with the cell after it, bit 9 is always 1. -/
theorem s1c_win (a b c d : Bool) :
    656 &&& ((a.toNat + 8) * 4120 + (b.toNat + 8) * 82 + (c.toNat + 8) * 2198 + (d.toNat + 8) * 65) =
      ((rule110 a b c).toNat + 8 * (rule110 a b c && rule110 b c d).toNat + 32) * 2 ^ 4 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The S1 window in the form of `gS1` (no constant out). -/
theorem s1_win0 (a b c d : Bool) :
    144 &&& ((a.toNat + 8) * 4120 + (b.toNat + 8) * 82 + (c.toNat + 8) * 150 + (d.toNat + 8) * 65) =
      ((rule110 a b c).toNat + 8 * (rule110 a b c && rule110 b c d).toNat + 0) * 2 ^ 4 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The B'c window: from (cell, pair, constant 32) slots, bit 7 is the cell two steps later, bit 14 is always 1. -/
theorem bc_win (a b c d e f : Bool) :
    16512 &&& ((a.toNat + 8 * (a && b).toNat + 32) * 1 + (b.toNat + 8 * (b && c).toNat + 32) * 96 +
      (c.toNat + 8 * (c && d).toNat + 32) * 150 + (d.toNat + 8 * (d && e).toNat + 32) * 232 +
      (e.toNat + 8 * (e && f).toNat + 32) * 129) =
      ((rule110 (rule110 a b c) (rule110 b c d) (rule110 c d e)).toNat + 128) * 2 ^ 7 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- The block-B window in the form of `gB` (no constant in or out). -/
theorem b_win0 (a b c d e f : Bool) :
    128 &&& ((a.toNat + 8 * (a && b).toNat + 0) * 1 + (b.toNat + 8 * (b && c).toNat + 0) * 96 +
      (c.toNat + 8 * (c && d).toNat + 0) * 150 + (d.toNat + 8 * (d && e).toNat + 0) * 231 +
      (e.toNat + 8 * (e && f).toNat + 0) * 129) =
      ((rule110 (rule110 a b c) (rule110 b c d) (rule110 c d e)).toNat + 0) * 2 ^ 7 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- The S' window: from (cell, constant 128) slots, bit 8 is the next cell and bit 11 is always 1. -/
theorem sp_win (a b c : Bool) :
    2304 &&& ((a.toNat + 128) * 18 + (b.toNat + 128) * 128 + (c.toNat + 128) * 255) =
      ((rule110 a b c).toNat + 8) * 2 ^ 8 := by
  cases a <;> cases b <;> cases c <;> decide

/-- S1-type step with any multiplier `c3 2^51 + c2 2^34 + c1 2^17 + c0`: from (cell + 8) slots to (next cell, AND
pair, constant `c'`) slots, given its window identity. -/
theorem gS1 (row : List Bool) (hrow : row.length = 256) (N lo d c' lane a j lo' n a' d' j' c0 c1 c2 c3 M : Nat)
    (hj : j ≤ 7) (hN : N ≤ 276) (hd : d ≤ lo) (hlo : lo' = lo + 3) (hn : lo' + n = N) (ha : a' = a + 4)
    (hd' : d' = d + 1) (hj' : j' = j + 1) (hl : lane < 2 ^ 17)
    (hM : M = 0 * 2 ^ 68 + c3 * 2 ^ 51 + c2 * 2 ^ 34 + c1 * 2 ^ 17 + c0)
    (hG : (8 + 1) * c3 + (8 + 1) * c2 + (8 + 1) * c1 + (8 + 1) * c0 < 2 ^ 17)
    (hw : ∀ x y z w : Bool, lane &&& ((x.toNat + 8) * c3 + (y.toNat + 8) * c2 + (z.toNat + 8) * c1 +
      (w.toNat + 8) * c0) = ((rule110 x y z).toNat + 8 * (rule110 x y z && rule110 y z w).toNat + c') * 2 ^ 4) :
    sMask lane lo' n a &&& M * (2 ^ a * pack 17 (stO N lo d 8 row j) 280) =
      2 ^ a' * pack 17 (stQ N lo' d' c' row j') 280 := by
  subst hlo ha hd' hj' hM
  have hf := stO_le N lo d 8 row j
  rw [sMask_pk lane _ n a 280 (by omega),
    mstep a lane _ _ c0 c1 c2 c3 0 _ hl (fun s hs => stO_zero N lo d 8 row j s (by omega)) (fun s => by
      have h3 := Nat.mul_le_mul_right c3 (sh_le _ _ (sh_le _ _ (sh_le _ _ hf)) s)
      have h2 := Nat.mul_le_mul_right c2 (sh_le _ _ (sh_le _ _ hf) s)
      have h1 := Nat.mul_le_mul_right c1 (sh_le _ _ hf s)
      have h0 := Nat.mul_le_mul_right c0 (hf s)
      omega),
    show (2 : Nat) ^ (a + 4) = 2 ^ a * 2 ^ 4 from Nat.pow_add 2 a 4, Nat.mul_assoc]
  refine congrArg (fun x => 2 ^ a * x) ?_
  rw [Nat.mul_comm (2 ^ 4) (pack 17 (stQ N (lo + 3) (d + 1) c' row (j + 1)) 280), pack_mul]
  apply pack_congr; intro s hs
  by_cases h : lo + 3 ≤ s ∧ s < lo + 3 + n
  · rw [ite_eq_left h, Nat.mul_zero, Nat.zero_add, sh3_eq _ s (by omega), sh2_eq _ s (by omega), sh1_eq _ s (by omega)]
    unfold stO stQ
    rw [ite_eq_left (show lo ≤ s - 3 ∧ s - 3 < N by omega), ite_eq_left (show lo ≤ s - 2 ∧ s - 2 < N by omega),
      ite_eq_left (show lo ≤ s - 1 ∧ s - 1 < N by omega), ite_eq_left (show lo ≤ s ∧ s < N by omega),
      ite_eq_left (show lo + 3 ≤ s ∧ s < N by omega), hw,
      show s - (d + 1) = s - 1 - d by omega, show s + 1 - (d + 1) = s - d by omega,
      cb_succ' row hrow j (s - 1 - d) (s - 3 - d) (s - 2 - d) (by omega) (by omega) (by omega) (by omega),
      cb_succ' row hrow j (s - d) (s - 2 - d) (s - 1 - d) (by omega) (by omega) (by omega) (by omega)]
  · rw [ite_eq_right h]
    unfold stQ
    rw [ite_eq_right (by omega), Nat.zero_mul]

/-- Two-step block (multiplier `c4 2^68 + c3 2^51 + c2 2^34 + c1 2^17 + c0`): from (cell, AND pair, constant `cin`)
slots to (cell two steps later, constant `cout`) slots, given its window identity. -/
theorem gB (row : List Bool) (hrow : row.length = 256)
    (N lo d cin cout lane a j lo' n N' a' j' c0 c1 c2 c3 c4 M : Nat) (hj : j ≤ 6) (hN : N ≤ 276) (hd : d ≤ lo)
    (hlo : lo + 4 ≤ lo') (hn : lo' + n ≤ N) (hN' : N' = lo' + n) (ha : a' = a + 7) (hj' : j' = j + 2)
    (hl : lane < 2 ^ 17) (hM : M = c4 * 2 ^ 68 + c3 * 2 ^ 51 + c2 * 2 ^ 34 + c1 * 2 ^ 17 + c0)
    (hG : (cin + 9) * c4 + (cin + 9) * c3 + (cin + 9) * c2 + (cin + 9) * c1 + (cin + 9) * c0 < 2 ^ 17)
    (hw : ∀ x y z u v w : Bool, lane &&& ((x.toNat + 8 * (x && y).toNat + cin) * c4 +
      (y.toNat + 8 * (y && z).toNat + cin) * c3 + (z.toNat + 8 * (z && u).toNat + cin) * c2 +
      (u.toNat + 8 * (u && v).toNat + cin) * c1 + (v.toNat + 8 * (v && w).toNat + cin) * c0) =
      ((rule110 (rule110 x y z) (rule110 y z u) (rule110 z u v)).toNat + cout) * 2 ^ 7) :
    sMask lane lo' n a &&& M * (2 ^ a * pack 17 (stQ N lo d cin row j) 280) =
      2 ^ a' * pack 17 (stO N' lo' d cout row j') 280 := by
  subst hM hN' ha hj'
  have hf := stQ_le N lo d cin row j
  rw [sMask_pk lane lo' n a 280 (by omega),
    mstep a lane _ _ c0 c1 c2 c3 c4 _ hl (fun s hs => stQ_zero N lo d cin row j s (by omega)) (fun s => by
      have h4 := Nat.mul_le_mul_right c4 (sh_le _ _ (sh_le _ _ (sh_le _ _ (sh_le _ _ hf))) s)
      have h3 := Nat.mul_le_mul_right c3 (sh_le _ _ (sh_le _ _ (sh_le _ _ hf)) s)
      have h2 := Nat.mul_le_mul_right c2 (sh_le _ _ (sh_le _ _ hf) s)
      have h1 := Nat.mul_le_mul_right c1 (sh_le _ _ hf s)
      have h0 := Nat.mul_le_mul_right c0 (hf s)
      omega),
    show (2 : Nat) ^ (a + 7) = 2 ^ a * 2 ^ 7 from Nat.pow_add 2 a 7, Nat.mul_assoc]
  refine congrArg (fun x => 2 ^ a * x) ?_
  rw [Nat.mul_comm (2 ^ 7) (pack 17 (stO (lo' + n) lo' d cout row (j + 2)) 280), pack_mul]
  apply pack_congr; intro s hs
  by_cases h : lo' ≤ s ∧ s < lo' + n
  · rw [ite_eq_left h, sh4_eq _ s (by omega), sh3_eq _ s (by omega), sh2_eq _ s (by omega), sh1_eq _ s (by omega)]
    unfold stQ stO
    rw [ite_eq_left (show lo ≤ s - 4 ∧ s - 4 < N by omega), ite_eq_left (show lo ≤ s - 3 ∧ s - 3 < N by omega),
      ite_eq_left (show lo ≤ s - 2 ∧ s - 2 < N by omega), ite_eq_left (show lo ≤ s - 1 ∧ s - 1 < N by omega),
      ite_eq_left (show lo ≤ s ∧ s < N by omega), ite_eq_left h,
      show s - 4 + 1 - d = s - 3 - d by omega, show s - 3 + 1 - d = s - 2 - d by omega,
      show s - 2 + 1 - d = s - 1 - d by omega, show s - 1 + 1 - d = s - d by omega, hw,
      cb_succ' row hrow (j + 1) (s - d) (s - 2 - d) (s - 1 - d) (by omega) (by omega) (by omega) (by omega),
      cb_succ' row hrow j (s - 2 - d) (s - 4 - d) (s - 3 - d) (by omega) (by omega) (by omega) (by omega),
      cb_succ' row hrow j (s - 1 - d) (s - 3 - d) (s - 2 - d) (by omega) (by omega) (by omega) (by omega),
      cb_succ' row hrow j (s - d) (s - 2 - d) (s - 1 - d) (by omega) (by omega) (by omega) (by omega)]
  · rw [ite_eq_right h]
    unfold stO
    rw [ite_eq_right h, Nat.zero_mul]

/-- One-step three-tap stencil (multiplier `c2 2^34 + c1 2^17 + c0`): from (cell, constant `cin`) slots to
(next cell, constant `cout`) slots at bit `p`, given its window identity. -/
theorem gP (row : List Bool) (hrow : row.length = 256)
    (N lo d cin cout lane a p j lo' n N' a' j' c0 c1 c2 M : Nat) (hj : j ≤ 7) (hN : N ≤ 276) (hd : d ≤ lo)
    (hlo : lo + 2 ≤ lo') (hn : lo' + n ≤ N) (hN' : N' = lo' + n) (ha : a' = a + p) (hj' : j' = j + 1)
    (hl : lane < 2 ^ 17) (hM : M = 0 * 2 ^ 68 + 0 * 2 ^ 51 + c2 * 2 ^ 34 + c1 * 2 ^ 17 + c0)
    (hG : (cin + 1) * c2 + (cin + 1) * c1 + (cin + 1) * c0 < 2 ^ 17)
    (hw : ∀ x y z : Bool, lane &&& ((x.toNat + cin) * c2 + (y.toNat + cin) * c1 + (z.toNat + cin) * c0) =
      ((rule110 x y z).toNat + cout) * 2 ^ p) :
    sMask lane lo' n a &&& M * (2 ^ a * pack 17 (stO N lo d cin row j) 280) =
      2 ^ a' * pack 17 (stO N' lo' d cout row j') 280 := by
  subst hM hN' ha hj'
  have hf := stO_le N lo d cin row j
  rw [sMask_pk lane lo' n a 280 (by omega),
    mstep a lane _ _ c0 c1 c2 0 0 _ hl (fun s hs => stO_zero N lo d cin row j s (by omega)) (fun s => by
      have h2 := Nat.mul_le_mul_right c2 (sh_le _ _ (sh_le _ _ hf) s)
      have h1 := Nat.mul_le_mul_right c1 (sh_le _ _ hf s)
      have h0 := Nat.mul_le_mul_right c0 (hf s)
      omega),
    show (2 : Nat) ^ (a + p) = 2 ^ a * 2 ^ p from Nat.pow_add 2 a p, Nat.mul_assoc]
  refine congrArg (fun x => 2 ^ a * x) ?_
  rw [Nat.mul_comm (2 ^ p) (pack 17 (stO (lo' + n) lo' d cout row (j + 1)) 280), pack_mul]
  apply pack_congr; intro s hs
  by_cases h : lo' ≤ s ∧ s < lo' + n
  · rw [ite_eq_left h]
    simp only [Nat.mul_zero, Nat.zero_add]
    rw [sh2_eq _ s (by omega), sh1_eq _ s (by omega)]
    unfold stO
    rw [ite_eq_left (show lo ≤ s - 2 ∧ s - 2 < N by omega), ite_eq_left (show lo ≤ s - 1 ∧ s - 1 < N by omega),
      ite_eq_left (show lo ≤ s ∧ s < N by omega), ite_eq_left h, hw,
      cb_succ' row hrow j (s - d) (s - 2 - d) (s - 1 - d) (by omega) (by omega) (by omega) (by omega)]
  · rw [ite_eq_right h]
    unfold stO
    rw [ite_eq_right h, Nat.zero_mul]

/-- RO256 read-out of a final frame whose slot `lo + i` holds cell `i` (offset `d`, `lo = d + t + 8`). -/
theorem readoutO (row : List Bool) (hrow : row.length = 256) (a lo d k e N t : Nat) (hlo : lo = d + k + 11)
    (he : e + a + 17 * lo = 528) (hN : N = lo + 256) (ht : t = k + 3) (hl : lo + 256 ≤ 280) :
    ((rTR ()) &&& (2 ^ e * pack 16 (fun _ => 1) 16) * (2 ^ a * pack 17 (stO N lo d 0 row t) 280)) % (rMR ()) =
      encodeRow (iterRow t row) := by
  subst hN ht
  have ha : pack 17 (stO (lo + 256) lo d 0 row (k + 3)) 280 =
      2 ^ (17 * lo) * pack 17 (fun i => (cb row (k + 3) (lo + i - d)).toNat) 256 := by
    rw [pack_tail 17 _ (lo + 256) 280 (by omega) (fun i h1 _ => by unfold stO; rw [ite_eq_right (by omega)]),
      pack_append' 17 _ lo 256 (lo + 256) rfl,
      pack_zero 17 _ lo (fun i hi => by unfold stO; rw [ite_eq_right (by omega)]), Nat.zero_add]
    refine congrArg (fun x => 2 ^ (17 * lo) * x) ?_
    apply pack_congr; intro i hi
    unfold stO
    rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_zero]
  have hb : 2 ^ e * pack 16 (fun _ => 1) 16 * (2 ^ a * pack 17 (stO (lo + 256) lo d 0 row (k + 3)) 280) =
      2 ^ 528 * pack 16 (fun _ => pack 17 (fun i => (cb row (k + 3) (lo + i - d)).toNat) 256) 16 := by
    rw [ha, show (2 : Nat) ^ 528 = 2 ^ e * (2 ^ a * 2 ^ (17 * lo)) by
      rw [← Nat.pow_add, ← Nat.pow_add, show e + (a + 17 * lo) = 528 by omega]]
    generalize pack 17 (fun i => (cb row (k + 3) (lo + i - d)).toNat) 256 = XC
    rw [← pack_const 16 XC 16]
    generalize pack 16 (fun _ => 1) 16 = K
    generalize (2 : Nat) ^ e = A
    generalize (2 : Nat) ^ a = B
    generalize (2 : Nat) ^ (17 * lo) = C
    ac_rfl
  rw [hb, rTR_pk, rMR_eq]
  refine ro_fin _ _ (fun i hi => ?_) (ones_lt row hrow k)
  show cb row (k + 3) (lo + i - d) = _
  unfold cb
  rw [show (lo + i - d + 504 - (k + 3)) % 256 = i by omega]

/-! #### Unique operands for `t = 4` (r18ca s4, SCU)

The `t = 4` tail runs on the 272-slot frame one bit up (spread multiplier `2 eG`, masks with base bit + 1, read-out
multiplier `2^237`), so none of its literals equals a `t = 8` literal. Its plain step, S1 and block B each carry an extra
term `2^j X` on slot bit 8 above the kept bits (plain step: weight `4096 + 256` on the garbage tap, dropped by
`plain_slotG`; S1 and B: weight `+ 256` on the middle tap, inside the window identities `s1_win25`, `b_win25`); its
read-out mask has one extra bit above every product (`readoutOx`). -/

theorem dM63u_st : (dM63u ()) = 0 * 2 ^ 68 + 4352 * 2 ^ 51 + 2 * 2 ^ 34 + 8 * 2 ^ 17 + 15 := by
  unfold dM63u; rw [p_add, dM63_eq, dM_eq, shl_eq, Nat.mul_one]
theorem dS1u_st : (dS1u ()) = 0 * 2 ^ 68 + 4120 * 2 ^ 51 + 82 * 2 ^ 34 + 406 * 2 ^ 17 + 65 := by
  unfold dS1u; rw [p_add, dS1_st, shl_eq, Nat.mul_one]
theorem dBu_st : (dBu ()) = 1 * 2 ^ 68 + 96 * 2 ^ 51 + 150 * 2 ^ 34 + 487 * 2 ^ 17 + 129 := by
  unfold dBu; rw [p_add, dB_st, shl_eq, Nat.mul_one]
theorem dS1c_st : (dS1c ()) = 0 * 2 ^ 68 + 4120 * 2 ^ 51 + 82 * 2 ^ 34 + 2198 * 2 ^ 17 + 65 := by
  unfold dS1c; rw [p_add, dS1_st, shl_eq, Nat.mul_one]
theorem eG4_eq : (eG4 ()) = 2 ^ 1 * (eG ()) := by unfold eG4; rw [p_mul, Nat.pow_one]
theorem rTR4_eq : (rTR4 ()) = (rTR ()) + 2 ^ 5106 := by unfold rTR4; rw [p_add, shl_eq, Nat.mul_one]
theorem sT2_4 : sMask 1 0 272 55 = 2 ^ 1 * (dT2 ()) := by decide +kernel
theorem sK8_4 : sMask 8 0 272 55 = 2 ^ 1 * (dK8 ()) := by decide +kernel
theorem rTR_lt : (rTR ()) < 2 ^ 5105 := by decide +kernel

theorem and_lowP (a g c p : Nat) (ha : a < 2 ^ p) (hg : g < 2 ^ p) : a &&& (g + c * 2 ^ p) = a &&& g := by
  have e : g + c * 2 ^ p = 2 ^ p * c + g := by rw [Nat.mul_comm, Nat.add_comm]
  apply Nat.eq_of_testBit_eq; intro i
  rw [e, Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hg]
  by_cases h : i < p
  · simp [h]
  · have ha' : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [ha']

theorem plain_slotG (lane w z x y v c3 : Nat) (hl : lane < 256) (hc : c3 % 256 = 0) (hx : x ≤ 9) (hy : y ≤ 9)
    (hv : v ≤ 9) : lane &&& (w * 0 + z * c3 + x * 2 + y * 8 + v * 15) = lane &&& (x * 2 + y * 8 + v * 15) := by
  obtain ⟨q, rfl⟩ : ∃ q, c3 = 256 * q := ⟨c3 / 256, by omega⟩
  rw [show w * 0 + z * (256 * q) + x * 2 + y * 8 + v * 15 = (x * 2 + y * 8 + v * 15) + z * q * 2 ^ 8 by
    rw [show (2 : Nat) ^ 8 = 256 by decide, Nat.mul_zero, Nat.zero_add, Nat.mul_left_comm z 256 q,
      Nat.mul_comm 256 (z * q)]; omega]
  exact and_lowP _ _ _ 8 (by rw [show (2 : Nat) ^ 8 = 256 by decide]; exact hl)
    (by rw [show (2 : Nat) ^ 8 = 256 by decide]; omega)

/-- A plain step on an `N`-slot frame based at bit `a`, with any multiplier `c3 2^51 + 2 2^34 + 8 2^17 + 15` whose
garbage weight `c3` is a multiple of `2^8` (B63 has `c3 = 4096`; `4352` adds a unique `2^59` term). -/
theorem wstepG (row : List Bool) (hrow : row.length = 256) (N a a' k k' lo n c3 M : Nat) (hk : k ≤ 6)
    (hN : N ≤ 276) (hlo : lo = 2 * k + 2) (hn : lo + n = N) (ha : a' = a + 4) (hk' : k' = k + 1)
    (hM : M = 0 * 2 ^ 68 + c3 * 2 ^ 51 + 2 * 2 ^ 34 + 8 * 2 ^ 17 + 15) (hc : c3 % 256 = 0)
    (hcb : (8 + 1) * c3 + 225 < 2 ^ 17) :
    sMask 144 lo n a &&& M * (2 ^ a * pack 17 (stW N row k) 280) = 2 ^ a' * pack 17 (stW N row k') 280 := by
  subst hlo ha hk' hM
  have hb := stW_le N row k
  rw [sMask_pk 144 _ n a 280 (by omega),
    mstep _ 144 _ _ 15 8 2 c3 0 _ (by decide) (fun s hs => stW_zero N row k s (by omega)) (fun s => by
      have := sh_le _ _ (sh_le _ _ (sh_le _ _ (sh_le _ _ hb))) s
      have h3 := Nat.mul_le_mul_right c3 (sh_le _ _ (sh_le _ _ (sh_le _ _ hb)) s)
      have := sh_le _ _ (sh_le _ _ hb) s
      have := sh_le _ _ hb s
      have := hb s
      omega),
    show (2 : Nat) ^ (a + 4) = 2 ^ a * 2 ^ 4 from Nat.pow_add 2 a 4, Nat.mul_assoc]
  refine congrArg (fun x => 2 ^ a * x) ?_
  rw [Nat.mul_comm (2 ^ 4) (pack 17 (stW N row (k + 1)) 280), pack_mul]
  apply pack_congr; intro s hs
  by_cases h : 2 * k + 2 ≤ s ∧ s < 2 * k + 2 + n
  · rw [ite_eq_left h, plain_slotG _ _ _ _ _ _ c3 (by decide) hc (sh_le _ _ (sh_le _ _ hb) s) (sh_le _ _ hb s) (hb s),
      sh2_eq _ s (by omega), sh1_eq _ s (by omega)]
    unfold stW
    rw [ite_eq_left (show 2 * k ≤ s - 2 ∧ s - 2 < N by omega), ite_eq_left (show 2 * k ≤ s - 1 ∧ s - 1 < N by omega),
      ite_eq_left (show 2 * k ≤ s ∧ s < N by omega), ite_eq_left (show 2 * (k + 1) ≤ s ∧ s < N by omega),
      cb_succ row hrow k s (by omega) (by omega), Nat.and_comm, lane144]
  · rw [ite_eq_right h]
    unfold stW
    rw [ite_eq_right (by omega), Nat.zero_mul]

theorem stW_O (N : Nat) (row : List Bool) : pack 17 (stW N row 1) 280 = pack 17 (stO N 2 0 8 row 1) 280 := by
  refine pack_congr _ _ _ _ (fun s _ => ?_)
  unfold stW stO
  simp only [Nat.sub_zero, Nat.mul_one]

theorem s1_win25 (a b c d : Bool) :
    144 &&& ((a.toNat + 8) * 4120 + (b.toNat + 8) * 82 + (c.toNat + 8) * 406 + (d.toNat + 8) * 65) =
      ((rule110 a b c).toNat + 8 * (rule110 a b c && rule110 b c d).toNat + 0) * 2 ^ 4 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem b_win25 (a b c d e f : Bool) :
    128 &&& ((a.toNat + 8 * (a && b).toNat + 0) * 1 + (b.toNat + 8 * (b && c).toNat + 0) * 96 +
      (c.toNat + 8 * (c && d).toNat + 0) * 150 + (d.toNat + 8 * (d && e).toNat + 0) * 487 +
      (e.toNat + 8 * (e && f).toNat + 0) * 129) =
      ((rule110 (rule110 a b c) (rule110 b c d) (rule110 c d e)).toNat + 0) * 2 ^ 7 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem pack_top_lt (d : Nat) (f : Nat → Nat) (k : Nat) (hf : ∀ i < k, f i < 2 ^ d) (ht : f k ≤ 1) :
    pack d f (k + 1) < 2 ^ (d * k + 1) := by
  have h1 := pack_lt d f k hf
  have h2 : f k * 2 ^ (d * k) ≤ 1 * 2 ^ (d * k) := Nat.mul_le_mul_right _ ht
  simp only [pack]
  rw [Nat.pow_succ]; omega

theorem land_add_high (T P J : Nat) (_hT : T < 2 ^ J) (hP : P < 2 ^ J) : (T + 2 ^ J) &&& P = T &&& P := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases h : i < J
  · rw [testBit_add_two_pow_lo _ _ _ h]
  · have : P.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hP (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

theorem exp5105 (x y z : Nat) : x + y + (16 * 15 + 1 + (17 * (z + 255) + 1)) = x + y + 17 * z + 4577 := by omega

theorem readoutOx (row : List Bool) (hrow : row.length = 256) (a lo d k e N t J : Nat) (hlo : lo = d + k + 11)
    (he : e + a + 17 * lo = 528) (hN : N = lo + 256) (ht : t = k + 3) (hl : lo + 256 ≤ 280) (hJ : 5105 ≤ J) :
    (((rTR ()) + 2 ^ J) &&& (2 ^ e * pack 16 (fun _ => 1) 16) * (2 ^ a * pack 17 (stO N lo d 0 row t) 280)) %
      (rMR ()) = encodeRow (iterRow t row) := by
  have hexp : e + a + (16 * 15 + 1 + (17 * (lo + 255) + 1)) ≤ J := by rw [exp5105, he]; exact hJ
  have hK : pack 16 (fun _ => 1) 16 < 2 ^ (16 * 15 + 1) := pack_top_lt 16 _ 15 (fun _ _ => by decide) (Nat.le_refl _)
  have hF : pack 17 (stO N lo d 0 row t) 280 < 2 ^ (17 * (lo + 255) + 1) := by
    rw [pack_tail 17 _ (lo + 255 + 1) 280 hl (fun i h1 _ => stO_zero _ _ _ _ _ _ _ (by rw [hN]; exact h1))]
    exact pack_top_lt 17 _ (lo + 255) (fun i _ => Nat.lt_of_le_of_lt (stO_le _ _ _ _ _ _ _) (by decide))
      (stO_le _ _ _ _ _ _ _)
  have hP : (2 ^ e * pack 16 (fun _ => 1) 16) * (2 ^ a * pack 17 (stO N lo d 0 row t) 280) < 2 ^ J := by
    generalize pack 16 (fun _ => 1) 16 = K at hK ⊢
    generalize pack 17 (stO N lo d 0 row t) 280 = F at hF ⊢
    have hm : K * F < 2 ^ (16 * 15 + 1) * 2 ^ (17 * (lo + 255) + 1) :=
      Nat.mul_lt_mul_of_lt_of_le hK (Nat.le_of_lt hF) (Nat.two_pow_pos _)
    have hm2 := Nat.mul_lt_mul_of_pos_left hm (Nat.two_pow_pos (e + a))
    rw [show 2 ^ e * K * (2 ^ a * F) = 2 ^ (e + a) * (K * F) by rw [Nat.pow_add]; ac_rfl]
    refine Nat.lt_of_lt_of_le hm2 ?_
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) hexp
  rw [land_add_high _ _ _ (Nat.lt_of_lt_of_le rTR_lt (Nat.pow_le_pow_right (by decide) hJ)) hP]
  exact readoutO row hrow a lo d k e N t hlo he hN ht hl

/-! #### OR-spread (r19ca, f1 S1, critic item 1)

The spread is `X = J lor (G R)`, `J` all ones below the frame top except the cell bits. Below the frame top `X` is
`2^W - 1 - Z`, `Z` the complemented cells (`or_split`), so the first product there is the complement of the
carry-free `M Z + M - 1` (`compl_mul`), read slot by slot (`compl_frame`): the first piece P1 gives `NOT y + 8` at bit 2
of every slot (`p1_win`), and the second piece P2 (P2c for `t = 8`) is an S1 (S1c) twin reading complemented cells
(`gS1N`). -/

/-- Slots `lo .. N - 1` hold `4 (NOT cb row j (s - d) + 8)`. -/
def stN (N lo d : Nat) (row : List Bool) (j s : Nat) : Nat :=
  if lo ≤ s ∧ s < N then 4 * ((!cb row j (s - d)).toNat + 8) else 0

theorem stN_le (N lo d : Nat) (row : List Bool) (j s : Nat) : stN N lo d row j s ≤ 36 := by
  unfold stN; split
  · have := Bool.toNat_le (!cb row j (s - d)); omega
  · omega

theorem stN_zero (N lo d : Nat) (row : List Bool) (j s : Nat) (hs : N ≤ s) : stN N lo d row j s = 0 := by
  unfold stN; rw [ite_eq_right (by omega)]

theorem or_split (T G W : Nat) (hT : T < 2 ^ W) :
    ((2 ^ W - 1) ^^^ T) ||| G = 2 ^ W * (G / 2 ^ W) + (2 ^ W - 1 - (T - (T &&& G))) := by
  have e1 : T - (T &&& G) = T ^^^ (T &&& G) := sub_submask _ _ (by rw [← Nat.and_assoc, Nat.and_self])
  have hx : T ^^^ (T &&& G) < 2 ^ W := Nat.xor_lt_two_pow hT (Nat.lt_of_le_of_lt Nat.and_le_left hT)
  have e2 : 2 ^ W - 1 - (T ^^^ (T &&& G)) = (2 ^ W - 1) ^^^ (T ^^^ (T &&& G)) := by
    refine sub_submask _ _ ?_
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  have h1 : 2 ^ W - 1 - (T ^^^ (T &&& G)) < 2 ^ W := by have := Nat.two_pow_pos W; omega
  rw [e1]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_two_pow_mul_add _ h1]
  by_cases hi : i < W
  · rw [ite_eq_left hi, e2]
    simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
    cases T.testBit i <;> cases G.testBit i <;> rfl
  · rw [ite_eq_right hi, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    have hTi : T.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hT (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hTi, decide_eq_false hi]
    cases G.testBit i <;> rfl

theorem mod_compl (A Y p K : Nat) (hp : 0 < p) (h : A + Y + 1 = p * K) : A % p = p - 1 - Y % p := by
  have hA := Nat.div_add_mod A p
  have hY := Nat.div_add_mod Y p
  have ha := Nat.mod_lt A hp
  have hy := Nat.mod_lt Y hp
  have hr : A % p + Y % p + 1 = p * (K - A / p - Y / p) := by
    rw [Nat.mul_sub, Nat.mul_sub]; omega
  generalize K - A / p - Y / p = q at hr
  rcases Nat.lt_or_ge q 2 with hq | hq
  · rcases Nat.lt_or_ge q 1 with hq1 | hq1
    · rw [show q = 0 by omega, Nat.mul_zero] at hr; omega
    · rw [show q = 1 by omega, Nat.mul_one] at hr; omega
  · have := Nat.mul_le_mul_left p hq
    omega

theorem compl_mul (M H Z W i : Nat) (hM : 1 ≤ M) (hZ : Z < 2 ^ W) (hi : i < W) :
    (M * (2 ^ W * H + (2 ^ W - 1 - Z))).testBit i = !(M * Z + M - 1).testBit i := by
  have hp := Nat.two_pow_pos W
  have key : M * (2 ^ W * H + (2 ^ W - 1 - Z)) + (M * Z + M - 1) + 1 = 2 ^ W * (M * H + M) := by
    generalize hQ : 2 ^ W - 1 - Z = Q
    have e : 2 ^ W = Q + Z + 1 := by omega
    have e2 : M * Z + M - 1 + 1 = M * Z + M := by
      have : 1 ≤ M * Z + M := Nat.le_trans hM (Nat.le_add_left _ _)
      omega
    rw [Nat.add_assoc, e2, e]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    ac_rfl
  have h1 : (M * (2 ^ W * H + (2 ^ W - 1 - Z))).testBit i =
      ((M * (2 ^ W * H + (2 ^ W - 1 - Z))) % 2 ^ W).testBit i := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  rw [h1, mod_compl _ _ _ _ hp key]
  have hy := Nat.mod_lt (M * Z + M - 1) hp
  rw [sub_submask (2 ^ W - 1) _ (by rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]),
    Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, decide_eq_true hi]
  simp

theorem compl_frame (b NS W : Nat) (K v : Nat → Nat) (m0 X Y : Nat) (hW : W = b + 17 * NS)
    (hK : ∀ s, K s < 2 ^ 17) (hK0 : ∀ s, NS ≤ s → K s = 0) (hv : ∀ s, v s < 2 ^ 17) (hm0 : m0 < 2 ^ b)
    (hY : Y = 2 ^ b * pack 17 v 280 + m0)
    (hX : ∀ i, b ≤ i → i < W → X.testBit i = !Y.testBit i) :
    2 ^ b * pack 17 K 280 &&& X = 2 ^ b * pack 17 (fun s => K s &&& ((2 ^ 17 - 1) ^^^ v s)) 280 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul]
  by_cases hb : b ≤ i
  · rw [decide_eq_true hb, Bool.true_and, Bool.true_and,
      testBit_pack 17 (by decide) K 280 (fun s _ => hK s),
      testBit_pack 17 (by decide) _ 280 (fun s _ => Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow (by decide) (hv s)))]
    by_cases hs : (i - b) / 17 < NS
    · have hiW : i < W := by omega
      rw [hX i hb hiW, hY, Nat.testBit_two_pow_mul_add _ hm0, ite_eq_right (by omega),
        testBit_pack 17 (by decide) v 280 (fun s _ => hv s), Nat.testBit_and, Nat.testBit_xor,
        Nat.testBit_two_pow_sub_one, decide_eq_true (Nat.mod_lt (i - b) (by decide))]
      cases decide ((i - b) / 17 < 280) <;> simp
    · rw [hK0 _ (by omega), Nat.zero_and]
      simp
  · simp [hb]

theorem and36_lo (L k : Nat) (hL : L < 256) : 36 &&& (131071 ^^^ (L + 256 * k)) = 36 &&& (255 ^^^ L) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor]
  by_cases hj : j < 8
  · rw [show L + 256 * k = 2 ^ 8 * k + L by omega, Nat.testBit_two_pow_mul_add _ (by omega), ite_eq_left hj,
      show (131071 : Nat) = 2 ^ 17 - 1 by decide, show (255 : Nat) = 2 ^ 8 - 1 by decide,
      Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, decide_eq_true hj, decide_eq_true (by omega : j < 17)]
  · have : (36 : Nat).testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (36 : Nat) < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

/-- The P1 window: on complemented cells with weights 7, 5, 69, the complement keeps `NOT y` at bit 2 and 1 at bit 5. -/
theorem p1_win (a b c : Bool) :
    36 &&& (255 ^^^ ((!a).toNat * 7 + (!b).toNat * 5 + (!c).toNat * 69)) = 4 * ((!rule110 a b c).toNat + 8) := by
  cases a <;> cases b <;> cases c <;> decide

/-- The P2 window (`t = 4`): from `4 (NOT x + 8)` slots, the S1 format (next cell at bit 4, AND pair at bit 7). -/
theorem p2_win (a b c d : Bool) :
    144 &&& (4 * ((!a).toNat + 8) * 63 + 4 * ((!b).toNat + 8) * 37 + 4 * ((!c).toNat + 8) * 29 +
      4 * ((!d).toNat + 8) * 56) =
      ((rule110 a b c).toNat + 8 * (rule110 a b c && rule110 b c d).toNat + 0) * 2 ^ 4 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The P2c window (`t = 8`): the S1c format (constant 1 at bit 9). -/
theorem p2c_win (a b c d : Bool) :
    656 &&& (4 * ((!a).toNat + 8) * 255 + 4 * ((!b).toNat + 8) * 37 + 4 * ((!c).toNat + 8) * 221 +
      4 * ((!d).toNat + 8) * 248) =
      ((rule110 a b c).toNat + 8 * (rule110 a b c && rule110 b c d).toNat + 32) * 2 ^ 4 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- S1-type step reading complemented cells (`stN` slots). -/
theorem gS1N (row : List Bool) (hrow : row.length = 256) (N lo d c' lane a j lo' n a' d' j' c0 c1 c2 c3 M : Nat)
    (hj : j ≤ 7) (hN : N ≤ 276) (hd : d ≤ lo) (hlo : lo' = lo + 3) (hn : lo' + n = N) (ha : a' = a + 4)
    (hd' : d' = d + 1) (hj' : j' = j + 1) (hl : lane < 2 ^ 17)
    (hM : M = 0 * 2 ^ 68 + c3 * 2 ^ 51 + c2 * 2 ^ 34 + c1 * 2 ^ 17 + c0)
    (hG : 36 * c3 + 36 * c2 + 36 * c1 + 36 * c0 < 2 ^ 17)
    (hw : ∀ x y z w : Bool, lane &&& (4 * ((!x).toNat + 8) * c3 + 4 * ((!y).toNat + 8) * c2 +
      4 * ((!z).toNat + 8) * c1 + 4 * ((!w).toNat + 8) * c0) =
      ((rule110 x y z).toNat + 8 * (rule110 x y z && rule110 y z w).toNat + c') * 2 ^ 4) :
    sMask lane lo' n a &&& M * (2 ^ a * pack 17 (stN N lo d row j) 280) =
      2 ^ a' * pack 17 (stQ N lo' d' c' row j') 280 := by
  subst hlo ha hd' hj' hM
  have hf := stN_le N lo d row j
  rw [sMask_pk lane _ n a 280 (by omega),
    mstep a lane _ _ c0 c1 c2 c3 0 _ hl (fun s hs => stN_zero N lo d row j s (by omega)) (fun s => by
      have h3 := Nat.mul_le_mul_right c3 (sh_le _ _ (sh_le _ _ (sh_le _ _ hf)) s)
      have h2 := Nat.mul_le_mul_right c2 (sh_le _ _ (sh_le _ _ hf) s)
      have h1 := Nat.mul_le_mul_right c1 (sh_le _ _ hf s)
      have h0 := Nat.mul_le_mul_right c0 (hf s)
      omega),
    show (2 : Nat) ^ (a + 4) = 2 ^ a * 2 ^ 4 from Nat.pow_add 2 a 4, Nat.mul_assoc]
  refine congrArg (fun x => 2 ^ a * x) ?_
  rw [Nat.mul_comm (2 ^ 4) (pack 17 (stQ N (lo + 3) (d + 1) c' row (j + 1)) 280), pack_mul]
  apply pack_congr; intro s hs
  by_cases h : lo + 3 ≤ s ∧ s < lo + 3 + n
  · rw [ite_eq_left h, Nat.mul_zero, Nat.zero_add, sh3_eq _ s (by omega), sh2_eq _ s (by omega), sh1_eq _ s (by omega)]
    unfold stN stQ
    rw [ite_eq_left (show lo ≤ s - 3 ∧ s - 3 < N by omega), ite_eq_left (show lo ≤ s - 2 ∧ s - 2 < N by omega),
      ite_eq_left (show lo ≤ s - 1 ∧ s - 1 < N by omega), ite_eq_left (show lo ≤ s ∧ s < N by omega),
      ite_eq_left (show lo + 3 ≤ s ∧ s < N by omega), hw,
      show s - (d + 1) = s - 1 - d by omega, show s + 1 - (d + 1) = s - d by omega,
      cb_succ' row hrow j (s - 1 - d) (s - 3 - d) (s - 2 - d) (by omega) (by omega) (by omega) (by omega),
      cb_succ' row hrow j (s - d) (s - 2 - d) (s - 1 - d) (by omega) (by omega) (by omega) (by omega)]
  · rw [ite_eq_right h]
    unfold stQ
    rw [ite_eq_right (by omega), Nat.zero_mul]

theorem p1_slot (w q : Nat) (a b c : Bool) :
    36 &&& (131071 ^^^ (w * (256 * q) + (!a).toNat * 7 + (!b).toNat * 5 + (!c).toNat * 69)) =
      4 * ((!rule110 a b c).toNat + 8) := by
  rw [Nat.mul_left_comm, show 256 * (w * q) + (!a).toNat * 7 + (!b).toNat * 5 + (!c).toNat * 69 =
      ((!a).toNat * 7 + (!b).toNat * 5 + (!c).toNat * 69) + 256 * (w * q) by omega,
    and36_lo _ _ (by cases a <;> cases b <;> cases c <;> decide), p1_win]

theorem cells_pk (row : List Bool) (hr : encodeRow row < 2 ^ 256 - 1) (NS : Nat) (hNS : NS ≤ 280) :
    pack 17 (fun s => ((encodeRow row * 2 ^ 62 % (2 ^ 256 - 1)).testBit ((s + 54) % 256)).toNat) NS =
      pack 17 (fun s => if s < NS then (cb row 0 s).toNat else 0) 280 := by
  rw [pack_tail 17 (fun s => if s < NS then (cb row 0 s).toNat else 0) NS 280 hNS (fun i h1 _ => ite_eq_right (by omega))]
  apply pack_congr; intro s hs
  rw [ite_eq_left hs]
  unfold cb
  rw [rot62_mod _ hr, rot62_bit _ _ (Nat.lt_of_lt_of_le hr (Nat.sub_le _ _)) (Nat.mod_lt _ (by decide)),
    show ((s + 54) % 256 + 194) % 256 = (s + 504 - 0) % 256 by omega]
  rfl

/-- The first piece after the OR-spread: from the cells to `4 (NOT next cell + 8)` slots. -/
theorem orP1 (row : List Bool) (hrow : row.length = 256) (b NS W c3 M m1 m0 G : Nat)
    (hNS : NS ≤ 276) (h2 : 2 ≤ NS) (hW : W = b + 17 * NS)
    (hM : M = 0 * 2 ^ 68 + c3 * 2 ^ 51 + 7 * 2 ^ 34 + 5 * 2 ^ 17 + 69) (hc : c3 % 256 = 0) (hc3 : c3 ≤ 8192)
    (hm : M - 1 = 2 ^ b * m1 + m0) (hm0 : m0 < 2 ^ b) (hm1 : m1 ≤ 1024)
    (hTG : sMask 1 0 NS b &&& G = 2 ^ b * pack 17 (fun s => if s < NS then (cb row 0 s).toNat else 0) 280) :
    sMask 36 2 (NS - 2) b &&& M * (((2 ^ W - 1) ^^^ sMask 1 0 NS b) ||| G) =
      2 ^ b * pack 17 (stN NS 2 0 row 1) 280 := by
  have hM1 : 1 ≤ M := by rw [hM]; omega
  have hT : sMask 1 0 NS b = 2 ^ b * pack 17 (fun s => if 0 ≤ s ∧ s < 0 + NS then 1 else 0) 280 :=
    sMask_pk 1 0 NS b 280 (by omega)
  have hTN : sMask 1 0 NS b < 2 ^ W := by
    rw [sMask_pk 1 0 NS b NS (by omega), hW, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left (pack_lt 17 _ NS (fun i _ => by split <;> decide)) (Nat.two_pow_pos b)
  have hZ : sMask 1 0 NS b - (sMask 1 0 NS b &&& G) =
      2 ^ b * pack 17 (fun s => if s < NS then (!cb row 0 s).toNat else 0) 280 := by
    rw [hTG, hT]
    have e : pack 17 (fun s => if 0 ≤ s ∧ s < 0 + NS then 1 else 0) 280 =
        pack 17 (fun s => if s < NS then (cb row 0 s).toNat else 0) 280 +
        pack 17 (fun s => if s < NS then (!cb row 0 s).toNat else 0) 280 := by
      rw [pack_add]; apply pack_congr; intro s _
      by_cases h : s < NS
      · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left h, ite_eq_left h]; cases cb row 0 s <;> rfl
      · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right h]
    rw [e, Nat.mul_add, Nat.add_sub_cancel_left]
  have hZW : sMask 1 0 NS b - (sMask 1 0 NS b &&& G) < 2 ^ W := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hTN
  rw [or_split _ _ _ hTN, sMask_pk 36 2 (NS - 2) b 280 (by omega)]
  generalize hz : (fun s => if s < NS then (!cb row 0 s).toNat else 0) = z at hZ
  have hz0 : ∀ s, 276 ≤ s → z s = 0 := fun s hs => by rw [← hz]; exact ite_eq_right (by omega)
  have hzle : ∀ s, z s ≤ 1 := fun s => by
    rw [← hz]; dsimp only; split
    · exact Bool.toNat_le _
    · omega
  have hMZ : M * (2 ^ b * pack 17 z 280) = 2 ^ b * pack 17 (fun s => sh (sh (sh (sh z))) s * 0 +
      sh (sh (sh z)) s * c3 + sh (sh z) s * 7 + sh z s * 5 + z s * 69) 280 := by
    rw [hM]; exact stencil_mul b 69 5 7 c3 0 z hz0
  have hP1 : pack 17 (fun i => (if i = 0 then 1 else 0) * m1) 280 = m1 := by
    rw [← pack_mul, pack_single 17 0 280 (by decide), Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
  have hY : M * (sMask 1 0 NS b - (sMask 1 0 NS b &&& G)) + M - 1 =
      2 ^ b * pack 17 (fun s => sh (sh (sh (sh z))) s * 0 + sh (sh (sh z)) s * c3 + sh (sh z) s * 7 + sh z s * 5 +
        z s * 69 + (if s = 0 then 1 else 0) * m1) 280 + m0 := by
    rw [hZ, Nat.add_sub_assoc hM1, hm, hMZ, ← pack_add _ _ (fun i => (if i = 0 then 1 else 0) * m1), hP1,
      Nat.mul_add, Nat.add_assoc]
  rw [compl_frame b NS W _ _ m0 _ _ hW (fun s => by split <;> decide) (fun s hs => ite_eq_right (by omega))
    (fun s => by
      have h4 := sh_le _ _ (sh_le _ _ (sh_le _ _ hzle)) s
      have h3 := Nat.mul_le_mul_right c3 h4
      have h2 := sh_le _ _ (sh_le _ _ hzle) s
      have h1 := sh_le _ _ hzle s
      have h0 := hzle s
      have hb : (if s = 0 then 1 else 0) * m1 ≤ m1 := by split <;> omega
      omega) hm0 hY (fun i _ hi => compl_mul M _ _ W i hM1 hZW hi)]
  refine congrArg (fun x => 2 ^ b * x) ?_
  apply pack_congr; intro s _
  by_cases h : 2 ≤ s ∧ s < 2 + (NS - 2)
  · rw [ite_eq_left h, ite_eq_right (by omega : ¬ s = 0), Nat.zero_mul, Nat.add_zero, Nat.mul_zero, Nat.zero_add,
      sh2_eq z s (by omega), sh1_eq z s (by omega)]
    obtain ⟨q, hq⟩ : ∃ q, c3 = 256 * q := ⟨c3 / 256, by omega⟩
    rw [hq, show (2 : Nat) ^ 17 - 1 = 131071 by decide]
    have e2 : z (s - 2) = (!cb row 0 (s - 2)).toNat := by rw [← hz]; exact ite_eq_left (by omega)
    have e1 : z (s - 1) = (!cb row 0 (s - 1)).toNat := by rw [← hz]; exact ite_eq_left (by omega)
    have e0 : z s = (!cb row 0 s).toNat := by rw [← hz]; exact ite_eq_left (by omega)
    have hc := cb_succ row hrow 0 s (by omega) (by decide)
    simp only [Nat.zero_add] at hc
    rw [e2, e1, e0, p1_slot]
    unfold stN
    rw [ite_eq_left (by omega), Nat.sub_zero, hc]
  · rw [ite_eq_right h, Nat.zero_and]
    unfold stN
    rw [ite_eq_right (by omega)]

theorem dJ4_eq : (dJ4 ()) = (2 ^ 4679 - 1) ^^^ sMask 1 0 272 55 := by decide +kernel
theorem dJ8_eq : (dJ8 ()) = (2 ^ 4712 - 1) ^^^ sMask 1 0 274 54 := by decide +kernel
theorem dP14_st : (dP14 ()) = 0 * 2 ^ 68 + 4352 * 2 ^ 51 + 7 * 2 ^ 34 + 5 * 2 ^ 17 + 69 := by decide +kernel
theorem dP18_st : (dP18 ()) = 0 * 2 ^ 68 + 4096 * 2 ^ 51 + 7 * 2 ^ 34 + 5 * 2 ^ 17 + 69 := by decide +kernel
theorem dP24_st : (dP24 ()) = 0 * 2 ^ 68 + 63 * 2 ^ 51 + 37 * 2 ^ 34 + 29 * 2 ^ 17 + 56 := by decide +kernel
theorem dP28_st : (dP28 ()) = 0 * 2 ^ 68 + 255 * 2 ^ 51 + 37 * 2 ^ 34 + 221 * 2 ^ 17 + 248 := by decide +kernel
theorem dP14_m : (dP14 ()) - 1 = 2 ^ 55 * 272 + (68 + 5 * 2 ^ 17 + 7 * 2 ^ 34) := by decide +kernel
theorem dP18_m : (dP18 ()) - 1 = 2 ^ 54 * 512 + (68 + 5 * 2 ^ 17 + 7 * 2 ^ 34) := by decide +kernel
theorem dP24s_eq : (dP24s ()) = 2 ^ 7 * (dP24 ()) := by decide +kernel
theorem dP28s_eq : (dP28s ()) = 2 ^ 5 * (dP28 ()) := by decide +kernel
/-- Both scaled second pieces are one-limb big numbers (documentation; not used by the proof). -/
theorem dP2s_big : 2 ^ 63 ≤ (dP24s ()) ∧ (dP24s ()) < 2 ^ 64 ∧ 2 ^ 63 ≤ (dP28s ()) ∧ (dP28s ()) < 2 ^ 64 := by
  decide +kernel
theorem mul_shift (k a a' P X : Nat) (h : a' = a + k) : (2 ^ k * P) * (2 ^ a * X) = P * (2 ^ a' * X) := by
  rw [h, Nat.pow_add]; ac_rfl
theorem rKR4o_pk : (rKR4o ()) = 2 ^ 234 * pack 16 (fun _ => 1) 16 := by
  rw [← ones_eq 16 16 (by decide)]; unfold rKR4o; simp only [shl_eq, p_div, p_sub, p_mul, Nat.mul_one]
theorem rKR8o_pk : (rKR8o ()) = 2 ^ 133 * pack 16 (fun _ => 1) 16 := by
  rw [← ones_eq 16 16 (by decide)]; unfold rKR8o; simp only [shl_eq, p_div, p_sub, p_mul, Nat.mul_one]

/-! #### The tails (OR-spread: t = 8 C12, t = 4 on its own frame) -/

theorem tailE8_spec (seed : Nat) (hs : seed < 2 ^ 32) :
    tailE8 (pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 * 2 ^ 62 % (2 ^ 256 - 1)) =
      encodeRow (iterRow 8 (initRowFor seed)) := by
  have hR : pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 * 2 ^ 62 % (2 ^ 256 - 1) < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.sub_le _ _)
  have hrow := length_initRowFor seed
  have hTG : sMask 1 0 274 54 &&& (eG ()) * (pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 * 2 ^ 62 %
      (2 ^ 256 - 1)) = 2 ^ 54 * pack 17 (fun s => if s < 274 then (cb (initRowFor seed) 0 s).toNat else 0) 280 := by
    rw [spreadW _ hR, bridgeW seed hs, cells_pk _ (initRowFor_lt seed) 274 (by decide)]
  unfold tailE8
  dsimp only
  simp only [p_land, p_mul, p_mod, p_lor]
  rw [dJ8_eq, orP1 _ hrow 54 274 4712 4096 (dP18 ()) 512 _ _ (by decide) (by decide) (by decide) dP18_st (by decide)
      (by decide) dP18_m (by decide) (by decide) hTG,
    dP28s_eq, mul_shift 5 54 59 (dP28 ()) _ (by decide),
    gS1N _ hrow 274 2 0 32 656 59 1 5 269 63 1 2 248 221 37 255 (dP28 ()) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) dP28_st (by decide) p2c_win,
    gB _ hrow 274 5 1 32 128 16512 63 2 9 265 274 70 4 129 232 150 96 1 (dBc ()) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) dBc_st (by decide) bc_win,
    gP _ hrow 274 9 1 128 8 2304 70 8 4 11 263 274 78 5 255 128 18 (dSp ()) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) dSp_st (by decide) sp_win,
    gS1 _ hrow 274 11 1 0 144 78 5 14 260 82 2 6 65 150 82 4120 (dS1 ()) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) dS1_st (by decide) s1_win0,
    gB _ hrow 274 14 2 0 0 128 82 6 18 256 274 89 8 129 231 150 96 1 (dB ()) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) dB_st (by decide) b_win0,
    rKR8o_pk, readoutO _ hrow 89 18 2 5 133 274 8 (by decide) (by decide) (by decide) (by decide) (by decide)]

theorem tailE4_spec (seed : Nat) (hs : seed < 2 ^ 32) :
    tailE4 (pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 * 2 ^ 62 % (2 ^ 256 - 1)) =
      encodeRow (iterRow 4 (initRowFor seed)) := by
  have hR : pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 * 2 ^ 62 % (2 ^ 256 - 1) < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.sub_le _ _)
  have hrow := length_initRowFor seed
  have hTG : sMask 1 0 272 55 &&& (eG4 ()) * (pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 * 2 ^ 62 %
      (2 ^ 256 - 1)) = 2 ^ 55 * pack 17 (fun s => if s < 272 then (cb (initRowFor seed) 0 s).toNat else 0) 280 := by
    rw [sT2_4, eG4_eq, Nat.mul_assoc, land_two_pow_mul, spreadE _ hR, bridgeE seed hs,
      cells_pk _ (initRowFor_lt seed) 272 (by decide), ← Nat.mul_assoc, ← Nat.pow_add]
  unfold tailE4
  dsimp only
  simp only [p_land, p_mul, p_mod, p_lor]
  rw [dJ4_eq, orP1 _ hrow 55 272 4679 4352 (dP14 ()) 272 _ _ (by decide) (by decide) (by decide) dP14_st (by decide)
      (by decide) dP14_m (by decide) (by decide) hTG,
    dP24s_eq, mul_shift 7 55 62 (dP24 ()) _ (by decide),
    gS1N _ hrow 272 2 0 0 144 62 1 5 267 66 1 2 56 29 37 63 (dP24 ()) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) dP24_st (by decide) p2_win,
    gB _ hrow 272 5 1 0 0 128 66 2 13 256 269 73 4 129 487 150 96 1 (dBu ()) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) dBu_st (by decide) b_win25,
    rKR4o_pk, rTR4_eq, readoutOx _ hrow 73 13 1 1 234 269 4 5106 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]

theorem coreE_split (t n : Nat) (hn : Nat.shiftRight n 32 = t) :
    Nat.land n 0xffffffff < 2 ^ 32 ∧ n = t * 2 ^ 32 + Nat.land n 0xffffffff := by
  refine ⟨Nat.and_lt_two_pow _ (by decide), ?_⟩
  rw [← hn, p_shr, p_land, Nat.shiftRight_eq_div_pow, show (0xffffffff : Nat) = 2 ^ 32 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.div_add_mod' n (2 ^ 32)).symm

theorem coreE8_spec (n : Nat) (hn : Nat.shiftRight n 32 = 8) :
    coreE8 n = encodeRow (iterRow 8 (initRowFor (Nat.land n 0xffffffff))) := by
  have ⟨hs, hnd⟩ := coreE_split 8 n hn
  unfold coreE8
  rw [genE_eq 8 n _ _ (by decide) hs hnd eCt8_pk]
  exact tailE8_spec _ hs

theorem coreE4_spec (n : Nat) (hn : Nat.shiftRight n 32 = 4) :
    coreE4 n = encodeRow (iterRow 4 (initRowFor (Nat.land n 0xffffffff))) := by
  have ⟨hs, hnd⟩ := coreE_split 4 n hn
  unfold coreE4
  rw [genE_eq 4 n _ _ (by decide) hs hnd eCt4_pk]
  exact tailE4_spec _ hs


/-! ## Zero-low generator (r11 CS-O, E3): every closed generator operand scaled by `2^64`

All generator results then have a zero low limb. Scaling rotates the gathered row by 64, which the lane map
absorbs (lane `l` holds the cell of lane `(l + 64) mod 256` of the unscaled map), so the gathered row is unchanged
and every later proof is reused. -/

/-- 2^64-scaled zero-low generator literals (r11 CS-O, E3). -/
def yCt8 (_ : Unit) : Nat := 0x80287f9a3c080000400cada58ae9c00020028dbefbe7c000100945cd34bd50000803b0a1a7fb600004015f2e5acc0c0002007305f0cd340001001b3a5a1a3100007ffe78dde6e40000401f3825ce97c000200bd2ff1dbec000100404f5aa18d00008011035e2a9200004000ef87822ec0002010759f2eaa400010065645b28e9000080238dde6e400000400a34c7a405c000200151500875c0001008a795bb04500008036185eb1ee000040137a07c5dcc0002005f3f0196140001001156e27ea100008048a2def59c0000401cbf47e7b3c000200a96902a4cc000100366be305fd0000800c11a25cca00003ffe76a99b4ac000200f39303b3840001005b80e38d590000801e9c22a07800004007bbe9bd21c000200014e11503c0001008095e414b50000803126a2e426000040110129def8c0002004b78125ef400010007736ae31100008043b12327d40000401a466a00cfc00020095a2136dac0001002c886b6a6d000080071fe68f02000040238baa22a6c000200dfcc147c64000100519d6bf1c900008019aa66d2b000004005430bd63dc00020129f6158b1c00010076b26c79250000802c34e7165e0000400e884bf814c00020037b12327d40000fffd8ff347810000803ebf675a0c00004017cd8c19ebc00020081db24368c00010022a4f3cedd000080022e2ac13a0000402112cc3bc2c000200cc0525454400010047b9f4563900008014b8ab04e800004002ca2def59c000201162f2653fc0001006ccef4dd9500008027432b48960000400c0f6e1130c00020023ea33f0b400010091e3f564f100008039cdab8c440000401554ae3307c0002006e1434ff6c00010018c17c334d00007ffd3c6ef3720000401e99ee54dec000200b83e360e240001003dd67cbaa90000800fc6ef37200000400051500875c0002010268371cdc00010062eb7d420500008022516f7ace0000400996902a4cc000200102344b99400010088007dc96100008034dbefbe7c00004012dbd04c23c0002005a4d45c84c0001000ede0497bd000080476670022a0000401c21106dfac000200a47746d70400010033f3051f190000800ad53369580000402566508fd1c000200eea147e5bc000100590805a6750000801d5fb3ad06000040071db24368c0001fffc5c5582740001007e1d062dd10000802fea33f0b40000401062f2653fc000200468656912c00010004fa8cfc2d0000804274b4346200004019a8328716c00020090b0579fe40001002a0f8d838900008005e3779b9000004022ed72a8edc000200dada58ae9c0001004f248e0ae5000080186df7df3e00004004a4d45c84c000201250459bd5400010074398e92410000802af87822ec0000400dea147e5bc00020032bf675a0c0000fffb1715609d0000803d82f8669a000040172f54a032c0002007ce96868c4000100202c15e7f900008000f1bbcdc8000040207494c209c000200c71369777c0001004541166f55000080137c3c1176000040022bf675a0c000201113d6a86340001006a5616f6b10000802606bc55240000400b71369777c0002001ef87822ec0001008f6b177e0d00008038913c98d200004014b676b94ec00020069227931a400010016489e4c690000804b1bbcdc800000401dfbb6db25c000200b34c7a405c0001003b5d9ed3c50000800e8a8043ae00003fffb3188ebcc000200fd767b4f1400010060729f5b21000080211500875c00004008f858b093c0002000b3188ebcc00010085879fe27d000080339f80cb0a000040123d98d26ac000200555b89fa840001000c6526b0d9000080462a010eb80000401b82d8f441c0002009f858b093c000100317a2738350000800998c475e600004024c8191618c000200e9af8c17f4000100568f27bf910000801c2344b994000040067f7ac9afc0001fff76a99b4ac0001007ba42846ed0000802eadc4fd420000400fc4baeb86c00020041949ac3640001000281af154900008041384540f00000401909fb0d5dc0002008bbe9bd21c0001002796af9ca500008004a708a81e000040224f3b2f34c000200d5e89ce0d40001004cabb02401000080173188ebcc00004004069ce2cbc00020120129def8c00010071c0b0ab5d00008029bc092f7a0000400d4bdd04a2c0002002dcdab8c4400000000000000020000803c4689732800004016911d2679c00020077f7ac9afc0001001db338011500007fffb54cda560000401fd65d4850c000200c221ada9b400010042c8388871000080123fcd1e04000040018dbefbe7c0002010c4baeb86c00010067dd390fcd00008024ca4d61b20000400ad2ff1dbec0002001a06bc55240001008cf23997290000803754cda56000004014183f3f95c0002006430bd63dc00010013cfc0658500008049df4de90e0000401d5d7f616cc000200ae5abe729400010038e4c0ece10000800d4e11503c00003fff14e11503c000200f884bf814c0001005df9c1743d0000801fd89193ea000040085a2136dac000200063fcd1e04000100830ec1fb99000080326311d798000040119f6158b1c0002005069ce2cbc00010009ec48c9f500008044ed921b460000401ae4a17a88c0002009a93cf3b740001002f01495151000080085c5582740000402429e19c5fc000200e4bdd04a2c000100541649d8ad0000801ae6d5c62200004005e1434ff6c0001fff278dde6e4000100792b4a60090000802d715609d00000400f268371cdc0002003ca2def59c0001000008d12e650000803ffbd64d7e000040186bc393a4c00020086cce00454000100251dd1b5c1000080036a99b4ac00004021b103b57bc000200d0f6e1130c0001004a32d23d1d00008015f519f85a0000400368656912c0002011b20e221c40001006f47d2c4790000000000000000
def yCt4 (_ : Unit) : Nat := 0x802a7f9a3c080000400dada58ae9c00020030dbefbe7c000100985cd34bd50000803d0a1a7fb600004016f2e5acc0c0002007b05f0cd340001001f3a5a1a310000800078dde6e4000040203825ce97c000200c52ff1dbec000100444f5aa18d00008013035e2a9200004001ef87822ec0002010f59f2eaa400010069645b28e9000080258dde6e400000400b34c7a405c0002001d1500875c0001008e795bb04500008038185eb1ee000040147a07c5dcc000200673f0196140001001556e27ea10000804aa2def59c0000401dbf47e7b3c000200b16902a4cc0001003a6be305fd0000800e11a25cca00003fff76a99b4ac000200fb9303b3840001005f80e38d59000080209c22a07800004008bbe9bd21c000200094e11503c0001008495e414b50000803326a2e426000040120129def8c0002005378125ef40001000b736ae31100008045b12327d40000401b466a00cfc0002009da2136dac00010030886b6a6d000080091fe68f02000040248baa22a6c000200e7cc147c64000100559d6bf1c90000801baa66d2b000004006430bd63dc00020131f6158b1c0001007ab26c79250000802e34e7165e0000400f884bf814c0002003fb12327d4000100018ff3478100008040bf675a0c00004018cd8c19ebc00020089db24368c00010026a4f3cedd000080042e2ac13a0000402212cc3bc2c000200d4052545440001004bb9f4563900008016b8ab04e800004003ca2def59c0002011e2f2653fc00010070cef4dd9500008029432b48960000400d0f6e1130c0002002bea33f0b400010095e3f564f10000803bcdab8c440000401654ae3307c000200761434ff6c0001001cc17c334d00007fff3c6ef3720000401f99ee54dec000200c03e360e2400010041d67cbaa900008011c6ef37200000400151500875c0002010a68371cdc00010066eb7d420500008024516f7ace0000400a96902a4cc000200182344b9940001008c007dc96100008036dbefbe7c00004013dbd04c23c000200624d45c84c00010012de0497bd000080496670022a0000401d21106dfac000200ac7746d70400010037f3051f190000800cd53369580000402666508fd1c000200f6a147e5bc0001005d0805a6750000801f5fb3ad06000040081db24368c000200045c558274000100821d062dd100008031ea33f0b40000401162f2653fc0002004e8656912c00010008fa8cfc2d0000804474b434620000401aa8328716c00020098b0579fe40001002e0f8d838900008007e3779b9000004023ed72a8edc000200e2da58ae9c00010053248e0ae50000801a6df7df3e00004005a4d45c84c0002012d0459bd5400010078398e92410000802cf87822ec0000400eea147e5bc0002003abf675a0c0000ffff1715609d0000803f82f8669a000040182f54a032c00020084e96868c4000100242c15e7f900008002f1bbcdc8000040217494c209c000200cf1369777c0001004941166f55000080157c3c1176000040032bf675a0c000201193d6a86340001006e5616f6b10000802806bc55240000400c71369777c00020026f87822ec000100936b177e0d0000803a913c98d200004015b676b94ec00020071227931a40001001a489e4c690000804d1bbcdc800000401efbb6db25c000200bb4c7a405c0001003f5d9ed3c5000080108a8043ae00004000b3188ebcc00020105767b4f1400010064729f5b21000080231500875c00004009f858b093c000200133188ebcc00010089879fe27d000080359f80cb0a000040133d98d26ac0002005d5b89fa84000100106526b0d9000080482a010eb80000401c82d8f441c000200a7858b093c000100357a2738350000800b98c475e600004025c8191618c000200f1af8c17f40001005a8f27bf910000801e2344b994000040077f7ac9afc0001ffff6a99b4ac0001007fa42846ed00008030adc4fd4200004010c4baeb86c00020049949ac3640001000681af154900008043384540f00000401a09fb0d5dc00020093be9bd21c0001002b96af9ca500008006a708a81e000040234f3b2f34c000200dde89ce0d400010050abb02401000080193188ebcc00004005069ce2cbc00020128129def8c00010075c0b0ab5d0000802bbc092f7a0000400e4bdd04a2c00020035cdab8c4400000000000000020000803e4689732800004017911d2679c0002007ff7ac9afc00010021b338011500008001b54cda5600004020d65d4850c000200ca21ada9b400010046c8388871000080143fcd1e04000040028dbefbe7c000201144baeb86c0001006bdd390fcd00008026ca4d61b20000400bd2ff1dbec0002002206bc552400010090f23997290000803954cda56000004015183f3f95c0002006c30bd63dc00010017cfc065850000804bdf4de90e0000401e5d7f616cc000200b65abe72940001003ce4c0ece10000800f4e11503c0000400014e11503c0002010084bf814c00010061f9c1743d00008021d89193ea000040095a2136dac0002000e3fcd1e04000100870ec1fb99000080346311d798000040129f6158b1c0002005869ce2cbc0001000dec48c9f500008046ed921b460000401be4a17a88c000200a293cf3b7400010033014951510000800a5c5582740000402529e19c5fc000200ecbdd04a2c000100581649d8ad0000801ce6d5c62200004006e1434ff6c0001fffa78dde6e40001007d2b4a60090000802f715609d000004010268371cdc00020044a2def59c0001000408d12e6500008041fbd64d7e000040196bc393a4c0002008ecce00454000100291dd1b5c1000080056a99b4ac00004022b103b57bc000200d8f6e1130c0001004e32d23d1d00008017f519f85a0000400468656912c0002012320e221c40001007347d2c4790000000000000000
def yCt2 (_ : Unit) : Nat := 0x804e1bbcdc800000401d02d8f441c00020097be9bd21c00010023b33801150000804cdf4de90e0000401c64a17a88c00020092cce00454000100213a5a1a310000804ba2def59c0000401bc66a00cfc0002008ddb24368c0001001ec17c334d0000804a6670022a0000401b28328716c00020088e96868c40001001c489e4c69000080492a010eb80000401a89fb0d5dc00020083f7ac9afc00010019cfc0658500008047ed921b4600004019ebc393a4c0002007f05f0cd340001001756e27ea100008046b12327d4000040194d8c19ebc0002007a1434ff6c00010014de0497bd0000804574b4346200004018af54a032c00020075227931a4000100126526b0d900008044384540f000004018111d2679c0002007030bd63dc0001000fec48c9f500008042fbd64d7e0000401772e5acc0c0002006b3f0196140001000d736ae31100008041bf675a0c00004016d4ae3307c000200664d45c84c0001000afa8cfc2d0000804082f8669a000040163676b94ec000200615b89fa840001000881af15490000803f4689732800004015983f3f95c0002005c69ce2cbc0001000608d12e650000803e0a1a7fb600004014fa07c5dcc0002005778125ef4000100038ff347810000803ccdab8c44000040145bd04c23c000200528656912c000100011715609d0000803b913c98d200004013bd98d26ac0002004d949ac36400000000000000020000803a54cda560000040131f6158b1c00020048a2def59c0001009a5cd34bd500008039185eb1ee000040128129def8c00020043b12327d400010097e3f564f100008037dbefbe7c00004011e2f2653fc0002003ebf675a0c000100956b177e0d000080369f80cb0a0000401144baeb86c00020039cdab8c4400010092f2399729000080356311d79800004010a68371cdc00020034dbefbe7c00010090795bb0450000803426a2e42600004010084bf814c0002002fea33f0b40001008e007dc96100008032ea33f0b40000400f6a147e5bc0002002af87822ec0001008b879fe27d00008031adc4fd420000400ecbdd04a2c0002002606bc5524000100890ec1fb9900008030715609d00000400e2da58ae9c000200211500875c0001008695e414b50000802f34e7165e0000400d8f6e1130c0002001c2344b994000100841d062dd10000802df87822ec0000400cf1369777c000200173188ebcc00010081a42846ed0000802cbc092f7a0000400c52ff1dbec000200123fcd1e040001007f2b4a60090000802b7f9a3c080000400bb4c7a405c0002000d4e11503c0001007cb26c79250000802a432b48960000400b16902a4cc000200085c5582740001007a398e92410000802906bc55240000400a7858b093c000200036a99b4ac00010077c0b0ab5d00008027ca4d61b200004009da2136dac0001fffe78dde6e40001007547d2c479000080268dde6e40000040093be9bd21c00020135f6158b1c00010072cef4dd9500008025516f7ace000040089db24368c000201310459bd54000100705616f6b1000080241500875c00004007ff7ac9afc0002012c129def8c0001006ddd390fcd00008022d89193ea0000400761434ff6c0002012720e221c40001006b645b28e9000080219c22a07800004006c30bd63dc000201222f2653fc00010068eb7d4205000080205fb3ad060000400624d45c84c0002011d3d6a863400010066729f5b210000801f2344b99400004005869ce2cbc000201184baeb86c00010063f9c1743d0000801de6d5c62200004004e8656912c0002011359f2eaa40001006180e38d590000801caa66d2b0000040044a2def59c0002010e68371cdc0001005f0805a6750000801b6df7df3e00004003abf675a0c00020109767b4f140001005c8f27bf910000801a3188ebcc000040030dbefbe7c0002010484bf814c0001005a1649d8ad00008018f519f85a000040026f87822ec000200ff9303b384000100579d6bf1c900008017b8ab04e800004001d1500875c000200faa147e5bc00010055248e0ae5000080167c3c11760000400133188ebcc000200f5af8c17f400010052abb02401000080153fcd1e040000400094e11503c000200f0bdd04a2c0001005032d23d1d00008014035e2a9200003ffff6a99b4ac000200ebcc147c640001004db9f4563900008012c6ef372000004026e6508fd1c000200e6da58ae9c0001004b41166f55000080118a8043ae0000402648191618c000200e1e89ce0d400010048c8388871000080104e11503c00004025a9e19c5fc000200dcf6e1130c000100464f5aa18d0000800f11a25cca000040250baa22a6c000200d80525454400010043d67cbaa90000800dd5336958000040246d72a8edc000200d31369777c000100415d9ed3c50000800c98c475e600004023cf3b2f34c000200ce21ada9b40001003ee4c0ece10000800b5c558274000040233103b57bc000200c92ff1dbec0001003c6be305fd0000800a1fe68f020000402292cc3bc2c000200c43e360e2400010039f3051f1900008008e3779b9000004021f494c209c000200bf4c7a405c000100377a27383500008007a708a81e00004021565d4850c000200ba5abe72940001003501495151000080066a99b4ac00004020b825ce97c000200b56902a4cc00010032886b6a6d000080052e2ac13a0000402019ee54dec000200b07746d704000100300f8d838900008003f1bbcdc80000401f7bb6db25c000200ab858b093c0001002d96af9ca500008002b54cda560000401edd7f616cc000200a693cf3b740001002b1dd1b5c10000800178dde6e40000401e3f47e7b3c000200a1a2136dac00010028a4f3cedd000080003c6ef3720000401da1106dfac0002009cb0579fe4000100262c15e7f90000000000000000
def yGmE (_ : Unit) : Nat := 0x80000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000000000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000
def yGm2 (_ : Unit) : Nat := 0x80000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000000000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000
def yVmE (_ : Unit) : Nat := 0x200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000000000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000000000000000000000
def yVm2 (_ : Unit) : Nat := 0x200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000000000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000000000000000000000
def yMa (_ : Unit) : Nat := 0x7fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff00000000000000000000
def yMu (_ : Unit) : Nat := 0x3fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000000000000000000000

def laneG (f : Nat → Nat) (L0 seed l : Nat) : Nat := if l = L0 then 2 else xL seed (f l)

theorem gathG (f : Nat → Nat) (L0 L1 j0 seed : Nat)
    (hf : ∀ l < 256, (l = L0 ↔ f l = 0) ∧ (l = L1 ↔ f l = 1)) (hj0 : j0 < 256) (hj1 : f (193 * j0 % 256) = 1) :
    pack 65 (fun l => if l = L1 then 0 else rbF (laneG f L0 seed l)) 256 % (2 ^ 256 - 1) =
      pack 1 (fun j => gR seed (f (193 * j % 256))) 256 := by
  have hlt : pack 1 (fun j => gR seed (f (193 * j % 256))) 256 < 2 ^ 256 - 1 :=
    pack1_lt_ones _ (fun i _ => gR_lt2 _ _) j0 hj0 (by simp only [hj1]; simp [gR])
  have hc : pack 1 (fun j => (fun l => if l = L1 then 0 else rbF (laneG f L0 seed l)) (193 * j % 256)) 256 =
      pack 1 (fun j => gR seed (f (193 * j % 256))) 256 := by
    apply pack_congr; intro j _
    dsimp only
    have hl : 193 * j % 256 < 256 := Nat.mod_lt _ (by decide)
    generalize 193 * j % 256 = l at hl ⊢
    have hfl := hf l hl
    unfold gR
    by_cases h1 : l = L1
    · rw [ite_eq_left h1, ite_eq_right (by rw [hfl.2.mp h1]; decide), ite_eq_left (hfl.2.mp h1)]
    · by_cases h0 : l = L0
      · have e0 : f l = 0 := hfl.1.mp h0
        rw [ite_eq_right h1, ite_eq_left e0]
        unfold laneG; rw [ite_eq_left h0, rbF_two]
      · have e0 : f l ≠ 0 := fun h => h0 (hfl.1.mpr h)
        have e1 : f l ≠ 1 := fun h => h1 (hfl.2.mpr h)
        rw [ite_eq_right h1, ite_eq_right e0, ite_eq_right e1]
        unfold laneG
        rw [ite_eq_right h0, rbF_xL]
  rw [pack_mod_rep, psum_perm, hc, Nat.mod_eq_of_lt hlt]


theorem xor_two_pow_mul (s a b : Nat) : 2 ^ s * a ^^^ 2 ^ s * b = 2 ^ s * (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_mul]
  cases decide (j ≥ s) <;> simp

theorem mm (a b n : Nat) : a % n * b % n = a * b % n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

set_option simprocs false in
/-- Scaling every closed operand by `2^64` rotates the gathered row by 64. -/
theorem genE_scale (Ct Gm Ma Mu Vm n : Nat) :
    genE (2 ^ 64 * Ct) (2 ^ 64 * Gm) (2 ^ 64 * Ma) (2 ^ 64 * Mu) (2 ^ 64 * Vm) n =
      genE Ct Gm Ma Mu Vm n * 2 ^ 64 % (2 ^ 256 - 1) := by
  unfold genE
  dsimp only
  simp only [shl_one, p_add, p_mul, p_sub, p_mod, p_land, p_xor]
  rw [Nat.mul_assoc (2 ^ 64) Gm n, ← Nat.mul_add]
  generalize Ct + Gm * n = X
  rw [Nat.mul_left_comm 65536 (2 ^ 64) X, xor_two_pow_mul, land_two_pow_mul]
  generalize Ma &&& (X ^^^ 65536 * X) = A
  rw [Nat.mul_left_comm 0x7feb352d (2 ^ 64) A, land_two_pow_mul]
  generalize Ma &&& 0x7feb352d * A = Y
  rw [Nat.mul_left_comm 32768 (2 ^ 64) Y, xor_two_pow_mul, land_two_pow_mul]
  generalize Mu &&& (Y ^^^ 32768 * Y) = U
  rw [Nat.mul_left_comm 0x846ca68b (2 ^ 64) U, land_two_pow_mul]
  generalize Vm &&& 0x846ca68b * U = V
  rw [mm, Nat.mul_comm V]

theorem rot64_mod (r : Nat) (hr : r < 2 ^ 256 - 1) :
    r * 2 ^ 64 % (2 ^ 256 - 1) = 2 ^ 64 * (r % 2 ^ 192) + r / 2 ^ 192 := by
  have hd := Nat.div_add_mod r (2 ^ 192)
  have hm := Nat.mod_lt r (show 2 ^ 192 > 0 from Nat.two_pow_pos _)
  generalize r / 2 ^ 192 = q at hd ⊢
  generalize r % 2 ^ 192 = m at hd hm ⊢
  subst hd
  have e : (2 ^ 192 * q + m) * 2 ^ 64 = (2 ^ 64 * m + q) + q * (2 ^ 256 - 1) := by
    rw [Nat.add_mul, Nat.mul_comm (2 ^ 192) q, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm m,
      Nat.mul_sub, Nat.mul_one]
    have : q ≤ q * 2 ^ 256 := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  have hq : q < 2 ^ 64 := by
    have : 2 ^ 192 * q < 2 ^ 192 * 2 ^ 64 := by
      rw [← Nat.pow_add]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
  have h1 : m ≤ 2 ^ 192 - 1 := by omega
  have h2 : q ≤ 2 ^ 64 - 1 := by omega
  have h3 : 2 ^ 64 * m ≤ 2 ^ 64 * (2 ^ 192 - 1) := Nat.mul_le_mul_left _ h1
  have h4 : (2 : Nat) ^ 64 * (2 ^ 192 - 1) = 2 ^ 256 - 2 ^ 64 := by decide
  by_cases hmax : m = 2 ^ 192 - 1
  · subst hmax
    have : q ≠ 2 ^ 64 - 1 := by
      intro hq'; subst hq'; exact absurd hr (by decide)
    omega
  · have h5 : 2 ^ 64 * m < 2 ^ 64 * (2 ^ 192 - 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    omega

theorem rot64_bit (r j : Nat) (hr' : r < 2 ^ 256) (hj : j < 256) :
    (2 ^ 64 * (r % 2 ^ 192) + r / 2 ^ 192).testBit j = r.testBit ((j + 192) % 256) := by
  have hr : r / 2 ^ 192 < 2 ^ 64 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    rw [← Nat.pow_add]; exact hr'
  rw [Nat.testBit_two_pow_mul_add _ hr]
  by_cases h : j < 64
  · rw [ite_eq_left h, Nat.testBit_div_two_pow, show (j + 192) % 256 = j + 192 by omega]
  · rw [ite_eq_right h, Nat.testBit_mod_two_pow, show (j + 192) % 256 = j - 64 by omega]
    simp; omega

theorem rotQ (f g : Nat → Nat) (seed : Nat)
    (hfg : ∀ j < 256, g (193 * j % 256) = f (193 * ((j + 192) % 256) % 256))
    (hP : pack 1 (fun j => gR seed (f (193 * j % 256))) 256 < 2 ^ 256 - 1) :
    pack 1 (fun j => gR seed (f (193 * j % 256))) 256 * 2 ^ 64 % (2 ^ 256 - 1) =
      pack 1 (fun j => gR seed (g (193 * j % 256))) 256 := by
  have hg1 : ∀ i < 256, gR seed (f (193 * i % 256)) < 2 ^ 1 := fun i _ => gR_lt2 _ _
  have hg2 : ∀ i < 256, gR seed (g (193 * i % 256)) < 2 ^ 1 := fun i _ => gR_lt2 _ _
  have hlt : pack 1 (fun j => gR seed (f (193 * j % 256))) 256 * 2 ^ 64 % (2 ^ 256 - 1) < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.sub_le _ _)
  have hQ : pack 1 (fun j => gR seed (g (193 * j % 256))) 256 < 2 ^ (1 * 256) := pack_lt 1 _ 256 hg2
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < 256
  · rw [rot64_mod _ hP, rot64_bit _ _ (Nat.lt_of_lt_of_le hP (Nat.sub_le _ _)) hj,
      testBit_pack 1 (by decide) _ 256 hg1, testBit_pack 1 (by decide) _ 256 hg2]
    simp only [Nat.div_one, Nat.mod_one]
    rw [hfg j hj, decide_eq_true (Nat.mod_lt _ (by decide) : (j + 192) % 256 < 256), decide_eq_true hj]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hQ (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem genF_eq (f : Nat → Nat) (L0 L1 j0 t n seed Ct Gm Ma Mu Vm : Nat) (ht : t ≤ 31) (hs : seed < 2 ^ 32)
    (hn : n = t * 2 ^ 32 + seed)
    (hCt : Ct = pack 65 (fun l => if l = L0 then 2 else xL 0 (f l) + (2 ^ 48 - t * 2 ^ 32)) 256)
    (hGm : Gm = pack 65 (fun l => if l = L0 then 0 else 1) 256)
    (hMa : Ma = 2 ^ 16 * pack 65 (fun _ => 2 ^ 32 - 1) 256)
    (hMu : Mu = 2 ^ 31 * pack 65 (fun _ => 2 ^ 32 - 1) 256)
    (hVm : Vm = 2 ^ 31 * (0x80000000 * pack 65 (fun l => if l = L1 then 0 else 1) 256))
    (hf : ∀ l < 256, (l = L0 ↔ f l = 0) ∧ (l = L1 ↔ f l = 1)) (hj0 : j0 < 256) (hj1 : f (193 * j0 % 256) = 1)
    (hflt : ∀ l < 256, f l < 256) :
    genE Ct Gm Ma Mu Vm n = pack 1 (fun j => gR seed (f (193 * j % 256))) 256 * 2 ^ 62 % (2 ^ 256 - 1) := by
  have hd : (1 : Nat) ≤ 65 := by decide
  have h32 : (2 : Nat) ^ 32 - 1 < 2 ^ 65 := by decide
  have hle : t * 2 ^ 32 ≤ 2 ^ 48 :=
    Nat.le_trans (Nat.mul_le_mul_right _ ht) (by decide)
  have hXN : Ct + Gm * n = pack 65 (laneG f L0 (seed + 2 ^ 48)) 256 := by
    rw [hCt, hGm, pack_mul, pack_add]
    apply pack_congr; intro i _
    unfold laneG xL
    by_cases h : i = L0
    · simp [h]
    · simp only [ite_eq_right h]
      subst hn
      omega
  have hxb : ∀ i < 256, laneG f L0 (seed + 2 ^ 48) i < 2 ^ 65 := by
    intro i hi
    unfold laneG
    split
    · decide
    · rw [xL_add48]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (xL_lt seed _ hs (hflt i hi)) _) (by decide)
  have hA : pack 65 (fun _ => 2 ^ 32 - 1) 256 &&& (pack 65 (laneG f L0 (seed + 2 ^ 48)) 256 ^^^
      (pack 65 (laneG f L0 (seed + 2 ^ 48)) 256 >>> 16)) = pack 65 (fun l => aF (laneG f L0 seed l)) 256 := by
    rw [Nat.and_comm, pack_xorshr_mask 65 hd 256 _ hxb 16 32 (by decide) (by decide)]
    apply pack_congr; intro i _
    show aF (laneG f L0 (seed + 2 ^ 48) i) = aF (laneG f L0 seed i)
    unfold laneG
    split
    · rfl
    · rw [xL_add48, aF_add48]
  have hY : pack 65 (fun _ => 2 ^ 32 - 1) 256 &&& (0x7feb352d * pack 65 (fun l => aF (laneG f L0 seed l)) 256) =
      pack 65 (fun l => yF (laneG f L0 seed l)) 256 := by
    rw [Nat.and_comm, Nat.mul_comm, pack_mul, pack_land 65 hd 256 _ _
      (fun i _ => by
        have : aF (laneG f L0 seed i) < 2 ^ 32 := Nat.and_lt_two_pow _ (by decide)
        omega) (fun _ _ => h32)]
    rfl
  have hyb : ∀ i < 256, yF (laneG f L0 seed i) < 2 ^ 65 := fun i _ =>
    Nat.lt_of_lt_of_le (Nat.and_lt_two_pow _ (show 2 ^ 32 - 1 < 2 ^ 32 by decide)) (by decide)
  have hU : pack 65 (fun _ => 2 ^ 32 - 1) 256 &&& (pack 65 (fun l => yF (laneG f L0 seed l)) 256 ^^^
      (pack 65 (fun l => yF (laneG f L0 seed l)) 256 >>> 15)) = pack 65 (fun l => uF (laneG f L0 seed l)) 256 := by
    rw [Nat.and_comm]
    exact pack_xorshr_mask 65 hd 256 _ hyb 15 32 (by decide) (by decide)
  have hV : (0x80000000 * pack 65 (fun i => if i = L1 then 0 else 1) 256) &&&
      (0x846ca68b * pack 65 (fun l => uF (laneG f L0 seed l)) 256) =
      pack 65 (fun l => if l = L1 then 0 else rbF (laneG f L0 seed l)) 256 * 2 ^ 31 := by
    rw [Nat.and_comm, Nat.mul_comm 0x846ca68b, Nat.mul_comm 0x80000000, pack_mul, pack_mul,
      pack_land 65 hd 256 _ _ (fun i _ => by have := uF_lt (laneG f L0 seed i); omega)
        (fun i _ => by split <;> decide), pack_mul]
    apply pack_congr; intro i _
    rw [show (0x80000000 : Nat) = 2 ^ 31 by decide]
    unfold rbF
    by_cases h : i = L1
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right h, Nat.one_mul, and_pow_eq]
      split <;> simp
  have hmodL : 2 ^ 31 * (pack 65 (fun l => if l = L1 then 0 else rbF (laneG f L0 seed l)) 256 * 2 ^ 31) % (2 ^ 256 - 1) =
      pack 1 (fun j => gR seed (f (193 * j % 256))) 256 * 2 ^ 62 % (2 ^ 256 - 1) := by
    have e : 2 ^ 31 * (pack 65 (fun l => if l = L1 then 0 else rbF (laneG f L0 seed l)) 256 * 2 ^ 31) =
        pack 65 (fun l => if l = L1 then 0 else rbF (laneG f L0 seed l)) 256 * 2 ^ 62 := by
      rw [show (2 : Nat) ^ 62 = 2 ^ 31 * 2 ^ 31 by decide, Nat.mul_left_comm]
    rw [e, Nat.mul_mod, gathG f L0 L1 j0 seed hf hj0 hj1, Nat.mul_mod (pack 1 _ 256), Nat.mod_mod]
  unfold genE
  dsimp only
  simp only [shl_one, p_add, p_mul, p_sub, p_mod, p_land, p_xor]
  rw [hXN, hMa, hMu, hVm, show (65536 : Nat) = 2 ^ 16 by decide, xs1, hA,
    Nat.mul_left_comm 0x7feb352d (2 ^ 16), land_two_pow_mul, hY,
    show (32768 : Nat) = 2 ^ 15 by decide, xs3 16 15 31 _ _ rfl, hU,
    Nat.mul_left_comm 0x846ca68b (2 ^ 31), land_two_pow_mul, hV, hmodL]

def fE64 (l : Nat) : Nat := eCell ((l + 64) % 256)
def fS64 (l : Nat) : Nat := sig ((l + 64) % 256)

set_option maxRecDepth 100000 in
theorem fE64_facts : ∀ l < 256, (l = 64 ↔ fE64 l = 0) ∧ (l = 17 ↔ fE64 l = 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem fS64_facts : ∀ l < 256, (l = 192 ↔ fS64 l = 0) ∧ (l = 129 ↔ fS64 l = 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem fE64_rot : ∀ j < 256, eCell (193 * j % 256) = fE64 (193 * ((j + 192) % 256) % 256) := by decide +kernel
set_option maxRecDepth 100000 in
theorem fS64_rot : ∀ j < 256, sig (193 * j % 256) = fS64 (193 * ((j + 192) % 256) % 256) := by decide +kernel

set_option maxRecDepth 100000 in
theorem yMa_pk : (yMa ()) = 2 ^ 64 * (2 ^ 16 * pack 65 (fun _ => 2 ^ 32 - 1) 256) := by decide +kernel
set_option maxRecDepth 100000 in
theorem yMu_pk : (yMu ()) = 2 ^ 64 * (2 ^ 31 * pack 65 (fun _ => 2 ^ 32 - 1) 256) := by decide +kernel
set_option maxRecDepth 100000 in
theorem yGmE_pk : (yGmE ()) = 2 ^ 64 * pack 65 (fun l => if l = 64 then 0 else 1) 256 := by decide +kernel
set_option maxRecDepth 100000 in
theorem yGm2_pk : (yGm2 ()) = 2 ^ 64 * pack 65 (fun l => if l = 192 then 0 else 1) 256 := by decide +kernel
set_option maxRecDepth 100000 in
theorem yVmE_pk : (yVmE ()) = 2 ^ 64 * (2 ^ 31 * (0x80000000 * pack 65 (fun l => if l = 17 then 0 else 1) 256)) := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem yVm2_pk : (yVm2 ()) = 2 ^ 64 * (2 ^ 31 * (0x80000000 * pack 65 (fun l => if l = 129 then 0 else 1) 256)) := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem yCt8_pk : (yCt8 ()) = 2 ^ 64 * pack 65 (fun l => if l = 64 then 2 else xL 0 (fE64 l) + (2 ^ 48 - 8 * 2 ^ 32)) 256 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem yCt4_pk : (yCt4 ()) = 2 ^ 64 * pack 65 (fun l => if l = 64 then 2 else xL 0 (fE64 l) + (2 ^ 48 - 4 * 2 ^ 32)) 256 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem yCt2_pk : (yCt2 ()) = 2 ^ 64 * pack 65 (fun l => if l = 192 then 2 else xL 0 (fS64 l) + (2 ^ 48 - 2 * 2 ^ 32)) 256 := by
  decide +kernel

/-! #### Per-arm generator literals (r18ca s4, unique operands)

Each arm's A, Y, U and V masks carry one garbage bit below `2^64` (A at 60, 61, 62; Y at 56, 57, 58; U at 50, 51, 52;
V at 44, 45, 46 for `t = 2, 4, 8`) and `t = 4` multiplies by `yGmE + 1`. Every generator operand is 0 below bit 64
(the `t = 4` A operand below bit 52 only), so the result is the shared-literal generator (`genU_eq`). -/

theorem lz_tb (x i : Nat) (hx : x % 2 ^ 64 = 0) (hi : i < 64) : x.testBit i = false := by
  have e := Nat.testBit_mod_two_pow x 64 i
  rw [hx, Nat.zero_testBit] at e
  simp only [hi, decide_true, Bool.true_and] at e
  exact e.symm

theorem lz_of_tb (x : Nat) (h : ∀ i, i < 64 → x.testBit i = false) : x % 2 ^ 64 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hi : i < 64
  · simp [hi, h i hi]
  · simp [hi]

theorem lz_and (a b : Nat) (h : a % 2 ^ 64 = 0) : (a &&& b) % 2 ^ 64 = 0 :=
  lz_of_tb _ (fun i hi => by rw [Nat.testBit_and, lz_tb a i h hi, Bool.false_and])

theorem lz_xor (a b : Nat) (ha : a % 2 ^ 64 = 0) (hb : b % 2 ^ 64 = 0) : (a ^^^ b) % 2 ^ 64 = 0 :=
  lz_of_tb _ (fun i hi => by rw [Nat.testBit_xor, lz_tb a i ha hi, lz_tb b i hb hi]; rfl)

theorem lz_mul (c a : Nat) (h : a % 2 ^ 64 = 0) : (c * a) % 2 ^ 64 = 0 := by
  rw [Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]

theorem lz_pow (a : Nat) : (2 ^ 64 * a) % 2 ^ 64 = 0 := Nat.mul_mod_right _ _

/-- Adding a value below `2^64` to a multiple of `2^64`. -/
theorem tb_lz_add (x r j : Nat) (hx : x % 2 ^ 64 = 0) (hr : r < 2 ^ 64) :
    (x + r).testBit j = if j < 64 then r.testBit j else x.testBit j := by
  have e : x = 2 ^ 64 * (x / 2 ^ 64) := by have := Nat.div_add_mod x (2 ^ 64); omega
  rw [e, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul]
  by_cases h : j < 64
  · simp [h]
  · simp [h, show 64 ≤ j by omega]

/-- A mask bit below `2^64` is inert against an operand with a zero low limb. -/
theorem land_garb (M x i : Nat) (hM : M % 2 ^ 64 = 0) (hx : x % 2 ^ 64 = 0) (hi : i < 64) :
    (M + 2 ^ i) &&& x = M &&& x := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_and, tb_lz_add _ _ j hM (Nat.pow_lt_pow_right (by decide) hi)]
  by_cases hj : j < 64
  · simp [hj, lz_tb x j hx hj]
  · simp [hj]

/-- The `t = 4` A step: the multiplier `Gm + e` adds `e n` below bit 36, so the xor-shift operand gains garbage
below bit 52 only, which the mask bit `ia` (52 to 63) never meets. -/
theorem land_gA (Ct Gm Ma e n ia : Nat) (hCt : Ct % 2 ^ 64 = 0) (hGm : Gm % 2 ^ 64 = 0) (hMa : Ma % 2 ^ 64 = 0)
    (hen : e * n < 2 ^ 36) (hia : 52 ≤ ia) (hia' : ia < 64) :
    (Ma + 2 ^ ia) &&& ((Ct + (Gm + e) * n) ^^^ 65536 * (Ct + (Gm + e) * n)) =
      Ma &&& ((Ct + Gm * n) ^^^ 65536 * (Ct + Gm * n)) := by
  have h36 : (2 : Nat) ^ 36 = 68719476736 := by decide
  have h52 : (2 : Nat) ^ 52 = 4503599627370496 := by decide
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hX : (Ct + Gm * n) % 2 ^ 64 = 0 := by
    rw [Nat.add_mod, hCt, Nat.mul_mod, hGm]; simp
  have hX16 : (65536 * (Ct + Gm * n)) % 2 ^ 64 = 0 := lz_mul _ _ hX
  have hr : e * n < 2 ^ 64 := by omega
  have hr16 : 65536 * (e * n) < 2 ^ 64 := by omega
  have hr16' : 65536 * (e * n) < 2 ^ 52 := by omega
  have eX : Ct + (Gm + e) * n = (Ct + Gm * n) + e * n := by rw [Nat.add_mul, Nat.add_assoc]
  apply Nat.eq_of_testBit_eq; intro j
  rw [eX, Nat.mul_add 65536 (Ct + Gm * n) (e * n), Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_xor, tb_lz_add _ _ j hMa (Nat.pow_lt_pow_right (by decide) hia'),
    tb_lz_add _ _ j hX hr, tb_lz_add _ _ j hX16 hr16]
  by_cases hj : j < 64
  · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj, lz_tb Ma j hMa hj, Bool.false_and, Nat.testBit_two_pow]
    by_cases hji : ia = j
    · subst hji
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr16' (Nat.pow_le_pow_right (by decide) hia)),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide))
          hr16') (Nat.pow_le_pow_right (by decide) hia))]
      simp
    · simp [hji]
  · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj]

theorem genU_eq (Ct0 Gm0 Ma0 Mu0 Vm0 e ia iy iu iv n Ct Gm Gm' Ma Mu Vm MaA MaY Mu' Vm' : Nat)
    (hCt : Ct = 2 ^ 64 * Ct0) (hGm : Gm = 2 ^ 64 * Gm0) (hMa : Ma = 2 ^ 64 * Ma0) (hMu : Mu = 2 ^ 64 * Mu0)
    (hVm : Vm = 2 ^ 64 * Vm0) (hGm' : Gm' = Gm + e) (hMaA : MaA = Ma + 2 ^ ia) (hMaY : MaY = Ma + 2 ^ iy)
    (hMu' : Mu' = Mu + 2 ^ iu) (hVm' : Vm' = Vm + 2 ^ iv)
    (hen : e * n < 2 ^ 36) (hia : 52 ≤ ia) (hia' : ia < 64) (hiy : iy < 64) (hiu : iu < 64) (hiv : iv < 64) :
    genU Ct Gm' MaA MaY Mu' Vm' n = genE Ct Gm Ma Mu Vm n := by
  have lCt : Ct % 2 ^ 64 = 0 := by rw [hCt]; exact lz_pow _
  have lGm : Gm % 2 ^ 64 = 0 := by rw [hGm]; exact lz_pow _
  have lMa : Ma % 2 ^ 64 = 0 := by rw [hMa]; exact lz_pow _
  have lMu : Mu % 2 ^ 64 = 0 := by rw [hMu]; exact lz_pow _
  have lVm : Vm % 2 ^ 64 = 0 := by rw [hVm]; exact lz_pow _
  subst hGm' hMaA hMaY hMu' hVm'
  unfold genU genE
  simp only [p_add, p_mul, p_land, p_xor, p_mod, p_sub, p_shl]
  rw [land_gA Ct Gm Ma e n ia lCt lGm lMa hen hia hia']
  have lA := lz_and Ma ((Ct + Gm * n) ^^^ 65536 * (Ct + Gm * n)) lMa
  generalize Ma &&& ((Ct + Gm * n) ^^^ 65536 * (Ct + Gm * n)) = A at lA ⊢
  rw [land_garb Ma _ iy lMa (lz_mul _ _ lA) hiy]
  have lY := lz_and Ma (2146121005 * A) lMa
  generalize Ma &&& 2146121005 * A = Y at lY ⊢
  rw [land_garb Mu _ iu lMu (lz_xor _ _ lY (lz_mul _ _ lY)) hiu]
  have lU := lz_and Mu (Y ^^^ 32768 * Y) lMu
  generalize Mu &&& (Y ^^^ 32768 * Y) = U at lU ⊢
  rw [land_garb Vm _ iv lVm (lz_mul _ _ lU) hiv]

/-- The generator of each arm with its own mask literals equals the shared-literal generator. -/
theorem genU8 (n : Nat) : genU (yCt8 ()) (yGmE ()) (Nat.add (yMa ()) (Nat.shiftLeft 1 62))
    (Nat.add (yMa ()) (Nat.shiftLeft 1 58)) (Nat.add (yMu ()) (Nat.shiftLeft 1 52))
    (Nat.add (yVmE ()) (Nat.shiftLeft 1 46)) n = genE (yCt8 ()) (yGmE ()) (yMa ()) (yMu ()) (yVmE ()) n :=
  genU_eq _ _ _ _ _ 0 62 58 52 46 n _ _ _ _ _ _ _ _ _ _ yCt8_pk yGmE_pk yMa_pk yMu_pk yVmE_pk
    (Nat.add_zero _).symm (by rw [p_add, shl_eq, Nat.mul_one]) (by rw [p_add, shl_eq, Nat.mul_one])
    (by rw [p_add, shl_eq, Nat.mul_one]) (by rw [p_add, shl_eq, Nat.mul_one])
    (by rw [Nat.zero_mul]; decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem genU4 (n : Nat) (hn : n < 2 ^ 36) : genU (yCt4 ()) (Nat.add (yGmE ()) 1) (Nat.add (yMa ()) (Nat.shiftLeft 1 61))
    (Nat.add (yMa ()) (Nat.shiftLeft 1 57)) (Nat.add (yMu ()) (Nat.shiftLeft 1 51))
    (Nat.add (yVmE ()) (Nat.shiftLeft 1 45)) n = genE (yCt4 ()) (yGmE ()) (yMa ()) (yMu ()) (yVmE ()) n :=
  genU_eq _ _ _ _ _ 1 61 57 51 45 n _ _ _ _ _ _ _ _ _ _ yCt4_pk yGmE_pk yMa_pk yMu_pk yVmE_pk
    (p_add _ _) (by rw [p_add, shl_eq, Nat.mul_one]) (by rw [p_add, shl_eq, Nat.mul_one])
    (by rw [p_add, shl_eq, Nat.mul_one]) (by rw [p_add, shl_eq, Nat.mul_one])
    (by rw [Nat.one_mul]; exact hn) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem genU2 (n : Nat) : genU (yCt2 ()) (yGm2 ()) (Nat.add (yMa ()) (Nat.shiftLeft 1 60))
    (Nat.add (yMa ()) (Nat.shiftLeft 1 56)) (Nat.add (yMu ()) (Nat.shiftLeft 1 50))
    (Nat.add (yVm2 ()) (Nat.shiftLeft 1 44)) n = genE (yCt2 ()) (yGm2 ()) (yMa ()) (yMu ()) (yVm2 ()) n :=
  genU_eq _ _ _ _ _ 0 60 56 50 44 n _ _ _ _ _ _ _ _ _ _ yCt2_pk yGm2_pk yMa_pk yMu_pk yVm2_pk
    (Nat.add_zero _).symm (by rw [p_add, shl_eq, Nat.mul_one]) (by rw [p_add, shl_eq, Nat.mul_one])
    (by rw [p_add, shl_eq, Nat.mul_one]) (by rw [p_add, shl_eq, Nat.mul_one])
    (by rw [Nat.zero_mul]; decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Q3 frame stack for `t = 4` and `t = 8` (r20ca b7: p1_F6, f6's bare-digit forms, p1's measured literals)

The generator lanes are permuted (lane `l` computes cell `33 l + 190`), so the gathered row `R'` holds cell
`225 q mod 256` at bit `q`. The frame has 33-bit slots of three 11-bit fields: field `i` (slot `i / 3`) at bit
`b + 11 i`; the OR-spread `J lor (G R')` puts cell `118 + 171 i` at field `i` (base 54). A piece multiplies by the
bare digits at 33-bit pitch (times `2^k`) and keeps bit `o` of each window, so the field base moves up by `k + o`:
P1 (`7, 5, 69` on complemented cells, `NOT y + 8`), the S1 twin (`31, 21, 13, 24`, next cell and its AND pair), the
image-exact block B (`2, 35, 70, 87, 194`, two steps on one-step images). `t = 8` runs the block twice; the boundary
`L lor Y` (`L` ones below bit 3499 except the cell bits) puts block 2 in complement form again. The read-out takes one
instance per cell from 8 copies at 32-bit spacing and folds mod `2^256 - 1` (R-401 for the all-ones row). -/
def qrep (n w : Nat) : Nat := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul w n)) 1) (Nat.sub (Nat.shiftLeft 1 w) 1)
def qMask (pat lo n b : Nat) : Nat := Nat.shiftLeft (Nat.mul pat (qrep n 33)) (Nat.add b (Nat.mul 33 lo))
def qMul (o k d0 d1 d2 d3 d4 : Nat) : Nat := Nat.shiftLeft (Nat.add d0 (Nat.add (Nat.shiftLeft d1 33)
  (Nat.add (Nat.shiftLeft d2 66) (Nat.add (Nat.shiftLeft d3 99) (Nat.shiftLeft d4 132))))) (Nat.add (Nat.sub 33 o) k)
def qMulB (k d0 d1 d2 d3 d4 : Nat) : Nat := Nat.shiftLeft (Nat.add d0 (Nat.add (Nat.shiftLeft d1 33)
  (Nat.add (Nat.shiftLeft d2 66) (Nat.add (Nat.shiftLeft d3 99) (Nat.shiftLeft d4 132))))) k
def qFld (pat n b : Nat) : Nat := Nat.shiftLeft (Nat.mul pat (qrep n 11)) b
def qCt4 (_ : Unit) : Nat := 0x100000000000000803905b1e88380004017698f480b800020092822cdeaa00010034dbefbe7c000080103b6486d1800040030468973280002012bc7eac9e2000100817eceb418000080368cd4019f800040162d2054998000200889eb5431a0001002fea33f0b40000800dc2869fed80004001c7f9a3c0800020121e4732e520001007c8d12e6500000803413f61abb80004014f0b1612780002007ebb3da78a0001002af87822ec0000800b49a8b909800040008b8ab04e80002011800fb92c2000100779b571888000080319b1833d780004013b4426db5800020074d7c60bfa0001002606bc552400008008d0cad22580003fff4f1bbcdc80002010e1d83f73200010072a99b4ac00000802f223a4cf38000401277d37a4380002006af44e706a000100211500875c0000800657eceb4180004025a08b37aa8000201043a0c5ba20001006db7df7cf80000802ca95c660f800040113b6486d180002006110d6d4da0001001c2344b99400008003df0f045d80004024641c44388000200fa5694c01200010068c623af300000802a307e7f2b8000400ffef5935f8000200572d5f394a000100173188ebcc0000800166311d798000402327ad50c68000200f0731d248200010063d467e16800008027b7a098478000400ec2869fed80002004d49e79dba000100123fcd1e0400007ffeed53369580004021eb3e5d548000200e68fa588f20001005ee2ac13a0000080253ec2b1638000400d8617ac7b8000200436670022a0001000d4e11503c0000804b90322c3180004020aecf69e28000200dcac2ded6200010059f0f045d800008022c5e4ca7f8000400c49a8b90980002003982f8669a000100085c558274000080491754454d8000401f726076708000200d2c8b651d200010054ff347810000080204d06e39b8000400b0d39c59780002002f9f80cb0a000100036a99b4ac000080469e765e698000401e35f182fe8000200c8e53eb642000100500d78aa480000801dd428fcb780004009d0cad225800020025bc092f7a0000fffe78dde6e400008044259877858000401cf9828f8c8000200bf01c71ab20001004b1bbcdc800000801b5b4b15d380004008945bdeb380002001bd89193ea00010097be9bd21c00008041acba90a18000401bbd139c1a8000200b51e4f7f22000100462a010eb800008018e26d2eef8000400757eceb41800020011f519f85a00010092cce004540000803f33dca9bd8000401a80a4a8a88000200ab3ad7e39200010041384540f000008016698f480b800040061b7df7cf80002000811a25cca0001008ddb24368c0000803cbafec2d9800040194435b5368000200a1576048020001003c4689732800008013f0b1612780004004df0f045d80001fffe2e2ac13a00010088e96868c40000803a4220dbf58000401807c6c1c480002009773e8ac720001003754cda5600000801177d37a4380004003a2a010eb800020130b9a697aa00010083f7ac9afc00008037c942f51180004016cb57ce5280002008d907110e2000100326311d7980000800efef5935f8000400266311d79800020126d62efc1a0001007f05f0cd340000803550650e2d800040158ee8dae0800020083acf975520001002d715609d00000800c8617ac7b8000400129c22a0780002011cf2b7608a0001007a1434ff6c00008032d7872749800040145279e76e800020079c981d9c2000100287f9a3c080000800a0d39c59780003fffed5336958000201130f3fc4fa00010075227931a4000080305ea9406580004013160af3fc80002006fe60a3e32000100238dde6e4000008007945bdeb3800040263ec2b1638000201092bc8296a0001007030bd63dc0000802de5cb598180004011d99c008a8000200660292a2a20001001e9c22a078000080051b7df7cf800040250253bdf18000200ff48508dda0001006b3f0196140000802b6ced729d800040109d2d0d1880002005c1f1b071200010019aa66d2b000008002a2a010eb80004023c5e4ca7f8000200f564d8f24a000100664d45c84c00008028f40f8bb98000400f60be19a68000200523ba36b8200010014b8ab04e80000800029c22a07800040228975d70d8000200eb816156ba000100615b89fa84000080267b31a4d58000400e244f2634800020048582bcff20001000fc6ef37200000804ccca11fa3800040214d06e39b8000200e19de9bb2a0001005c69ce2cbc000080240253bdf18000400ce7e032c280002003e74b434620001000ad53369580000804a53c338bf800040201097f0298000200d7ba721f9a0001005778125ef4000080218975d70d8000400bab713f50800020034913c98d200010005e3779b9000008047dae551db8000401ed428fcb78000200cdd6fa840a000100528656912c0000801f1097f0298000400a6f024bde80002002aadc4fd4200010000f1bbcdc80000804562076af78000401d97ba09458000200c3f382e87a0001004d949ac3640000801c97ba0945800040093293586c800020020ca4d61b20001009a3779b90000008042e92984138000401c5b4b15d38000200ba100b4cea00010048a2def59c0000801a1edc226180004007f62464fa800020016e6d5c6220001009545bdeb3800008040704b9d2f8000401b1edc22618000200b02c93b15a00010043b12327d400008017a5fe3b7d80004006b9b5718880002000d035e2a920001009054021d700000803df76db64b80004019e26d2eef8000200a6491c15ca0001003ebf675a0c000080152d205499800040057d467e168000200031fe68f020001008b62464fa80000803b7e8fcf6780004018a5fe3b7d80002009c65a47a3a00010039cdab8c4400008012b4426db58000400440d78aa48000000000000000400010086708a81e00000000000000000
def qGm4 (_ : Unit) : Nat := 0x1000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000000000000000000010000000000000000
def qVm4 (_ : Unit) : Nat := 0x4000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000000000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000000000000000000000000200000000000
def wMaA4 (_ : Unit) : Nat := 0x7fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff00002000000000000000
def wMaY4 (_ : Unit) : Nat := 0xffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe0000000000000200000000000000
def wMu4 (_ : Unit) : Nat := 0x7fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff00000000000000000008000000000000
def qG4 (_ : Unit) : Nat := Nat.shiftLeft (qrep 13 256) 64
def qJ4 (_ : Unit) : Nat := Nat.shiftLeft (Nat.sub (Nat.sub (Nat.shiftLeft 1 3328) 1) (qFld 1 285 1)) 64
def qP14_0 (_ : Unit) : Nat := qMulB 0 69 5 7 0 0
def qKP14_0 (_ : Unit) : Nat := qFld 9 285 67
def qPS4_1 (_ : Unit) : Nat := qMulB 0 24 13 21 31 0
def qKPS4_1 (_ : Unit) : Nat := qFld 5 285 69
def qPB4_2 (_ : Unit) : Nat := qMulB 0 194 87 70 35 2
def qKPB4_2 (_ : Unit) : Nat := qFld 1 285 75
def qKR4 (_ : Unit) : Nat := Nat.shiftLeft (qrep 8 32) 17
def qTR4 (_ : Unit) : Nat := 0x6000000000000000000001e00000000000000000000fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001fe00000000000000000001f800000000000000000001e0000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def tailQ4 (R : Nat) : Nat :=
  let X := Nat.lor (qJ4 ()) (Nat.mul (qG4 ()) R)
  let X := Nat.land (qKP14_0 ()) (Nat.mul (qP14_0 ()) X)
  let X := Nat.land (qKPS4_1 ()) (Nat.mul (qPS4_1 ()) X)
  let X := Nat.land (qKPB4_2 ()) (Nat.mul (qPB4_2 ()) X)
  Nat.mod (Nat.land (qTR4 ()) (Nat.mul (qKR4 ()) X)) (rMR ())
def qCt8 (_ : Unit) : Nat := 0x100000000000000803705b1e88380004016698f480b80002008a822cdeaa00010030dbefbe7c0000800e3b6486d18000400204689732800020123c7eac9e20001007d7eceb418000080348cd4019f800040152d2054998000200809eb5431a0001002bea33f0b40000800bc2869fed80004000c7f9a3c0800020119e4732e52000100788d12e6500000803213f61abb80004013f0b16127800020076bb3da78a00010026f87822ec0000800949a8b90980003fff8b8ab04e80002011000fb92c2000100739b5718880000802f9b1833d780004012b4426db580002006cd7c60bfa0001002206bc552400008006d0cad22580003ffe4f1bbcdc8000201061d83f7320001006ea99b4ac00000802d223a4cf38000401177d37a43800020062f44e706a0001001d1500875c0000800457eceb4180004024a08b37aa8000200fc3a0c5ba200010069b7df7cf80000802aa95c660f800040103b6486d180002005910d6d4da000100182344b99400008001df0f045d80004023641c44388000200f25694c01200010064c623af3000008028307e7f2b8000400efef5935f80002004f2d5f394a000100133188ebcc00007fff66311d798000402227ad50c68000200e8731d24820001005fd467e16800008025b7a098478000400dc2869fed80002004549e79dba0001000e3fcd1e0400007ffced53369580004020eb3e5d548000200de8fa588f20001005ae2ac13a0000080233ec2b1638000400c8617ac7b80002003b6670022a000100094e11503c0000804990322c318000401faecf69e28000200d4ac2ded6200010055f0f045d800008020c5e4ca7f8000400b49a8b90980002003182f8669a000100045c558274000080471754454d8000401e726076708000200cac8b651d200010050ff3478100000801e4d06e39b8000400a0d39c5978000200279f80cb0a0000ffff6a99b4ac000080449e765e698000401d35f182fe8000200c0e53eb6420001004c0d78aa480000801bd428fcb780004008d0cad22580002001dbc092f7a0000fffa78dde6e400008042259877858000401bf9828f8c8000200b701c71ab2000100471bbcdc80000080195b4b15d380004007945bdeb3800020013d89193ea00010093be9bd21c0000803facba90a18000401abd139c1a8000200ad1e4f7f22000100422a010eb800008016e26d2eef8000400657eceb41800020009f519f85a0001008ecce004540000803d33dca9bd8000401980a4a8a88000200a33ad7e3920001003d384540f000008014698f480b800040051b7df7cf80002000011a25cca00010089db24368c0000803abafec2d9800040184435b53680002009957604802000100384689732800008011f0b1612780004003df0f045d80001fff62e2ac13a00010084e96868c4000080384220dbf58000401707c6c1c480002008f73e8ac720001003354cda5600000800f77d37a4380004002a2a010eb800020128b9a697aa0001007ff7ac9afc00008035c942f51180004015cb57ce52800020085907110e20001002e6311d7980000800cfef5935f8000400166311d7980002011ed62efc1a0001007b05f0cd340000803350650e2d800040148ee8dae080002007bacf9755200010029715609d00000800a8617ac7b8000400029c22a07800020114f2b7608a000100761434ff6c00008030d7872749800040135279e76e800020071c981d9c2000100247f9a3c08000080080d39c59780003ffeed53369580002010b0f3fc4fa00010071227931a40000802e5ea9406580004012160af3fc800020067e60a3e320001001f8dde6e4000008005945bdeb3800040253ec2b1638000201012bc8296a0001006c30bd63dc0000802be5cb598180004010d99c008a80002005e0292a2a20001001a9c22a078000080031b7df7cf800040240253bdf18000200f748508dda000100673f019614000080296ced729d8000400f9d2d0d188000200541f1b071200010015aa66d2b000008000a2a010eb80004022c5e4ca7f8000200ed64d8f24a000100624d45c84c00008026f40f8bb98000400e60be19a680002004a3ba36b8200010010b8ab04e800007ffe29c22a07800040218975d70d8000200e3816156ba0001005d5b89fa84000080247b31a4d58000400d244f2634800020040582bcff20001000bc6ef37200000804acca11fa3800040204d06e39b8000200d99de9bb2a0001005869ce2cbc000080220253bdf18000400be7e032c280002003674b4346200010006d53369580000804853c338bf8000401f1097f0298000200cfba721f9a0001005378125ef40000801f8975d70d8000400aab713f5080002002c913c98d200010001e3779b9000008045dae551db8000401dd428fcb78000200c5d6fa840a0001004e8656912c0000801d1097f029800040096f024bde800020022adc4fd420000fffcf1bbcdc80000804362076af78000401c97ba09458000200bbf382e87a00010049949ac3640000801a97ba0945800040083293586c800020018ca4d61b2000100963779b90000008040e92984138000401b5b4b15d38000200b2100b4cea00010044a2def59c000080181edc226180004006f62464fa80002000ee6d5c6220001009145bdeb380000803e704b9d2f8000401a1edc22618000200a82c93b15a0001003fb12327d400008015a5fe3b7d80004005b9b57188800020005035e2a920001008c54021d700000803bf76db64b80004018e26d2eef80002009e491c15ca0001003abf675a0c000080132d205499800040047d467e1680001fffb1fe68f020001008762464fa8000080397e8fcf6780004017a5fe3b7d80002009465a47a3a00010035cdab8c4400008010b4426db58000400340d78aa48000000000000000400010082708a81e00000000000000000
def qGm8 (_ : Unit) : Nat := 0x80000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000000000000000000010000000000000000
def qVm8 (_ : Unit) : Nat := 0x4000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000000000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000000000000000000000000400000000000
def wMaA8 (_ : Unit) : Nat := 0x7fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff00004000000000000000
def wMaY8 (_ : Unit) : Nat := 0xffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe0000000000000400000000000000
def wMu8 (_ : Unit) : Nat := 0x7fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff000000007fffffff800000003fffffffc00000001fffffffe00000000ffffffff00000000000000000010000000000000
def qG8 (_ : Unit) : Nat := Nat.shiftLeft (qrep 14 256) 64
def qJ8 (_ : Unit) : Nat := Nat.shiftLeft (Nat.sub (Nat.sub (Nat.shiftLeft 1 3584) 1) (qFld 1 312 5)) 64
def qP18_0 (_ : Unit) : Nat := qMulB 1 69 5 7 0 0
def qKP18_0 (_ : Unit) : Nat := qFld 9 312 72
def qPS8_1 (_ : Unit) : Nat := qMulB 1 24 13 21 31 0
def qKPS8_1 (_ : Unit) : Nat := qFld 5 312 75
def qPB8_2 (_ : Unit) : Nat := qMulB 1 194 87 70 35 2
def qLPB8_2 (_ : Unit) : Nat := Nat.shiftLeft (Nat.sub (Nat.sub (Nat.shiftLeft 1 3584) 1) (qFld 1 312 18)) 64
def qP18_3 (_ : Unit) : Nat := qMulB 2 69 5 7 0 0
def qKP18_3 (_ : Unit) : Nat := qFld 9 312 86
def qPS8_4 (_ : Unit) : Nat := qMulB 2 24 13 21 31 0
def qKPS8_4 (_ : Unit) : Nat := qFld 5 312 90
def qPB8_5 (_ : Unit) : Nat := qMulB 2 194 87 70 35 2
def qKPB8_5 (_ : Unit) : Nat := qFld 1 312 98
def qKR8 (_ : Unit) : Nat := Nat.shiftLeft (qrep 8 32) 25
def qTR8 (_ : Unit) : Nat := 0x1800000000000000000000f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007f800000000000000000007e000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def tailQ8 (R : Nat) : Nat :=
  let X := Nat.lor (qJ8 ()) (Nat.mul (qG8 ()) R)
  let X := Nat.land (qKP18_0 ()) (Nat.mul (qP18_0 ()) X)
  let X := Nat.land (qKPS8_1 ()) (Nat.mul (qPS8_1 ()) X)
  let X := Nat.lor (qLPB8_2 ()) (Nat.mul (qPB8_2 ()) X)
  let X := Nat.land (qKP18_3 ()) (Nat.mul (qP18_3 ()) X)
  let X := Nat.land (qKPS8_4 ()) (Nat.mul (qPS8_4 ()) X)
  let X := Nat.land (qKPB8_5 ()) (Nat.mul (qPB8_5 ()) X)
  Nat.mod (Nat.land (qTR8 ()) (Nat.mul (qKR8 ()) X)) (rMR ())


/-- r20ca b12 (f17 item B): `genU` with the two hash multipliers as one-limb literals, c1 2^33 and c2 2^32 (no scalar to mpz
conversion); the Y and U masks sit 33 bits higher, the read bit 65 bits higher, and every lane holds the cell of the lane
above it (one lane pitch is 65 bits), so the gathered row is the same. -/
def genW (Ct Gm MaA MaY Mu Vm n : Nat) : Nat :=
  let X := Nat.add Ct (Nat.mul Gm n)
  let A := Nat.land MaA (Nat.xor X (Nat.mul 65536 X))
  let Y := Nat.land MaY (Nat.mul 0xffd66a5a00000000 A)
  let U := Nat.land Mu (Nat.xor Y (Nat.mul 32768 Y))
  let V := Nat.land Vm (Nat.mul 0x846ca68b00000000 U)
  Nat.mod V (Nat.sub (Nat.shiftLeft 1 256) 1)

/-! ### Proof of the Q3 arm: frame lemmas -/

/-- Field `i - k` of `f` (0 below field `k`). -/
def qs (k : Nat) (f : Nat → Nat) (i : Nat) : Nat := if k ≤ i then f (i - k) else 0

theorem qs_ge (k : Nat) (f : Nat → Nat) (i : Nat) (h : k ≤ i) : qs k f i = f (i - k) := by
  unfold qs; rw [ite_eq_left h]

theorem qs_le (k : Nat) (f : Nat → Nat) (b : Nat) (h : ∀ i, f i ≤ b) (i : Nat) : qs k f i ≤ b := by
  unfold qs; split
  · exact h _
  · exact Nat.zero_le _

theorem qs_top (k N : Nat) (f : Nat → Nat) (h : ∀ i, N ≤ i → f i = 0) (i : Nat) (hi : N + k ≤ i) : qs k f i = 0 := by
  rw [qs_ge k f i (by omega)]; exact h _ (by omega)

theorem sh_qs (k : Nat) (f : Nat → Nat) : sh (qs k f) = qs (k + 1) f := by
  funext i
  unfold sh qs
  by_cases h0 : i = 0
  · rw [ite_eq_left h0, ite_eq_right (by omega)]
  · rw [ite_eq_right h0]
    by_cases h : k ≤ i - 1
    · rw [ite_eq_left h, ite_eq_left (by omega), show i - 1 - k = i - (k + 1) by omega]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- `2^(d s) pack d f N = pack d (qs s f) N` when the top `s` lanes of `f` are 0. -/
theorem pack_qs (d N : Nat) (f : Nat → Nat) : ∀ s, s ≤ N → (∀ i, N - s ≤ i → f i = 0) →
    2 ^ (d * s) * pack d f N = pack d (qs s f) N := by
  intro s
  induction s with
  | zero =>
    intro _ _
    rw [Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
    exact pack_congr _ _ _ _ (fun i _ => by unfold qs; rw [ite_eq_left (Nat.zero_le _), Nat.sub_zero])
  | succ s ih =>
    intro hs hf
    have h1 : qs s f (N - 1) = 0 := by
      unfold qs; split
      · exact hf _ (by omega)
      · rfl
    rw [show d * (s + 1) = d * s + d by rw [Nat.mul_add, Nat.mul_one], Nat.pow_add, Nat.mul_comm (2 ^ (d * s)) (2 ^ d),
      Nat.mul_assoc, ih (by omega) (fun i hi => hf i (by omega)), Nat.mul_comm (2 ^ d),
      pack_sh' d _ N (by omega) h1, sh_qs]

/-- A five-tap stencil at 33-bit pitch on 11-bit fields (three fields per tap). -/
theorem stencil11 (b NP d0 d1 d2 d3 d4 : Nat) (f : Nat → Nat) (hNP : 12 ≤ NP) (hf : ∀ i, NP - 12 ≤ i → f i = 0) :
    (d0 + d1 * 2 ^ 33 + d2 * 2 ^ 66 + d3 * 2 ^ 99 + d4 * 2 ^ 132) * (2 ^ b * pack 11 f NP) =
      2 ^ b * pack 11 (fun i => f i * d0 + qs 3 f i * d1 + qs 6 f i * d2 + qs 9 f i * d3 + qs 12 f i * d4) NP := by
  have h3 : 2 ^ 33 * pack 11 f NP = pack 11 (qs 3 f) NP := pack_qs 11 NP f 3 (by omega) (fun i hi => hf i (by omega))
  have h6 : 2 ^ 66 * pack 11 f NP = pack 11 (qs 6 f) NP := pack_qs 11 NP f 6 (by omega) (fun i hi => hf i (by omega))
  have h9 : 2 ^ 99 * pack 11 f NP = pack 11 (qs 9 f) NP := pack_qs 11 NP f 9 (by omega) (fun i hi => hf i (by omega))
  have h12 : 2 ^ 132 * pack 11 f NP = pack 11 (qs 12 f) NP :=
    pack_qs 11 NP f 12 (by omega) (fun i hi => hf i (by omega))
  rw [← pack_add, ← pack_add, ← pack_add, ← pack_add, ← pack_mul, ← pack_mul, ← pack_mul, ← pack_mul, ← pack_mul,
    ← h3, ← h6, ← h9, ← h12]
  generalize 2 ^ b = A
  generalize pack 11 f NP = P
  simp only [Nat.add_mul, Nat.mul_add]
  ac_rfl

theorem tb_frame (b NP m0 : Nat) (F : Nat → Nat) (hF : ∀ i, F i < 2 ^ 11) (hm0 : m0 < 2 ^ b) (i j : Nat)
    (hj : j < 11) : (2 ^ b * pack 11 F NP + m0).testBit (b + 11 * i + j) = (decide (i < NP) && (F i).testBit j) := by
  rw [Nat.testBit_two_pow_mul_add _ hm0, ite_eq_right (by omega), show b + 11 * i + j - b = j + 11 * i by omega,
    testBit_pack 11 (by decide) F NP (fun i _ => hF i), show (j + 11 * i) / 11 = i by omega,
    show (j + 11 * i) % 11 = j by omega]

theorem tb_frame0 (b NP : Nat) (F : Nat → Nat) (hF : ∀ i, F i < 2 ^ 11) (i j : Nat) (hj : j < 11) :
    (2 ^ b * pack 11 F NP).testBit (b + 11 * i + j) = (decide (i < NP) && (F i).testBit j) := by
  have := tb_frame b NP 0 F hF (Nat.two_pow_pos b) i j hj
  rwa [Nat.add_zero] at this

theorem tb_low (b q x : Nat) (hq : q < b) : (2 ^ b * x).testBit q = false := by
  rw [Nat.testBit_two_pow_mul]; simp [show ¬ b ≤ q by omega]

/-- A plain piece: the mask `K` at base `bo` over `2^s D X` (`X` at base `b`, `D X = 2^b pack S`) keeps field `i - δ` of
`D X` read from bit `o`, where `bo + 11 δ = s + b + o` (p1's re-based form: `s = 33 - o`, `δ = 3`, `bo = b`; f6's bare
digits: `s = 0`, `δ = 0`, `bo = b + o`). -/
theorem qpieceG (b bo s o δ NP : Nat) (K f S : Nat → Nat) (D : Nat) (hrel : bo + 11 * δ = s + b + o) (ho : o ≤ 11)
    (hD : D * (2 ^ b * pack 11 f NP) = 2 ^ b * pack 11 S NP) (hS : ∀ i, S i < 2 ^ 11)
    (hK : ∀ i, K i < 2 ^ (11 - o)) (hK0 : ∀ i, i < δ → K i = 0) :
    2 ^ bo * pack 11 K NP &&& 2 ^ s * D * (2 ^ b * pack 11 f NP) =
      2 ^ bo * pack 11 (fun i => K i &&& (qs δ S i >>> o)) NP := by
  have hK' : ∀ i, K i < 2 ^ 11 := fun i => Nat.lt_of_lt_of_le (hK i) (Nat.pow_le_pow_right (by decide) (by omega))
  have hO : ∀ i, K i &&& (qs δ S i >>> o) < 2 ^ 11 := fun i => Nat.lt_of_le_of_lt Nat.and_le_left (hK' i)
  rw [Nat.mul_assoc (2 ^ s) D, hD, ← Nat.mul_assoc, ← Nat.pow_add]
  apply Nat.eq_of_testBit_eq; intro q
  by_cases hq : bo ≤ q
  · obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < 11 ∧ q = bo + 11 * i + j :=
      ⟨(q - bo) / 11, (q - bo) % 11, Nat.mod_lt _ (show 11 > 0 by decide), by omega⟩
    rw [Nat.testBit_and, tb_frame0 bo NP K hK' i j hj, tb_frame0 bo NP _ hO i j hj, Nat.testBit_and]
    by_cases hk : (K i).testBit j = true
    · have hKne : K i ≠ 0 := fun h => by rw [h, Nat.zero_testBit] at hk; exact absurd hk (by decide)
      have hiδ : δ ≤ i := Nat.le_of_not_lt (fun h => hKne (hK0 _ h))
      have hjo : j + o < 11 := by
        refine Nat.lt_of_not_le (fun h => ?_)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hK i) (Nat.pow_le_pow_right (by decide) (by omega)))] at hk
        exact absurd hk (by decide)
      rw [show bo + 11 * i + j = s + b + 11 * (i - δ) + (o + j) by omega,
        tb_frame0 (s + b) NP S hS (i - δ) (o + j) (by omega), hk, Nat.testBit_shiftRight, qs_ge δ S i hiδ]
      by_cases hiN : i < NP
      · simp [hiN, show i - δ < NP by omega]
      · simp [hiN]
    · simp [hk]
  · rw [Nat.testBit_and, tb_low bo q _ (by omega), Bool.false_and, tb_low bo q _ (by omega)]

/-- A first piece on an OR-spread `2^W H + (2^W - 1 - Z)`: below the frame top the product is the complement of
`D Z + D - 1` (`compl_mul`); same field geometry as `qpieceG`. -/
theorem qcomplG (b bo s o δ NP W : Nat) (K V : Nat → Nat) (D H Z m0 : Nat) (hrel : bo + 11 * δ = s + b + o)
    (hD : 1 ≤ D) (hZ : Z < 2 ^ W) (ho : o ≤ 11) (hK : ∀ i, K i < 2 ^ (11 - o)) (hK0 : ∀ i, i < δ → K i = 0)
    (hKW : ∀ i, W + s + o < bo + 11 * i + 11 → K i = 0) (hV : ∀ i, V i < 2 ^ 11) (hm0 : m0 < 2 ^ b)
    (hY : D * Z + D - 1 = 2 ^ b * pack 11 V NP + m0) :
    2 ^ bo * pack 11 K NP &&& 2 ^ s * D * (2 ^ W * H + (2 ^ W - 1 - Z)) =
      2 ^ bo * pack 11 (fun i => K i &&& (((2 ^ 11 - 1) ^^^ qs δ V i) >>> o)) NP := by
  have hK' : ∀ i, K i < 2 ^ 11 := fun i => Nat.lt_of_lt_of_le (hK i) (Nat.pow_le_pow_right (by decide) (by omega))
  have hO : ∀ i, K i &&& (((2 ^ 11 - 1) ^^^ qs δ V i) >>> o) < 2 ^ 11 :=
    fun i => Nat.lt_of_le_of_lt Nat.and_le_left (hK' i)
  apply Nat.eq_of_testBit_eq; intro q
  by_cases hq : bo ≤ q
  · obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < 11 ∧ q = bo + 11 * i + j :=
      ⟨(q - bo) / 11, (q - bo) % 11, Nat.mod_lt _ (show 11 > 0 by decide), by omega⟩
    rw [Nat.testBit_and, tb_frame0 bo NP K hK' i j hj, tb_frame0 bo NP _ hO i j hj, Nat.testBit_and]
    by_cases hk : (K i).testBit j = true
    · have hKne : K i ≠ 0 := fun h => by rw [h, Nat.zero_testBit] at hk; exact absurd hk (by decide)
      have hiδ : δ ≤ i := Nat.le_of_not_lt (fun h => hKne (hK0 _ h))
      have hiW : bo + 11 * i + 11 ≤ W + s + o := Nat.le_of_not_lt (fun h => hKne (hKW _ h))
      have hjo : j + o < 11 := by
        refine Nat.lt_of_not_le (fun h => ?_)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hK i) (Nat.pow_le_pow_right (by decide) (by omega)))] at hk
        exact absurd hk (by decide)
      rw [Nat.mul_assoc (2 ^ s) D, Nat.testBit_two_pow_mul,
        show bo + 11 * i + j - s = b + 11 * (i - δ) + (o + j) by omega,
        compl_mul D H Z W _ hD hZ (by omega), hY, tb_frame b NP m0 V hV hm0 (i - δ) (o + j) (by omega), hk,
        Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, qs_ge δ V i hiδ]
      by_cases hiN : i < NP
      · simp [hiN, show i - δ < NP by omega, show s ≤ bo + 11 * i + j by omega, show o + j < 11 by omega]
      · simp [hiN]
    · simp [hk]
  · rw [Nat.testBit_and, tb_low bo q _ (by omega), tb_low bo q _ (by omega), Bool.false_and]

/-! ### The read-out: 8 copies at 32-bit spacing, one instance per cell, folded mod `2^256 - 1` -/

/-- Copies of `A` at 32-bit spacing never overlap when `A` has no two bits `32 d` apart (`1 ≤ d < 8`). -/
theorem tb_copies (A : Nat) (hA : ∀ p d, 1 ≤ d → d < 8 → A.testBit p = true → A.testBit (p + 32 * d) = false) :
    ∀ k, k ≤ 8 → ∀ q, ((A * pack 32 (fun _ => 1) k).testBit q = true ↔
      ∃ m, m < k ∧ 32 * m ≤ q ∧ A.testBit (q - 32 * m) = true) := by
  intro k
  induction k with
  | zero => intro _ q; simp [pack]
  | succ k ih =>
    intro hk q
    have hsplit : A * pack 32 (fun _ => 1) (k + 1) = A * pack 32 (fun _ => 1) k + 2 ^ (32 * k) * A := by
      simp only [pack]; rw [Nat.one_mul, Nat.mul_add, Nat.mul_comm A (2 ^ (32 * k))]
    have hdis : A * pack 32 (fun _ => 1) k &&& 2 ^ (32 * k) * A = 0 := by
      apply Nat.eq_of_testBit_eq; intro p
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow_mul]
      cases h1 : (A * pack 32 (fun _ => 1) k).testBit p
      · simp
      · obtain ⟨m, hm, hm2, hm3⟩ := (ih (by omega) p).1 h1
        cases h3 : A.testBit (p - 32 * k)
        · simp
        · by_cases h2 : 32 * k ≤ p
          · have h4 := hA (p - 32 * k) (k - m) (by omega) (by omega) h3
            rw [show p - 32 * k + 32 * (k - m) = p - 32 * m by omega, hm3] at h4
            exact absurd h4 (by decide)
          · simp [h2]
    rw [hsplit, add_eq_or_of_and _ _ hdis, Nat.testBit_or, Nat.testBit_two_pow_mul, Bool.or_eq_true, ih (by omega) q]
    constructor
    · rintro (⟨m, hm, h1, h2⟩ | h)
      · exact ⟨m, by omega, h1, h2⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨k, by omega, h.1, h.2⟩
    · rintro ⟨m, hm, h1, h2⟩
      by_cases hmk : m < k
      · exact Or.inl ⟨m, hmk, h1, h2⟩
      · right
        rw [show m = k by omega] at h1 h2
        simp [h1, h2]

/-- A number whose bits at `256 w + c` are cell `c` of `E` for exactly one `w` (`P c = 256 w + c`) is `E` mod
`2^256 - 1`. -/
theorem ro_mod (Y E L : Nat) (P : Nat → Nat) (hY : Y < 2 ^ (256 * L))
    (hP : ∀ c, c < 256 → P c % 256 = c ∧ P c < 256 * L)
    (hb : ∀ c, c < 256 → ∀ w, Y.testBit (256 * w + c) = (decide (P c = 256 * w + c) && E.testBit c))
    (hE : E < 2 ^ 256 - 1) : Y % (2 ^ 256 - 1) = E := by
  have hE' : E < 2 ^ 256 := Nat.lt_of_lt_of_le hE (Nat.sub_le _ _)
  have hg : ∀ w, (Y >>> (256 * w)) % 2 ^ 256 =
      pack 1 (fun c => if P c = 256 * w + c then (E.testBit c).toNat else 0) 256 := by
    intro w
    apply Nat.eq_of_testBit_eq; intro c
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_pack 1 (by decide) _ 256
      (fun i _ => by (try dsimp only); split; exact Bool.toNat_lt _; decide)]
    simp only [Nat.div_one, Nat.mod_one]
    by_cases hc : c < 256
    · rw [hb c hc w]
      by_cases h : P c = 256 * w + c
      · simp [hc, h]; cases E.testBit c <;> rfl
      · simp [hc, h]
    · simp [hc]
  have hYp : Y = pack 256 (fun w => (Y >>> (256 * w)) % 2 ^ 256) L := by
    apply Nat.eq_of_testBit_eq; intro q
    rw [testBit_pack 256 (by decide) _ L (fun i _ => Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, show 256 * (q / 256) + q % 256 = q by omega]
    by_cases hq : q / 256 < L
    · simp [hq, Nat.mod_lt q (show 256 > 0 by decide)]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hY (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [hq]
  have hsum : ∀ k, psum 256 (fun w => (Y >>> (256 * w)) % 2 ^ 256) k =
      pack 1 (fun c => if P c < 256 * k then (E.testBit c).toNat else 0) 256 := by
    intro k
    induction k with
    | zero => rw [pack_zero 1 _ 256 (fun i _ => ite_eq_right (by omega))]; rfl
    | succ k ih =>
      show psum 256 _ k + (Y >>> (256 * k)) % 2 ^ 256 * 2 ^ (256 * k % 256) = _
      rw [ih, hg k, show 256 * k % 256 = 0 by omega, Nat.pow_zero, Nat.mul_one, pack_add]
      apply pack_congr; intro c hc
      have h1 := (hP c hc).1
      by_cases ha : P c < 256 * k
      · rw [ite_eq_left ha, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_zero]
      · by_cases hb' : P c = 256 * k + c
        · rw [ite_eq_right ha, ite_eq_left hb', ite_eq_left (by omega), Nat.zero_add]
        · rw [ite_eq_right ha, ite_eq_right hb', ite_eq_right (by omega)]
  have hfin : pack 1 (fun c => if P c < 256 * L then (E.testBit c).toNat else 0) 256 = E := by
    apply Nat.eq_of_testBit_eq; intro c
    rw [testBit_pack 1 (by decide) _ 256 (fun i _ => by (try dsimp only); split; exact Bool.toNat_lt _; decide)]
    simp only [Nat.div_one, Nat.mod_one]
    by_cases hc : c < 256
    · rw [ite_eq_left (hP c hc).2]; simp [hc]; cases E.testBit c <;> rfl
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hE' (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [hc]
  rw [hYp, pack_mod_rep, hsum L, hfin, Nat.mod_eq_of_lt hE]

/-! ### Proof of the Q3 arm: generic stages

`NF` fields (three per slot), cells `118 + 171 i + e` of field `i` (the spread at base 54 holds cell `118 + 171 i`;
each piece shifts the cell index, recorded in the offset `e`). `qT0` and `qzF` are the spread's field bits and its
complemented cells (fields `lo .. NF - 1`, base `b`), `qKm` a mask pattern on fields `lo .. NF - 1`, `qf1`, `qf2`, `qf3`
the field values after P1, the S1 twin and block B. Window identities enter as hypotheses (`decide` at each use). -/

def qT0 (lo NF i : Nat) : Nat := if lo ≤ i ∧ i < NF then 1 else 0
def qzF (b lo NF GR i : Nat) : Nat := if lo ≤ i ∧ i < NF then (!GR.testBit (b + 11 * i)).toNat else 0
def qKm (pat lo NF i : Nat) : Nat := if lo ≤ i ∧ i < NF then pat else 0
def qf1 (row : List Bool) (lo NF e i : Nat) : Nat :=
  if lo ≤ i ∧ i < NF then (!cyc (iterRow 1 row) (118 + 171 * i + e)).toNat + 8 else 0
def qf2 (row : List Bool) (lo NF e i : Nat) : Nat :=
  if lo ≤ i ∧ i < NF then (cyc (iterRow 2 row) (118 + 171 * i + e)).toNat +
    4 * (cyc (iterRow 2 row) (118 + 171 * i + e) && cyc (iterRow 2 row) (119 + 171 * i + e)).toNat else 0
def qf3 (row : List Bool) (lo NF e i : Nat) : Nat :=
  if lo ≤ i ∧ i < NF then (cyc (iterRow 4 row) (118 + 171 * i + e)).toNat else 0

theorem cyc_mod (row : List Bool) (a b : Nat) (h : a % 256 = b % 256) : cyc row a = cyc row b := by
  unfold cyc; rw [h]

theorem cstep (row : List Bool) (hrow : row.length = 256) (k k' a b c : Nat) (hk : k' = k + 1) (hb : b = a + 1)
    (hc : c = a + 2) :
    cyc (iterRow k' row) b = rule110 (cyc (iterRow k row) a) (cyc (iterRow k row) b) (cyc (iterRow k row) c) := by
  subst hk; rw [iterRow_succ']; exact cyc_step _ (by rw [length_iterRow, hrow]) a b c hb hc

theorem qKm_lt (pat lo NF w : Nat) (h : pat < 2 ^ w) (i : Nat) : qKm pat lo NF i < 2 ^ w := by
  unfold qKm; split
  · exact h
  · exact Nat.two_pow_pos w

theorem qKm_out (pat lo NF i : Nat) (h : ¬ (lo ≤ i ∧ i < NF)) : qKm pat lo NF i = 0 := by
  unfold qKm; rw [ite_eq_right h]

theorem qf1_le (row : List Bool) (lo NF e i : Nat) : qf1 row lo NF e i ≤ 9 := by
  unfold qf1; split
  · have := Bool.toNat_le (!cyc (iterRow 1 row) (118 + 171 * i + e)); omega
  · omega

theorem qf2_le (row : List Bool) (lo NF e i : Nat) : qf2 row lo NF e i ≤ 5 := by
  unfold qf2; split
  · have := Bool.toNat_le (cyc (iterRow 2 row) (118 + 171 * i + e))
    have := Bool.toNat_le (cyc (iterRow 2 row) (118 + 171 * i + e) && cyc (iterRow 2 row) (119 + 171 * i + e))
    omega
  · omega

theorem qf3_lt (row : List Bool) (lo NF e i : Nat) : qf3 row lo NF e i < 2 := by
  unfold qf3; split
  · exact Bool.toNat_lt _
  · decide

theorem qzF_le (b lo NF GR i : Nat) : qzF b lo NF GR i ≤ 1 := by
  unfold qzF; split
  · exact Bool.toNat_le _
  · exact Nat.zero_le _

/-- The spread: the cell bits of `T = 2^b pack (qT0 lo NF)` in `GR`, complemented. -/
theorem qT_subG (b lo NF NP GR : Nat) :
    2 ^ b * pack 11 (qT0 lo NF) NP - (2 ^ b * pack 11 (qT0 lo NF) NP &&& GR) = 2 ^ b * pack 11 (qzF b lo NF GR) NP := by
  have hT : ∀ i, qT0 lo NF i < 2 ^ 11 := fun i => by unfold qT0; split <;> decide
  have hA : 2 ^ b * pack 11 (qT0 lo NF) NP &&& GR =
      2 ^ b * pack 11 (fun i => if lo ≤ i ∧ i < NF then (GR.testBit (b + 11 * i)).toNat else 0) NP := by
    apply Nat.eq_of_testBit_eq; intro q
    by_cases hq : b ≤ q
    · obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < 11 ∧ q = b + 11 * i + j :=
        ⟨(q - b) / 11, (q - b) % 11, Nat.mod_lt _ (show 11 > 0 by decide), by omega⟩
      rw [Nat.testBit_and, tb_frame0 b NP _ hT i j hj, tb_frame0 b NP _
        (fun i => by (try dsimp only); split; exact Nat.lt_of_lt_of_le (Bool.toNat_lt _) (by decide); decide) i j hj]
      unfold qT0
      by_cases hi : lo ≤ i ∧ i < NF
      · rw [ite_eq_left hi, ite_eq_left hi, one_tb, tbt]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · simp [hj0]
      · rw [ite_eq_right hi, ite_eq_right hi]; simp
    · rw [Nat.testBit_and, tb_low b q _ (by omega), tb_low b q _ (by omega), Bool.false_and]
  have hS : pack 11 (qT0 lo NF) NP =
      pack 11 (fun i => if lo ≤ i ∧ i < NF then (GR.testBit (b + 11 * i)).toNat else 0) NP +
      pack 11 (qzF b lo NF GR) NP := by
    rw [pack_add]; apply pack_congr; intro i _
    unfold qT0 qzF
    by_cases hi : lo ≤ i ∧ i < NF
    · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]; cases GR.testBit (b + 11 * i) <;> rfl
    · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi]
  rw [hA, hS, Nat.mul_add, Nat.add_sub_cancel_left]

theorem qT0_lt (b lo NF NP W : Nat) (hNF : NF ≤ NP) (hW : b + 11 * NF ≤ W) :
    2 ^ b * pack 11 (qT0 lo NF) NP < 2 ^ W := by
  rw [pack_tail 11 _ NF NP hNF (fun i h1 _ => by unfold qT0; rw [ite_eq_right (by omega)])]
  have h1 : pack 11 (qT0 lo NF) NF < 2 ^ (11 * NF) := pack_lt 11 _ NF (fun i _ => by unfold qT0; split <;> decide)
  have h2 : 2 ^ b * pack 11 (qT0 lo NF) NF < 2 ^ b * 2 ^ (11 * NF) := Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos b)
  rw [← Nat.pow_add] at h2
  exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hW)

theorem qzF_lt (b lo NF NP GR W : Nat) (hNF : NF ≤ NP) (hW : b + 11 * NF ≤ W) :
    2 ^ b * pack 11 (qzF b lo NF GR) NP < 2 ^ W := by
  rw [pack_tail 11 _ NF NP hNF (fun i h1 _ => by unfold qzF; rw [ite_eq_right (by omega)])]
  have h1 : pack 11 (qzF b lo NF GR) NF < 2 ^ (11 * NF) :=
    pack_lt 11 _ NF (fun i _ => Nat.lt_of_le_of_lt (qzF_le b lo NF GR i) (by decide))
  have h2 : 2 ^ b * pack 11 (qzF b lo NF GR) NF < 2 ^ b * 2 ^ (11 * NF) :=
    Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos b)
  rw [← Nat.pow_add] at h2
  exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hW)

/-- P1 field values (complement piece, three taps). -/
theorem q1ptG (row : List Bool) (hrow : row.length = 256) (GR b lo0 NF lo1 e0 e1 δ d0 d1 d2 pat o : Nat)
    (mf : Nat → Nat) (hGR : ∀ j, lo0 ≤ j → j + δ < NF → GR.testBit (b + 11 * j) = cyc row (118 + 171 * j + e0))
    (hlo : lo0 + δ + 6 ≤ lo1) (he : (e1 + 171 * δ + 1) % 256 = e0 % 256) (hmf : ∀ j, lo1 ≤ j + δ → mf j = 0)
    (hw : ∀ x y z : Bool, pat &&& (((2 ^ 11 - 1) ^^^ ((!z).toNat * d0 + (!y).toNat * d1 + (!x).toNat * d2)) >>> o) =
      (!rule110 x y z).toNat + 8) (i : Nat) :
    qKm pat lo1 NF i &&& (((2 ^ 11 - 1) ^^^ qs δ (fun i => qzF b lo0 NF GR i * d0 + qs 3 (qzF b lo0 NF GR) i * d1 +
      qs 6 (qzF b lo0 NF GR) i * d2 + qs 9 (qzF b lo0 NF GR) i * 0 + qs 12 (qzF b lo0 NF GR) i * 0 + mf i) i) >>> o) =
      qf1 row lo1 NF e1 i := by
  unfold qKm qf1
  by_cases h : lo1 ≤ i ∧ i < NF
  · rw [ite_eq_left h, ite_eq_left h, qs_ge δ _ i (by omega)]
    try dsimp only
    rw [qs_ge 3 _ (i - δ) (by omega), qs_ge 6 _ (i - δ) (by omega), hmf (i - δ) (by omega)]
    have ev : ∀ j c, lo0 ≤ j → j + δ < NF → (118 + 171 * j + e0) % 256 = c % 256 →
        qzF b lo0 NF GR j = (!cyc row c).toNat := by
      intro j c h1 h2 hc; unfold qzF; rw [ite_eq_left ⟨h1, by omega⟩, hGR j h1 h2, cyc_mod row _ _ hc]
    rw [ev (i - δ) (119 + 171 * i + e1) (by omega) (by omega) (by omega),
      ev (i - δ - 3) (118 + 171 * i + e1) (by omega) (by omega) (by omega),
      ev (i - δ - 6) (117 + 171 * i + e1) (by omega) (by omega) (by omega),
      cstep row hrow 0 1 (117 + 171 * i + e1) (118 + 171 * i + e1) (119 + 171 * i + e1) rfl (by omega) (by omega),
      show iterRow 0 row = row from rfl]
    simp only [Nat.mul_zero, Nat.add_zero]
    exact hw _ _ _
  · rw [ite_eq_right h, ite_eq_right h, Nat.zero_and]

/-- S1 twin field values (four taps on `NOT y + 8` fields). -/
theorem q2ptG (row : List Bool) (hrow : row.length = 256) (NF lo1 lo2 e1 e2 δ d0 d1 d2 d3 pat o : Nat)
    (hlo : lo1 + δ + 9 ≤ lo2) (he : (e2 + 171 * δ + 2) % 256 = e1 % 256)
    (hw : ∀ x y z w : Bool, pat &&& ((((!w).toNat + 8) * d0 + ((!z).toNat + 8) * d1 + ((!y).toNat + 8) * d2 +
      ((!x).toNat + 8) * d3) >>> o) = (rule110 x y z).toNat + 4 * (rule110 x y z && rule110 y z w).toNat) (i : Nat) :
    qKm pat lo2 NF i &&& (qs δ (fun i => qf1 row lo1 NF e1 i * d0 + qs 3 (qf1 row lo1 NF e1) i * d1 +
      qs 6 (qf1 row lo1 NF e1) i * d2 + qs 9 (qf1 row lo1 NF e1) i * d3 + qs 12 (qf1 row lo1 NF e1) i * 0) i >>> o) =
      qf2 row lo2 NF e2 i := by
  unfold qKm
  by_cases h : lo2 ≤ i ∧ i < NF
  · rw [ite_eq_left h, qs_ge δ _ i (by omega)]
    try dsimp only
    rw [qs_ge 3 _ (i - δ) (by omega), qs_ge 6 _ (i - δ) (by omega), qs_ge 9 _ (i - δ) (by omega)]
    have ev : ∀ j c, lo1 ≤ j → j < NF → (118 + 171 * j + e1) % 256 = c % 256 →
        qf1 row lo1 NF e1 j = (!cyc (iterRow 1 row) c).toNat + 8 := by
      intro j c h1 h2 hc; unfold qf1; rw [ite_eq_left ⟨h1, h2⟩, cyc_mod _ _ _ hc]
    rw [ev (i - δ) (120 + 171 * i + e2) (by omega) (by omega) (by omega),
      ev (i - δ - 3) (119 + 171 * i + e2) (by omega) (by omega) (by omega),
      ev (i - δ - 6) (118 + 171 * i + e2) (by omega) (by omega) (by omega),
      ev (i - δ - 9) (117 + 171 * i + e2) (by omega) (by omega) (by omega)]
    unfold qf2
    rw [ite_eq_left h,
      cstep row hrow 1 2 (117 + 171 * i + e2) (118 + 171 * i + e2) (119 + 171 * i + e2) rfl (by omega) (by omega),
      cstep row hrow 1 2 (118 + 171 * i + e2) (119 + 171 * i + e2) (120 + 171 * i + e2) rfl (by omega) (by omega)]
    simp only [Nat.mul_zero, Nat.add_zero]
    exact hw _ _ _ _
  · unfold qf2; rw [ite_eq_right h, ite_eq_right h, Nat.zero_and]

/-- Block B field values (five taps on the S1 twin's fields), its window stated on the 8 cells one step earlier. -/
theorem q3ptG (row : List Bool) (hrow : row.length = 256) (NF lo2 lo3 e2 e3 δ d0 d1 d2 d3 d4 pat o : Nat)
    (hlo : lo2 + δ + 12 ≤ lo3) (he : (e3 + 171 * δ + 2) % 256 = e2 % 256)
    (hw : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Bool, pat &&& ((
      ((rule110 a4 a5 a6).toNat + 4 * (rule110 a4 a5 a6 && rule110 a5 a6 a7).toNat) * d0 +
      ((rule110 a3 a4 a5).toNat + 4 * (rule110 a3 a4 a5 && rule110 a4 a5 a6).toNat) * d1 +
      ((rule110 a2 a3 a4).toNat + 4 * (rule110 a2 a3 a4 && rule110 a3 a4 a5).toNat) * d2 +
      ((rule110 a1 a2 a3).toNat + 4 * (rule110 a1 a2 a3 && rule110 a2 a3 a4).toNat) * d3 +
      ((rule110 a0 a1 a2).toNat + 4 * (rule110 a0 a1 a2 && rule110 a1 a2 a3).toNat) * d4) >>> o) =
      (rule110 (rule110 (rule110 a0 a1 a2) (rule110 a1 a2 a3) (rule110 a2 a3 a4))
        (rule110 (rule110 a1 a2 a3) (rule110 a2 a3 a4) (rule110 a3 a4 a5))
        (rule110 (rule110 a2 a3 a4) (rule110 a3 a4 a5) (rule110 a4 a5 a6))).toNat) (i : Nat) :
    qKm pat lo3 NF i &&& (qs δ (fun i => qf2 row lo2 NF e2 i * d0 + qs 3 (qf2 row lo2 NF e2) i * d1 +
      qs 6 (qf2 row lo2 NF e2) i * d2 + qs 9 (qf2 row lo2 NF e2) i * d3 + qs 12 (qf2 row lo2 NF e2) i * d4) i >>> o) =
      qf3 row lo3 NF e3 i := by
  unfold qKm
  by_cases h : lo3 ≤ i ∧ i < NF
  · rw [ite_eq_left h, qs_ge δ _ i (by omega)]
    try dsimp only
    rw [qs_ge 3 _ (i - δ) (by omega), qs_ge 6 _ (i - δ) (by omega), qs_ge 9 _ (i - δ) (by omega),
      qs_ge 12 _ (i - δ) (by omega)]
    have ev : ∀ j c c', lo2 ≤ j → j < NF → (118 + 171 * j + e2) % 256 = c % 256 →
        (119 + 171 * j + e2) % 256 = c' % 256 →
        qf2 row lo2 NF e2 j = (cyc (iterRow 2 row) c).toNat + 4 * (cyc (iterRow 2 row) c && cyc (iterRow 2 row) c').toNat := by
      intro j c c' h1 h2 hc hc'; unfold qf2; rw [ite_eq_left ⟨h1, h2⟩, cyc_mod _ _ _ hc, cyc_mod _ _ _ hc']
    rw [ev (i - δ) (120 + 171 * i + e3) (121 + 171 * i + e3) (by omega) (by omega) (by omega) (by omega),
      ev (i - δ - 3) (119 + 171 * i + e3) (120 + 171 * i + e3) (by omega) (by omega) (by omega) (by omega),
      ev (i - δ - 6) (118 + 171 * i + e3) (119 + 171 * i + e3) (by omega) (by omega) (by omega) (by omega),
      ev (i - δ - 9) (117 + 171 * i + e3) (118 + 171 * i + e3) (by omega) (by omega) (by omega) (by omega),
      ev (i - δ - 12) (116 + 171 * i + e3) (117 + 171 * i + e3) (by omega) (by omega) (by omega) (by omega)]
    unfold qf3
    rw [ite_eq_left h,
      cstep row hrow 3 4 (117 + 171 * i + e3) (118 + 171 * i + e3) (119 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 2 3 (116 + 171 * i + e3) (117 + 171 * i + e3) (118 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 2 3 (117 + 171 * i + e3) (118 + 171 * i + e3) (119 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 2 3 (118 + 171 * i + e3) (119 + 171 * i + e3) (120 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 1 2 (115 + 171 * i + e3) (116 + 171 * i + e3) (117 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 1 2 (116 + 171 * i + e3) (117 + 171 * i + e3) (118 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 1 2 (117 + 171 * i + e3) (118 + 171 * i + e3) (119 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 1 2 (118 + 171 * i + e3) (119 + 171 * i + e3) (120 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 1 2 (119 + 171 * i + e3) (120 + 171 * i + e3) (121 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 1 2 (120 + 171 * i + e3) (121 + 171 * i + e3) (122 + 171 * i + e3) rfl (by omega) (by omega)]
    exact hw _ _ _ _ _ _ _ _
  · unfold qf3; rw [ite_eq_right h, ite_eq_right h, Nat.zero_and]

/-- The read-out of a final frame (cell bits of `qf3` at base `bF`): `KR` is 8 copies at 32-bit spacing from bit `eK`,
and `TR` keeps exactly the bits `bF + eK + 11 I c + 32 M c`, one per cell `c`. -/
theorem qreadoutG (row : List Bool) (hrow : row.length = 256) (TR KR bF eK NF NP lo3 e3 L : Nat) (I M : Nat → Nat)
    (hKR : KR = 2 ^ eK * pack 32 (fun _ => 1) 8) (hTRlt : TR < 2 ^ (256 * L))
    (hTR : ∀ q, q < 256 * L → TR.testBit q = decide (q = bF + eK + 11 * I (q % 256) + 32 * M (q % 256)))
    (htab : ∀ c, c < 256 → (bF + eK + 11 * I c + 32 * M c) % 256 = c ∧ bF + eK + 11 * I c + 32 * M c < 256 * L ∧
      M c < 8 ∧ lo3 ≤ I c ∧ I c < NF ∧ (118 + 171 * I c + e3) % 256 = c) (hNF : NF ≤ NP) :
    (TR &&& KR * (2 ^ bF * pack 11 (qf3 row lo3 NF e3) NP)) % (2 ^ 256 - 1) = encodeRow (iterRow 4 row) := by
  have hf3' : ∀ i, qf3 row lo3 NF e3 i < 2 ^ 11 := fun i => Nat.lt_of_lt_of_le (qf3_lt row lo3 NF e3 i) (by decide)
  have hX : ∀ p, (2 ^ bF * pack 11 (qf3 row lo3 NF e3) NP).testBit p = true → bF ≤ p ∧ (p - bF) % 11 = 0 := by
    intro p hp
    by_cases h54 : bF ≤ p
    · obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < 11 ∧ p = bF + 11 * i + j :=
        ⟨(p - bF) / 11, (p - bF) % 11, Nat.mod_lt _ (show 11 > 0 by decide), by omega⟩
      rw [tb_frame0 bF NP _ hf3' i j hj] at hp
      by_cases hj0 : j = 0
      · subst hj0; omega
      · have h2 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (show 2 > 0 by decide) (show 1 ≤ j by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (qf3_lt row lo3 NF e3 i) h2), Bool.and_false] at hp
        exact absurd hp (by decide)
    · rw [tb_low bF p _ (by omega)] at hp; exact absurd hp (by decide)
  have hcp := tb_copies (2 ^ bF * pack 11 (qf3 row lo3 NF e3) NP) (fun p d hd1 hd2 hp => by
    cases h : (2 ^ bF * pack 11 (qf3 row lo3 NF e3) NP).testBit (p + 32 * d)
    · rfl
    · have h1 := hX p hp
      have h2 := hX _ h
      omega) 8 (Nat.le_refl _)
  have hE : encodeRow (iterRow 4 row) < 2 ^ 256 - 1 := ones_lt row hrow 1
  refine ro_mod _ _ L (fun c => bF + eK + 11 * I c + 32 * M c) (Nat.lt_of_le_of_lt Nat.and_le_left hTRlt)
    (fun c hc => ⟨(htab c hc).1, (htab c hc).2.1⟩) (fun c hc w => ?_) hE
  obtain ⟨hP1, hP2, hM, hI1, hI2, hIc⟩ := htab c hc
  rw [Nat.testBit_and]
  by_cases hw : 256 * w + c < 256 * L
  · rw [hTR _ hw, show (256 * w + c) % 256 = c by omega]
    by_cases hpc : 256 * w + c = bF + eK + 11 * I c + 32 * M c
    · rw [decide_eq_true hpc, decide_eq_true hpc.symm, Bool.true_and, Bool.true_and, hpc, hKR, Nat.mul_assoc,
        Nat.testBit_two_pow_mul, Nat.mul_comm (pack 32 (fun _ => 1) 8)]
      have key : ∀ m, m < 8 → 32 * m ≤ bF + eK + 11 * I c + 32 * M c - eK →
          (2 ^ bF * pack 11 (qf3 row lo3 NF e3) NP).testBit (bF + eK + 11 * I c + 32 * M c - eK - 32 * m) = true →
          m = M c := by
        intro m hm h1 h2
        have := hX _ h2
        omega
      have e1 : bF + eK + 11 * I c + 32 * M c - eK - 32 * M c = bF + 11 * I c + 0 := by omega
      have hcell : (2 ^ bF * pack 11 (qf3 row lo3 NF e3) NP).testBit (bF + 11 * I c + 0) =
          (encodeRow (iterRow 4 row)).testBit c := by
        rw [tb_frame0 bF NP _ hf3' (I c) 0 (by decide), decide_eq_true (show I c < NP by omega), Bool.true_and,
          testBit_encodeRow]
        unfold qf3
        rw [ite_eq_left ⟨hI1, hI2⟩, tbt, decide_eq_true rfl, Bool.true_and, cyc_mod _ _ c (by rw [hIc, Nat.mod_eq_of_lt hc])]
        unfold cyc
        rw [Nat.mod_eq_of_lt hc]
      rw [decide_eq_true (show bF + eK + 11 * I c + 32 * M c ≥ eK by omega), Bool.true_and, ← hcell]
      apply Bool.eq_iff_iff.mpr
      rw [hcp]
      constructor
      · rintro ⟨m, hm, h1, h2⟩
        have := key m hm h1 h2
        subst this
        rwa [e1] at h2
      · intro h
        exact ⟨M c, hM, by omega, by rwa [e1]⟩
    · rw [decide_eq_false hpc, decide_eq_false (Ne.symm hpc)]
      simp
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hTRlt (Nat.pow_le_pow_right (by decide) (by omega))),
      decide_eq_false (show ¬ bF + eK + 11 * I c + 32 * M c = 256 * w + c by omega)]
    simp

/-! #### Generator rotation -/

theorem rot126 (P : Nat) (hP : P < 2 ^ 256 - 1) (j : Nat) (hj : j < 256) :
    (P * 2 ^ 62 % (2 ^ 256 - 1) * 2 ^ 64 % (2 ^ 256 - 1)).testBit j = P.testBit ((j + 130) % 256) := by
  have h1 : P * 2 ^ 62 % (2 ^ 256 - 1) < 2 ^ 256 - 1 := Nat.mod_lt _ (by decide)
  rw [rot64_mod _ h1, rot64_bit _ _ (Nat.lt_of_lt_of_le h1 (Nat.sub_le _ _)) hj, rot62_mod _ hP,
    rot62_bit _ _ (Nat.lt_of_lt_of_le hP (Nat.sub_le _ _)) (Nat.mod_lt _ (by decide)),
    show ((j + 192) % 256 + 194) % 256 = (j + 130) % 256 by omega]

/-- `R'` (bit `q` = cell `225 q`) spread over `NC` copies: field bit `b + 11 j` holds cell `225 (b + 11 j)`. -/
theorem qGR (seed NC b j : Nat) (hs : seed < 2 ^ 32) (hj : b + 11 * j < 256 * NC) :
    (pack 256 (fun _ => 1) NC * pack 1 (fun j => gR seed (225 * j % 256)) 256).testBit (b + 11 * j) =
      cyc (initRowFor seed) (225 * b + 171 * j) := by
  have hg : ∀ i < 256, gR seed (225 * i % 256) < 2 ^ 1 := fun i _ => gR_lt2 _ _
  have hRlt : pack 1 (fun j => gR seed (225 * j % 256)) 256 < 2 ^ 256 := pack_lt 1 _ 256 hg
  rw [pack_mul, testBit_pack 256 (by decide) _ NC (fun _ _ => by rw [Nat.one_mul]; exact hRlt)]
  simp only [Nat.one_mul]
  have hq : (b + 11 * j) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hc : 225 * ((b + 11 * j) % 256) % 256 < 256 := Nat.mod_lt _ (by decide)
  have e := congrArg (fun x => x.testBit (225 * ((b + 11 * j) % 256) % 256)) (gR_row seed hs)
  rw [testBit_pack 1 (by decide) _ 256 (fun i _ => gR_lt2 seed i), testBit_encodeRow, Nat.div_one, Nat.mod_one,
    decide_eq_true hc, Bool.true_and] at e
  rw [decide_eq_true (show (b + 11 * j) / 256 < NC by omega), Bool.true_and,
    testBit_pack 1 (by decide) _ 256 hg, Nat.div_one, Nat.mod_one, decide_eq_true hq, Bool.true_and, e]
  unfold cyc
  congr 1
  omega

theorem iterRow_add (a : Nat) : ∀ b row, iterRow (a + b) row = iterRow a (iterRow b row) := by
  intro b
  induction b with
  | zero => intro row; rfl
  | succ b ih => intro row; show iterRow (a + b) (stepRow row) = _; rw [ih]; rfl

/-! ### Stage lemmas for masks over the whole frame (p1_F6's bare forms)

A mask may keep garbage fields below the valid window. A stage is then described by a bound, zero fields above the
frame and exact values on the valid fields `lo .. NF - 1` (`Q1ok`, `Q2ok`, `Q3ok`); each piece lemma returns the masked
product as `2^bo pack 11 F` with the next description of `F`. -/

def Q1ok (row : List Bool) (lo NF e : Nat) (f : Nat → Nat) : Prop :=
  (∀ i, f i ≤ 9) ∧ (∀ i, NF ≤ i → f i = 0) ∧
    (∀ i, lo ≤ i → i < NF → f i = (!cyc (iterRow 1 row) (118 + 171 * i + e)).toNat + 8)
def Q2ok (row : List Bool) (lo NF e : Nat) (f : Nat → Nat) : Prop :=
  (∀ i, f i ≤ 5) ∧ (∀ i, NF ≤ i → f i = 0) ∧
    (∀ i, lo ≤ i → i < NF → f i = (cyc (iterRow 2 row) (118 + 171 * i + e)).toNat +
      4 * (cyc (iterRow 2 row) (118 + 171 * i + e) && cyc (iterRow 2 row) (119 + 171 * i + e)).toNat)
def Q3ok (row : List Bool) (lo NF e : Nat) (f : Nat → Nat) : Prop :=
  (∀ i, f i ≤ 1) ∧ (∀ i, NF ≤ i → f i = 0) ∧
    (∀ i, lo ≤ i → i < NF → f i = (cyc (iterRow 4 row) (118 + 171 * i + e)).toNat)

theorem qKm_le (pat lo NF i : Nat) : qKm pat lo NF i ≤ pat := by
  unfold qKm; split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- P1 field values (complement piece, three taps). -/
theorem q1pt3 (row : List Bool) (hrow : row.length = 256) (GR b lo0 lov NF lo1 e0 e1 δ d0 d1 d2 pat o : Nat)
    (mf : Nat → Nat) (hGR : ∀ j, lov ≤ j → j + δ < NF → GR.testBit (b + 11 * j) = cyc row (118 + 171 * j + e0))
    (hlov : lo0 ≤ lov) (hlo : lov + δ + 6 ≤ lo1) (he : (e1 + 171 * δ + 1) % 256 = e0 % 256) (hmf : ∀ j, lo1 ≤ j + δ → mf j = 0)
    (hw : ∀ x y z : Bool, pat &&& (((2 ^ 11 - 1) ^^^ ((!z).toNat * d0 + (!y).toNat * d1 + (!x).toNat * d2)) >>> o) =
      (!rule110 x y z).toNat + 8) (i : Nat) (hi1 : lo1 ≤ i) (hi2 : i < NF) :
    pat &&& (((2 ^ 11 - 1) ^^^ qs δ (fun i => qzF b lo0 NF GR i * d0 + qs 3 (qzF b lo0 NF GR) i * d1 +
      qs 6 (qzF b lo0 NF GR) i * d2 + qs 9 (qzF b lo0 NF GR) i * 0 + qs 12 (qzF b lo0 NF GR) i * 0 + mf i) i) >>> o) =
      (!cyc (iterRow 1 row) (118 + 171 * i + e1)).toNat + 8 := by
  have h : lo1 ≤ i ∧ i < NF := ⟨hi1, hi2⟩
  · rw [qs_ge δ _ i (by omega)]
    try dsimp only
    rw [qs_ge 3 _ (i - δ) (by omega), qs_ge 6 _ (i - δ) (by omega), hmf (i - δ) (by omega)]
    have ev : ∀ j c, lov ≤ j → j + δ < NF → (118 + 171 * j + e0) % 256 = c % 256 →
        qzF b lo0 NF GR j = (!cyc row c).toNat := by
      intro j c h1 h2 hc; unfold qzF; rw [ite_eq_left ⟨by omega, by omega⟩, hGR j h1 h2, cyc_mod row _ _ hc]
    rw [ev (i - δ) (119 + 171 * i + e1) (by omega) (by omega) (by omega),
      ev (i - δ - 3) (118 + 171 * i + e1) (by omega) (by omega) (by omega),
      ev (i - δ - 6) (117 + 171 * i + e1) (by omega) (by omega) (by omega),
      cstep row hrow 0 1 (117 + 171 * i + e1) (118 + 171 * i + e1) (119 + 171 * i + e1) rfl (by omega) (by omega),
      show iterRow 0 row = row from rfl]
    simp only [Nat.mul_zero, Nat.add_zero]
    exact hw _ _ _

/-- S1 twin field values (four taps on `NOT y + 8` fields). -/
theorem q2pt3 (row : List Bool) (hrow : row.length = 256) (f : Nat → Nat) (NF lo1 lo2 e1 e2 δ d0 d1 d2 d3 pat o : Nat)
    (hf : Q1ok row lo1 NF e1 f) (hlo : lo1 + δ + 9 ≤ lo2) (he : (e2 + 171 * δ + 2) % 256 = e1 % 256)
    (hw : ∀ x y z w : Bool, pat &&& ((((!w).toNat + 8) * d0 + ((!z).toNat + 8) * d1 + ((!y).toNat + 8) * d2 +
      ((!x).toNat + 8) * d3) >>> o) = (rule110 x y z).toNat + 4 * (rule110 x y z && rule110 y z w).toNat) (i : Nat) (hi1 : lo2 ≤ i) (hi2 : i < NF) :
    pat &&& (qs δ (fun i => f i * d0 + qs 3 f i * d1 + qs 6 f i * d2 + qs 9 f i * d3 + qs 12 f i * 0) i >>> o) =
      (cyc (iterRow 2 row) (118 + 171 * i + e2)).toNat +
      4 * (cyc (iterRow 2 row) (118 + 171 * i + e2) && cyc (iterRow 2 row) (119 + 171 * i + e2)).toNat := by
  have h : lo2 ≤ i ∧ i < NF := ⟨hi1, hi2⟩
  · rw [qs_ge δ _ i (by omega)]
    try dsimp only
    rw [qs_ge 3 _ (i - δ) (by omega), qs_ge 6 _ (i - δ) (by omega), qs_ge 9 _ (i - δ) (by omega)]
    have ev : ∀ j c, lo1 ≤ j → j < NF → (118 + 171 * j + e1) % 256 = c % 256 →
        f j = (!cyc (iterRow 1 row) c).toNat + 8 := by
      intro j c h1 h2 hc; rw [hf.2.2 j h1 h2, cyc_mod _ _ _ hc]
    rw [ev (i - δ) (120 + 171 * i + e2) (by omega) (by omega) (by omega),
      ev (i - δ - 3) (119 + 171 * i + e2) (by omega) (by omega) (by omega),
      ev (i - δ - 6) (118 + 171 * i + e2) (by omega) (by omega) (by omega),
      ev (i - δ - 9) (117 + 171 * i + e2) (by omega) (by omega) (by omega)]
    rw [
      cstep row hrow 1 2 (117 + 171 * i + e2) (118 + 171 * i + e2) (119 + 171 * i + e2) rfl (by omega) (by omega),
      cstep row hrow 1 2 (118 + 171 * i + e2) (119 + 171 * i + e2) (120 + 171 * i + e2) rfl (by omega) (by omega)]
    simp only [Nat.mul_zero, Nat.add_zero]
    exact hw _ _ _ _

/-- Block B field values (five taps on the S1 twin's fields), its window stated on the 8 cells one step earlier. -/
theorem q3pt3 (row : List Bool) (hrow : row.length = 256) (f : Nat → Nat) (NF lo2 lo3 e2 e3 δ d0 d1 d2 d3 d4 pat o : Nat)
    (hf : Q2ok row lo2 NF e2 f) (hlo : lo2 + δ + 12 ≤ lo3) (he : (e3 + 171 * δ + 2) % 256 = e2 % 256)
    (hw : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Bool, pat &&& ((
      ((rule110 a4 a5 a6).toNat + 4 * (rule110 a4 a5 a6 && rule110 a5 a6 a7).toNat) * d0 +
      ((rule110 a3 a4 a5).toNat + 4 * (rule110 a3 a4 a5 && rule110 a4 a5 a6).toNat) * d1 +
      ((rule110 a2 a3 a4).toNat + 4 * (rule110 a2 a3 a4 && rule110 a3 a4 a5).toNat) * d2 +
      ((rule110 a1 a2 a3).toNat + 4 * (rule110 a1 a2 a3 && rule110 a2 a3 a4).toNat) * d3 +
      ((rule110 a0 a1 a2).toNat + 4 * (rule110 a0 a1 a2 && rule110 a1 a2 a3).toNat) * d4) >>> o) =
      (rule110 (rule110 (rule110 a0 a1 a2) (rule110 a1 a2 a3) (rule110 a2 a3 a4))
        (rule110 (rule110 a1 a2 a3) (rule110 a2 a3 a4) (rule110 a3 a4 a5))
        (rule110 (rule110 a2 a3 a4) (rule110 a3 a4 a5) (rule110 a4 a5 a6))).toNat) (i : Nat) (hi1 : lo3 ≤ i) (hi2 : i < NF) :
    pat &&& (qs δ (fun i => f i * d0 + qs 3 f i * d1 + qs 6 f i * d2 + qs 9 f i * d3 + qs 12 f i * d4) i >>> o) =
      (cyc (iterRow 4 row) (118 + 171 * i + e3)).toNat := by
  have h : lo3 ≤ i ∧ i < NF := ⟨hi1, hi2⟩
  · rw [qs_ge δ _ i (by omega)]
    try dsimp only
    rw [qs_ge 3 _ (i - δ) (by omega), qs_ge 6 _ (i - δ) (by omega), qs_ge 9 _ (i - δ) (by omega),
      qs_ge 12 _ (i - δ) (by omega)]
    have ev : ∀ j c c', lo2 ≤ j → j < NF → (118 + 171 * j + e2) % 256 = c % 256 →
        (119 + 171 * j + e2) % 256 = c' % 256 →
        f j = (cyc (iterRow 2 row) c).toNat + 4 * (cyc (iterRow 2 row) c && cyc (iterRow 2 row) c').toNat := by
      intro j c c' h1 h2 hc hc'; rw [hf.2.2 j h1 h2, cyc_mod _ _ _ hc, cyc_mod _ _ _ hc']
    rw [ev (i - δ) (120 + 171 * i + e3) (121 + 171 * i + e3) (by omega) (by omega) (by omega) (by omega),
      ev (i - δ - 3) (119 + 171 * i + e3) (120 + 171 * i + e3) (by omega) (by omega) (by omega) (by omega),
      ev (i - δ - 6) (118 + 171 * i + e3) (119 + 171 * i + e3) (by omega) (by omega) (by omega) (by omega),
      ev (i - δ - 9) (117 + 171 * i + e3) (118 + 171 * i + e3) (by omega) (by omega) (by omega) (by omega),
      ev (i - δ - 12) (116 + 171 * i + e3) (117 + 171 * i + e3) (by omega) (by omega) (by omega) (by omega)]
    rw [
      cstep row hrow 3 4 (117 + 171 * i + e3) (118 + 171 * i + e3) (119 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 2 3 (116 + 171 * i + e3) (117 + 171 * i + e3) (118 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 2 3 (117 + 171 * i + e3) (118 + 171 * i + e3) (119 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 2 3 (118 + 171 * i + e3) (119 + 171 * i + e3) (120 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 1 2 (115 + 171 * i + e3) (116 + 171 * i + e3) (117 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 1 2 (116 + 171 * i + e3) (117 + 171 * i + e3) (118 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 1 2 (117 + 171 * i + e3) (118 + 171 * i + e3) (119 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 1 2 (118 + 171 * i + e3) (119 + 171 * i + e3) (120 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 1 2 (119 + 171 * i + e3) (120 + 171 * i + e3) (121 + 171 * i + e3) rfl (by omega) (by omega),
      cstep row hrow 1 2 (120 + 171 * i + e3) (121 + 171 * i + e3) (122 + 171 * i + e3) rfl (by omega) (by omega)]
    exact hw _ _ _ _ _ _ _ _

/-- P1 on an OR-spread (complement form), mask `qKm 9 lom NF`, valid from `lo1`. -/
theorem qst1 (row : List Bool) (hrow : row.length = 256) (GR H b bo s o δ NP NF W lo0 lov lom lo1 e0 e1 m0 : Nat)
    (mf : Nat → Nat) (hrel : bo + 11 * δ = s + b + o) (ho : o ≤ 11) (hpat : 9 < 2 ^ (11 - o)) (hNP : NF + 12 ≤ NP)
    (hW : b + 11 * NF ≤ W) (hKW : bo + 11 * NF ≤ W + s + o) (hK0 : δ ≤ lom) (hlom : lom ≤ lo1)
    (hm : (69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132) - 1 = 2 ^ b * pack 11 mf NP + m0)
    (hm0 : m0 < 2 ^ b) (hmfb : ∀ j, mf j ≤ 1000) (hmf : ∀ j, lo1 ≤ j + δ → mf j = 0)
    (hlo : lov + δ + 6 ≤ lo1) (hlov : lo0 ≤ lov) (he : (e1 + 171 * δ + 1) % 256 = e0 % 256)
    (hGR : ∀ j, lov ≤ j → j + δ < NF → GR.testBit (b + 11 * j) = cyc row (118 + 171 * j + e0))
    (hw : ∀ x y z : Bool, 9 &&& (((2 ^ 11 - 1) ^^^ ((!z).toNat * 69 + (!y).toNat * 5 + (!x).toNat * 7)) >>> o) =
      (!rule110 x y z).toNat + 8) :
    ∃ F, (2 ^ bo * pack 11 (qKm 9 lom NF) NP &&& 2 ^ s * (69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132) *
      (2 ^ W * H + (2 ^ W - 1 - 2 ^ b * pack 11 (qzF b lo0 NF GR) NP)) = 2 ^ bo * pack 11 F NP) ∧ Q1ok row lo1 NF e1 F := by
  have hD1 : 1 ≤ 69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132 := by decide
  have hY : (69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132) * (2 ^ b * pack 11 (qzF b lo0 NF GR) NP) +
      (69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132) - 1 =
      2 ^ b * pack 11 (fun i => qzF b lo0 NF GR i * 69 + qs 3 (qzF b lo0 NF GR) i * 5 + qs 6 (qzF b lo0 NF GR) i * 7 +
        qs 9 (qzF b lo0 NF GR) i * 0 + qs 12 (qzF b lo0 NF GR) i * 0 + mf i) NP + m0 := by
    rw [Nat.add_sub_assoc hD1, hm, stencil11 b NP 69 5 7 0 0 _ (by omega)
      (fun i hi => by unfold qzF; rw [ite_eq_right (by omega)]), ← Nat.add_assoc, ← Nat.mul_add, pack_add]
  refine ⟨_, qcomplG b bo s o δ NP W (qKm 9 lom NF) _ _ H _ _ hrel hD1 (qzF_lt b lo0 NF NP GR W (by omega) hW) ho
    (qKm_lt 9 lom NF _ hpat) (fun i hi => qKm_out 9 lom NF i (by omega)) (fun i hi => qKm_out 9 lom NF i (by omega))
    (fun i => by
      try dsimp only
      have h0 := qzF_le b lo0 NF GR i
      have h3 := qs_le 3 _ 1 (qzF_le b lo0 NF GR) i
      have h6 := qs_le 6 _ 1 (qzF_le b lo0 NF GR) i
      have h1 := hmfb i
      exact Nat.lt_of_le_of_lt (show _ ≤ 1081 by omega) (by decide)) hm0 hY, ?_, ?_, ?_⟩
  · intro i; exact Nat.le_trans Nat.and_le_left (qKm_le 9 lom NF i)
  · intro i hi; dsimp only; rw [qKm_out 9 lom NF i (by omega), Nat.zero_and]
  · intro i h1 h2
    dsimp only
    rw [show qKm 9 lom NF i = 9 by unfold qKm; rw [ite_eq_left ⟨by omega, h2⟩]]
    exact q1pt3 row hrow GR b lo0 lov NF lo1 e0 e1 δ 69 5 7 9 o mf hGR hlov hlo he hmf hw i h1 h2

/-- The S1 twin as a plain piece, mask `qKm 5 lom NF`, valid from `lo2`. -/
theorem qst2 (row : List Bool) (hrow : row.length = 256) (f : Nat → Nat) (b bo s o δ NP NF lom lo1 lo2 e1 e2 : Nat)
    (hf : Q1ok row lo1 NF e1 f) (hrel : bo + 11 * δ = s + b + o) (ho : o ≤ 11) (hpat : 5 < 2 ^ (11 - o))
    (hNP : NF + 12 ≤ NP) (hK0 : δ ≤ lom) (hlom : lom ≤ lo2) (hlo : lo1 + δ + 9 ≤ lo2)
    (he : (e2 + 171 * δ + 2) % 256 = e1 % 256)
    (hw : ∀ x y z w : Bool, 5 &&& ((((!w).toNat + 8) * 24 + ((!z).toNat + 8) * 13 + ((!y).toNat + 8) * 21 +
      ((!x).toNat + 8) * 31) >>> o) = (rule110 x y z).toNat + 4 * (rule110 x y z && rule110 y z w).toNat) :
    ∃ F, (2 ^ bo * pack 11 (qKm 5 lom NF) NP &&& 2 ^ s * (24 + 13 * 2 ^ 33 + 21 * 2 ^ 66 + 31 * 2 ^ 99 + 0 * 2 ^ 132) *
      (2 ^ b * pack 11 f NP) = 2 ^ bo * pack 11 F NP) ∧ Q2ok row lo2 NF e2 F := by
  refine ⟨_, qpieceG b bo s o δ NP (qKm 5 lom NF) f _ _ hrel ho
    (stencil11 b NP 24 13 21 31 0 f (by omega) (fun i hi => hf.2.1 i (by omega)))
    (fun i => by
      try dsimp only
      have h0 := hf.1 i
      have h3 := qs_le 3 _ 9 hf.1 i
      have h6 := qs_le 6 _ 9 hf.1 i
      have h9 := qs_le 9 _ 9 hf.1 i
      exact Nat.lt_of_le_of_lt (show _ ≤ 801 by omega) (by decide))
    (qKm_lt 5 lom NF _ hpat) (fun i hi => qKm_out 5 lom NF i (by omega)), ?_, ?_, ?_⟩
  · intro i; exact Nat.le_trans Nat.and_le_left (qKm_le 5 lom NF i)
  · intro i hi; dsimp only; rw [qKm_out 5 lom NF i (by omega), Nat.zero_and]
  · intro i h1 h2
    dsimp only
    rw [show qKm 5 lom NF i = 5 by unfold qKm; rw [ite_eq_left ⟨by omega, h2⟩]]
    exact q2pt3 row hrow f NF lo1 lo2 e1 e2 δ 24 13 21 31 5 o hf hlo he hw i h1 h2

/-- Block B as a plain piece, mask `qKm 1 lom NF`, valid from `lo3`; also the raw product's cell bits (for an OR
boundary into a second block). -/
theorem qst3 (row : List Bool) (hrow : row.length = 256) (f : Nat → Nat) (b bo s o δ NP NF lom lo2 lo3 e2 e3 : Nat)
    (hf : Q2ok row lo2 NF e2 f) (hrel : bo + 11 * δ = s + b + o) (ho : o ≤ 11) (hpat : 1 < 2 ^ (11 - o))
    (hNP : NF + 12 ≤ NP) (hK0 : δ ≤ lom) (hlom : lom ≤ lo3) (hlo : lo2 + δ + 12 ≤ lo3)
    (he : (e3 + 171 * δ + 2) % 256 = e2 % 256)
    (hw : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Bool, 1 &&& ((
      ((rule110 a4 a5 a6).toNat + 4 * (rule110 a4 a5 a6 && rule110 a5 a6 a7).toNat) * 194 +
      ((rule110 a3 a4 a5).toNat + 4 * (rule110 a3 a4 a5 && rule110 a4 a5 a6).toNat) * 87 +
      ((rule110 a2 a3 a4).toNat + 4 * (rule110 a2 a3 a4 && rule110 a3 a4 a5).toNat) * 70 +
      ((rule110 a1 a2 a3).toNat + 4 * (rule110 a1 a2 a3 && rule110 a2 a3 a4).toNat) * 35 +
      ((rule110 a0 a1 a2).toNat + 4 * (rule110 a0 a1 a2 && rule110 a1 a2 a3).toNat) * 2) >>> o) =
      (rule110 (rule110 (rule110 a0 a1 a2) (rule110 a1 a2 a3) (rule110 a2 a3 a4))
        (rule110 (rule110 a1 a2 a3) (rule110 a2 a3 a4) (rule110 a3 a4 a5))
        (rule110 (rule110 a2 a3 a4) (rule110 a3 a4 a5) (rule110 a4 a5 a6))).toNat) :
    ∃ F, (2 ^ bo * pack 11 (qKm 1 lom NF) NP &&& 2 ^ s * (194 + 87 * 2 ^ 33 + 70 * 2 ^ 66 + 35 * 2 ^ 99 + 2 * 2 ^ 132) *
      (2 ^ b * pack 11 f NP) = 2 ^ bo * pack 11 F NP) ∧ Q3ok row lo3 NF e3 F ∧
      (∀ j, lo3 ≤ j → j < NF → (2 ^ s * (194 + 87 * 2 ^ 33 + 70 * 2 ^ 66 + 35 * 2 ^ 99 + 2 * 2 ^ 132) *
        (2 ^ b * pack 11 f NP)).testBit (bo + 11 * j) = cyc (iterRow 4 row) (118 + 171 * j + e3)) := by
  have heq := qpieceG b bo s o δ NP (qKm 1 lom NF) f _ _ hrel ho
    (stencil11 b NP 194 87 70 35 2 f (by omega) (fun i hi => hf.2.1 i (by omega)))
    (fun i => by
      try dsimp only
      have h0 := hf.1 i
      have h3 := qs_le 3 _ 5 hf.1 i
      have h6 := qs_le 6 _ 5 hf.1 i
      have h9 := qs_le 9 _ 5 hf.1 i
      have h12 := qs_le 12 _ 5 hf.1 i
      exact Nat.lt_of_le_of_lt (show _ ≤ 1940 by omega) (by decide))
    (qKm_lt 1 lom NF _ hpat) (fun i hi => qKm_out 1 lom NF i (by omega))
  have hval : ∀ i, lo3 ≤ i → i < NF → qKm 1 lom NF i &&& (qs δ (fun i => f i * 194 + qs 3 f i * 87 + qs 6 f i * 70 +
      qs 9 f i * 35 + qs 12 f i * 2) i >>> o) = (cyc (iterRow 4 row) (118 + 171 * i + e3)).toNat := by
    intro i h1 h2
    rw [show qKm 1 lom NF i = 1 by unfold qKm; rw [ite_eq_left ⟨by omega, h2⟩]]
    exact q3pt3 row hrow f NF lo2 lo3 e2 e3 δ 194 87 70 35 2 1 o hf hlo he hw i h1 h2
  have hFb : ∀ i, qKm 1 lom NF i &&& (qs δ (fun i => f i * 194 + qs 3 f i * 87 + qs 6 f i * 70 +
      qs 9 f i * 35 + qs 12 f i * 2) i >>> o) ≤ 1 := fun i => Nat.le_trans Nat.and_le_left (qKm_le 1 lom NF i)
  refine ⟨_, heq, ⟨hFb, fun i hi => by dsimp only; rw [qKm_out 1 lom NF i (by omega), Nat.zero_and], hval⟩, ?_⟩
  intro j h1 h2
  have hK1 : ∀ i, qKm 1 lom NF i < 2 ^ 11 := fun i => Nat.lt_of_le_of_lt (qKm_le 1 lom NF i) (by decide)
  have hF1 : ∀ i, qKm 1 lom NF i &&& (qs δ (fun i => f i * 194 + qs 3 f i * 87 + qs 6 f i * 70 +
      qs 9 f i * 35 + qs 12 f i * 2) i >>> o) < 2 ^ 11 := fun i => Nat.lt_of_le_of_lt (hFb i) (by decide)
  have e := congrArg (fun x => x.testBit (bo + 11 * j + 0)) heq
  rw [Nat.testBit_and, tb_frame0 bo NP _ hK1 j 0 (by decide), tb_frame0 bo NP _ hF1 j 0 (by decide), Nat.add_zero,
    hval j h1 h2, show qKm 1 lom NF j = 1 by unfold qKm; rw [ite_eq_left ⟨by omega, h2⟩], tbt, decide_eq_true (show j < NP by omega)] at e
  simpa using e

/-- The read-out of a final frame (cell bits of `F` at base `bF`, `Q3ok`): `KR` is 8 copies at 32-bit spacing from bit `eK`,
and `TR` keeps exactly the bits `bF + eK + 11 I c + 32 M c`, one per cell `c`. -/
theorem qreadoutF (row : List Bool) (hrow : row.length = 256) (F : Nat → Nat) (TR KR bF eK NF NP lo3 e3 L : Nat)
    (I M : Nat → Nat) (hF : Q3ok row lo3 NF e3 F)
    (hKR : KR = 2 ^ eK * pack 32 (fun _ => 1) 8) (hTRlt : TR < 2 ^ (256 * L))
    (hTR : ∀ w, w < L → ∀ c, c < 256 → TR.testBit (256 * w + c) = decide (256 * w + c = bF + eK + 11 * I c + 32 * M c))
    (htab : ∀ c, c < 256 → (bF + eK + 11 * I c + 32 * M c) % 256 = c ∧ bF + eK + 11 * I c + 32 * M c < 256 * L ∧
      M c < 8 ∧ lo3 ≤ I c ∧ I c < NF ∧ (118 + 171 * I c + e3) % 256 = c) (hNF : NF ≤ NP) :
    (TR &&& KR * (2 ^ bF * pack 11 (F) NP)) % (2 ^ 256 - 1) = encodeRow (iterRow 4 row) := by
  have hf3' : ∀ i, F i < 2 ^ 11 := fun i => Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (hF.1 i)) (by decide)
  have hX : ∀ p, (2 ^ bF * pack 11 (F) NP).testBit p = true → bF ≤ p ∧ (p - bF) % 11 = 0 := by
    intro p hp
    by_cases h54 : bF ≤ p
    · obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < 11 ∧ p = bF + 11 * i + j :=
        ⟨(p - bF) / 11, (p - bF) % 11, Nat.mod_lt _ (show 11 > 0 by decide), by omega⟩
      rw [tb_frame0 bF NP _ hf3' i j hj] at hp
      by_cases hj0 : j = 0
      · subst hj0; omega
      · have h2 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (show 2 > 0 by decide) (show 1 ≤ j by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (hF.1 i)) h2), Bool.and_false] at hp
        exact absurd hp (by decide)
    · rw [tb_low bF p _ (by omega)] at hp; exact absurd hp (by decide)
  have hcp := tb_copies (2 ^ bF * pack 11 (F) NP) (fun p d hd1 hd2 hp => by
    cases h : (2 ^ bF * pack 11 (F) NP).testBit (p + 32 * d)
    · rfl
    · have h1 := hX p hp
      have h2 := hX _ h
      omega) 8 (Nat.le_refl _)
  have hE : encodeRow (iterRow 4 row) < 2 ^ 256 - 1 := ones_lt row hrow 1
  refine ro_mod _ _ L (fun c => bF + eK + 11 * I c + 32 * M c) (Nat.lt_of_le_of_lt Nat.and_le_left hTRlt)
    (fun c hc => ⟨(htab c hc).1, (htab c hc).2.1⟩) (fun c hc w => ?_) hE
  obtain ⟨hP1, hP2, hM, hI1, hI2, hIc⟩ := htab c hc
  rw [Nat.testBit_and]
  by_cases hw : 256 * w + c < 256 * L
  · rw [hTR w (by omega) c hc]
    by_cases hpc : 256 * w + c = bF + eK + 11 * I c + 32 * M c
    · rw [decide_eq_true hpc, decide_eq_true hpc.symm, Bool.true_and, Bool.true_and, hpc, hKR, Nat.mul_assoc,
        Nat.testBit_two_pow_mul, Nat.mul_comm (pack 32 (fun _ => 1) 8)]
      have key : ∀ m, m < 8 → 32 * m ≤ bF + eK + 11 * I c + 32 * M c - eK →
          (2 ^ bF * pack 11 (F) NP).testBit (bF + eK + 11 * I c + 32 * M c - eK - 32 * m) = true →
          m = M c := by
        intro m hm h1 h2
        have := hX _ h2
        omega
      have e1 : bF + eK + 11 * I c + 32 * M c - eK - 32 * M c = bF + 11 * I c + 0 := by omega
      have hcell : (2 ^ bF * pack 11 (F) NP).testBit (bF + 11 * I c + 0) =
          (encodeRow (iterRow 4 row)).testBit c := by
        rw [tb_frame0 bF NP _ hf3' (I c) 0 (by decide), decide_eq_true (show I c < NP by omega), Bool.true_and,
          testBit_encodeRow]
        rw [hF.2.2 (I c) hI1 hI2, tbt, decide_eq_true rfl, Bool.true_and, cyc_mod _ _ c (by rw [hIc, Nat.mod_eq_of_lt hc])]
        unfold cyc
        rw [Nat.mod_eq_of_lt hc]
      rw [decide_eq_true (show bF + eK + 11 * I c + 32 * M c ≥ eK by omega), Bool.true_and, ← hcell]
      apply Bool.eq_iff_iff.mpr
      rw [hcp]
      constructor
      · rintro ⟨m, hm, h1, h2⟩
        have := key m hm h1 h2
        subst this
        rwa [e1] at h2
      · intro h
        exact ⟨M c, hM, by omega, by rwa [e1]⟩
    · rw [decide_eq_false hpc, decide_eq_false (Ne.symm hpc)]
      simp
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hTRlt (Nat.pow_le_pow_right (by decide) (by omega))),
      decide_eq_false (show ¬ bF + eK + 11 * I c + 32 * M c = 256 * w + c by omega)]
    simp


/-! ### Design Z (r20ca b11, f16): the `t = 4` and `t = 8` tails scaled by `2^64` on plain field bases 1 and 5

Every tail literal is `2^64` times a plain literal (`z64_or`, `z64_and`, `z64_or2` pull the factor through `lor`, `land`
and the products), so every tail value before the read-out is a multiple of `2^64`. The plain frame has field `i` at bit
`b + 11 i` with `b = 1` (`t = 4`) and `b = 5` (`t = 8`), so the spread holds cell `225 b + 171 i`, and `J` and the `t = 8`
boundary mask have ones up to the top of the copies (`2^3328`, `2^3584`). At `b = 1` the split of `D - 1` puts `3` into
field 6, so P1 is exact from field 7 only; the read-out still uses field 27, whose cone ends in P1 field 6. That field
keeps the form 8 or 9 (`qst1w`), so the S1 twin at field 15 is the twin of some cell in place of the leftmost one
(`Q2w`, `qst2w`), and block B never depends on that cell (`qb_free`, `qst3w`). The `t = 4` generator multiplier is
`Gm + 2^16704` (`genU_top`: the A mask lies below bit 16704). -/

theorem z64_or (a b r : Nat) : 2 ^ 64 * a ||| 2 ^ 64 * b * r = 2 ^ 64 * (a ||| b * r) := by
  rw [Nat.mul_assoc]
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_or, Nat.testBit_two_pow_mul]
  cases decide (j ≥ 64) <;> simp

theorem z64_or2 (k p x : Nat) : 2 ^ 64 * k ||| p * (2 ^ 64 * x) = 2 ^ 64 * (k ||| p * x) := by
  rw [Nat.mul_left_comm p (2 ^ 64) x]
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_or, Nat.testBit_two_pow_mul]
  cases decide (j ≥ 64) <;> simp

theorem z64_and (k p x : Nat) : 2 ^ 64 * k &&& p * (2 ^ 64 * x) = 2 ^ 64 * (k &&& p * x) := by
  rw [Nat.mul_left_comm p (2 ^ 64) x, land_two_pow_mul]

theorem z64_b (a c P : Nat) (h : c = 64 + a) : 2 ^ 64 * (2 ^ a * P) = 2 ^ c * P := by
  rw [h, Nat.pow_add, Nat.mul_assoc]

/-- A multiplier bit above the A mask is inert: `Gm + 2^K` adds `2^K n` to the lane sum, above every mask bit. -/
theorem genU_top (Ct Gm MaA MaY Mu Vm K n : Nat) (hM : MaA < 2 ^ K) :
    genU Ct (Gm + 2 ^ K) MaA MaY Mu Vm n = genU Ct Gm MaA MaY Mu Vm n := by
  have key : MaA &&& ((Ct + (Gm + 2 ^ K) * n) ^^^ 65536 * (Ct + (Gm + 2 ^ K) * n)) =
      MaA &&& ((Ct + Gm * n) ^^^ 65536 * (Ct + Gm * n)) := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hj : j < K
    · have e1 : ∀ x y : Nat, (x + 2 ^ K * y).testBit j = x.testBit j := by
        intro x y
        have h := Nat.testBit_mod_two_pow (x + 2 ^ K * y) K j
        rw [Nat.add_mul_mod_self_left, Nat.testBit_mod_two_pow] at h
        simpa [hj] using h.symm
      rw [Nat.testBit_xor, Nat.testBit_xor,
        show Ct + (Gm + 2 ^ K) * n = (Ct + Gm * n) + 2 ^ K * n by rw [Nat.add_mul, Nat.add_assoc],
        Nat.mul_add 65536 (Ct + Gm * n) (2 ^ K * n), Nat.mul_left_comm 65536 (2 ^ K) n, e1, e1]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) (by omega))),
        Bool.false_and, Bool.false_and]
  unfold genU
  simp only [p_add, p_mul, p_land, p_xor, p_mod, p_sub, p_shl]
  rw [key]

/-- The S1 twin with some cell `x` in place of the leftmost cell of its window. -/
def Q2w (row : List Bool) (lo NF e : Nat) (f : Nat → Nat) : Prop :=
  ∀ i, lo ≤ i → i < NF → ∃ x : Bool, f i =
    (rule110 x (cyc (iterRow 1 row) (118 + 171 * i + e)) (cyc (iterRow 1 row) (119 + 171 * i + e))).toNat +
    4 * (rule110 x (cyc (iterRow 1 row) (118 + 171 * i + e)) (cyc (iterRow 1 row) (119 + 171 * i + e)) &&
      cyc (iterRow 2 row) (119 + 171 * i + e)).toNat

/-- Two steps on one-step images never depend on the leftmost of the 8 cells. -/
theorem qb_free : ∀ a0 b0 a1 a2 a3 a4 a5 a6 : Bool,
    rule110 (rule110 (rule110 a0 a1 a2) (rule110 a1 a2 a3) (rule110 a2 a3 a4))
      (rule110 (rule110 a1 a2 a3) (rule110 a2 a3 a4) (rule110 a3 a4 a5))
      (rule110 (rule110 a2 a3 a4) (rule110 a3 a4 a5) (rule110 a4 a5 a6)) =
    rule110 (rule110 (rule110 b0 a1 a2) (rule110 a1 a2 a3) (rule110 a2 a3 a4))
      (rule110 (rule110 a1 a2 a3) (rule110 a2 a3 a4) (rule110 a3 a4 a5))
      (rule110 (rule110 a2 a3 a4) (rule110 a3 a4 a5) (rule110 a4 a5 a6)) := by decide

/-- A P1 field that sees at most 3 of `D - 1` keeps the form 8 or 9. -/
theorem qp1_weak : ∀ a < 2, ∀ b < 2, ∀ c < 2, ∀ m < 4,
    9 &&& (((2 ^ 11 - 1) ^^^ (a * 69 + b * 5 + c * 7 + m)) >>> 2) = 8 ∨
    9 &&& (((2 ^ 11 - 1) ^^^ (a * 69 + b * 5 + c * 7 + m)) >>> 2) = 9 := by decide

/-- `qst1` with fields of `D - 1` up to 1900 and one more fact: every field from `low` is 8 or 9. -/
theorem qst1w (row : List Bool) (hrow : row.length = 256) (GR H b bo s o δ NP NF W lo0 lov lom lo1 e0 e1 m0 low : Nat)
    (mf : Nat → Nat) (hrel : bo + 11 * δ = s + b + o) (ho : o ≤ 11) (hpat : 9 < 2 ^ (11 - o)) (hNP : NF + 12 ≤ NP)
    (hW : b + 11 * NF ≤ W) (hKW : bo + 11 * NF ≤ W + s + o) (hK0 : δ ≤ lom) (hlom : lom ≤ lo1)
    (hm : (69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132) - 1 = 2 ^ b * pack 11 mf NP + m0)
    (hm0 : m0 < 2 ^ b) (hmfb : ∀ j, mf j ≤ 1900) (hmf : ∀ j, lo1 ≤ j + δ → mf j = 0)
    (hlo : lov + δ + 6 ≤ lo1) (hlov : lo0 ≤ lov) (he : (e1 + 171 * δ + 1) % 256 = e0 % 256)
    (hGR : ∀ j, lov ≤ j → j + δ < NF → GR.testBit (b + 11 * j) = cyc row (118 + 171 * j + e0))
    (hw : ∀ x y z : Bool, 9 &&& (((2 ^ 11 - 1) ^^^ ((!z).toNat * 69 + (!y).toNat * 5 + (!x).toNat * 7)) >>> o) =
      (!rule110 x y z).toNat + 8)
    (hlow : lom ≤ low) (hmfl : ∀ j, low ≤ j + δ → mf j < 4)
    (hw2 : ∀ a < 2, ∀ b' < 2, ∀ c < 2, ∀ m < 4,
      9 &&& (((2 ^ 11 - 1) ^^^ (a * 69 + b' * 5 + c * 7 + m)) >>> o) = 8 ∨
      9 &&& (((2 ^ 11 - 1) ^^^ (a * 69 + b' * 5 + c * 7 + m)) >>> o) = 9) :
    ∃ F, (2 ^ bo * pack 11 (qKm 9 lom NF) NP &&& 2 ^ s * (69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132) *
      (2 ^ W * H + (2 ^ W - 1 - 2 ^ b * pack 11 (qzF b lo0 NF GR) NP)) = 2 ^ bo * pack 11 F NP) ∧ Q1ok row lo1 NF e1 F ∧
      (∀ i, low ≤ i → i < NF → F i = 8 ∨ F i = 9) := by
  have hD1 : 1 ≤ 69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132 := by decide
  have hY : (69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132) * (2 ^ b * pack 11 (qzF b lo0 NF GR) NP) +
      (69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132) - 1 =
      2 ^ b * pack 11 (fun i => qzF b lo0 NF GR i * 69 + qs 3 (qzF b lo0 NF GR) i * 5 + qs 6 (qzF b lo0 NF GR) i * 7 +
        qs 9 (qzF b lo0 NF GR) i * 0 + qs 12 (qzF b lo0 NF GR) i * 0 + mf i) NP + m0 := by
    rw [Nat.add_sub_assoc hD1, hm, stencil11 b NP 69 5 7 0 0 _ (by omega)
      (fun i hi => by unfold qzF; rw [ite_eq_right (by omega)]), ← Nat.add_assoc, ← Nat.mul_add, pack_add]
  refine ⟨_, qcomplG b bo s o δ NP W (qKm 9 lom NF) _ _ H _ _ hrel hD1 (qzF_lt b lo0 NF NP GR W (by omega) hW) ho
    (qKm_lt 9 lom NF _ hpat) (fun i hi => qKm_out 9 lom NF i (by omega)) (fun i hi => qKm_out 9 lom NF i (by omega))
    (fun i => by
      try dsimp only
      have h0 := qzF_le b lo0 NF GR i
      have h3 := qs_le 3 _ 1 (qzF_le b lo0 NF GR) i
      have h6 := qs_le 6 _ 1 (qzF_le b lo0 NF GR) i
      have h1 := hmfb i
      exact Nat.lt_of_le_of_lt (show _ ≤ 1981 by omega) (by decide)) hm0 hY, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i; exact Nat.le_trans Nat.and_le_left (qKm_le 9 lom NF i)
  · intro i hi; dsimp only; rw [qKm_out 9 lom NF i (by omega), Nat.zero_and]
  · intro i h1 h2
    dsimp only
    rw [show qKm 9 lom NF i = 9 by unfold qKm; rw [ite_eq_left ⟨by omega, h2⟩]]
    exact q1pt3 row hrow GR b lo0 lov NF lo1 e0 e1 δ 69 5 7 9 o mf hGR hlov hlo he hmf hw i h1 h2
  · intro i h1 h2
    try dsimp only
    rw [show qKm 9 lom NF i = 9 by unfold qKm; rw [ite_eq_left ⟨by omega, h2⟩], qs_ge δ _ i (by omega)]
    try dsimp only
    have ha := qzF_le b lo0 NF GR (i - δ)
    have hb := qs_le 3 _ 1 (qzF_le b lo0 NF GR) (i - δ)
    have hc := qs_le 6 _ 1 (qzF_le b lo0 NF GR) (i - δ)
    have hm4 := hmfl (i - δ) (by omega)
    simp only [Nat.mul_zero, Nat.add_zero]
    exact hw2 _ (by omega) _ (by omega) _ (by omega) _ hm4

/-- S1 twin field values when the leftmost P1 field is only known to be 8 or 9. -/
theorem q2ptw (row : List Bool) (hrow : row.length = 256) (f : Nat → Nat) (NF lo1 low lo2 e1 e2 δ d0 d1 d2 d3 pat o : Nat)
    (hf : Q1ok row lo1 NF e1 f) (hfw : ∀ i, low ≤ i → i < NF → f i = 8 ∨ f i = 9)
    (hlo : lo1 + δ + 6 ≤ lo2) (hlow : low + δ + 9 ≤ lo2) (he : (e2 + 171 * δ + 2) % 256 = e1 % 256)
    (hw : ∀ x y z w : Bool, pat &&& ((((!w).toNat + 8) * d0 + ((!z).toNat + 8) * d1 + ((!y).toNat + 8) * d2 +
      ((!x).toNat + 8) * d3) >>> o) = (rule110 x y z).toNat + 4 * (rule110 x y z && rule110 y z w).toNat)
    (i : Nat) (hi1 : lo2 ≤ i) (hi2 : i < NF) :
    ∃ x : Bool, pat &&& (qs δ (fun i => f i * d0 + qs 3 f i * d1 + qs 6 f i * d2 + qs 9 f i * d3 + qs 12 f i * 0) i >>> o) =
      (rule110 x (cyc (iterRow 1 row) (118 + 171 * i + e2)) (cyc (iterRow 1 row) (119 + 171 * i + e2))).toNat +
      4 * (rule110 x (cyc (iterRow 1 row) (118 + 171 * i + e2)) (cyc (iterRow 1 row) (119 + 171 * i + e2)) &&
        cyc (iterRow 2 row) (119 + 171 * i + e2)).toNat := by
  rw [qs_ge δ _ i (by omega)]
  try dsimp only
  rw [qs_ge 3 _ (i - δ) (by omega), qs_ge 6 _ (i - δ) (by omega), qs_ge 9 _ (i - δ) (by omega)]
  have ev : ∀ j c, lo1 ≤ j → j < NF → (118 + 171 * j + e1) % 256 = c % 256 →
      f j = (!cyc (iterRow 1 row) c).toNat + 8 := by
    intro j c h1 h2 hc; rw [hf.2.2 j h1 h2, cyc_mod _ _ _ hc]
  rw [ev (i - δ) (120 + 171 * i + e2) (by omega) (by omega) (by omega),
    ev (i - δ - 3) (119 + 171 * i + e2) (by omega) (by omega) (by omega),
    ev (i - δ - 6) (118 + 171 * i + e2) (by omega) (by omega) (by omega),
    cstep row hrow 1 2 (118 + 171 * i + e2) (119 + 171 * i + e2) (120 + 171 * i + e2) rfl (by omega) (by omega)]
  simp only [Nat.mul_zero, Nat.add_zero]
  rcases hfw (i - δ - 9) (by omega) (by omega) with h | h
  · have h' : f (i - δ - 9) = (!true).toNat + 8 := h
    rw [h']; exact ⟨true, hw true _ _ _⟩
  · have h' : f (i - δ - 9) = (!false).toNat + 8 := h
    rw [h']; exact ⟨false, hw false _ _ _⟩

/-- `qst2` with the 8-or-9 fields of `qst1w`: also the twin with a free leftmost cell from `lo2w`. -/
theorem qst2w (row : List Bool) (hrow : row.length = 256) (f : Nat → Nat) (b bo s o δ NP NF lom lo1 low lo2 lo2w e1 e2 : Nat)
    (hf : Q1ok row lo1 NF e1 f) (hfw : ∀ i, low ≤ i → i < NF → f i = 8 ∨ f i = 9)
    (hrel : bo + 11 * δ = s + b + o) (ho : o ≤ 11) (hpat : 5 < 2 ^ (11 - o))
    (hNP : NF + 12 ≤ NP) (hK0 : δ ≤ lom) (hlom : lom ≤ lo2) (hlo : lo1 + δ + 9 ≤ lo2)
    (hlomw : lom ≤ lo2w) (hlow1 : lo1 + δ + 6 ≤ lo2w) (hlow2 : low + δ + 9 ≤ lo2w)
    (he : (e2 + 171 * δ + 2) % 256 = e1 % 256)
    (hw : ∀ x y z w : Bool, 5 &&& ((((!w).toNat + 8) * 24 + ((!z).toNat + 8) * 13 + ((!y).toNat + 8) * 21 +
      ((!x).toNat + 8) * 31) >>> o) = (rule110 x y z).toNat + 4 * (rule110 x y z && rule110 y z w).toNat) :
    ∃ F, (2 ^ bo * pack 11 (qKm 5 lom NF) NP &&& 2 ^ s * (24 + 13 * 2 ^ 33 + 21 * 2 ^ 66 + 31 * 2 ^ 99 + 0 * 2 ^ 132) *
      (2 ^ b * pack 11 f NP) = 2 ^ bo * pack 11 F NP) ∧ Q2ok row lo2 NF e2 F ∧ Q2w row lo2w NF e2 F := by
  refine ⟨_, qpieceG b bo s o δ NP (qKm 5 lom NF) f _ _ hrel ho
    (stencil11 b NP 24 13 21 31 0 f (by omega) (fun i hi => hf.2.1 i (by omega)))
    (fun i => by
      try dsimp only
      have h0 := hf.1 i
      have h3 := qs_le 3 _ 9 hf.1 i
      have h6 := qs_le 6 _ 9 hf.1 i
      have h9 := qs_le 9 _ 9 hf.1 i
      exact Nat.lt_of_le_of_lt (show _ ≤ 801 by omega) (by decide))
    (qKm_lt 5 lom NF _ hpat) (fun i hi => qKm_out 5 lom NF i (by omega)), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i; exact Nat.le_trans Nat.and_le_left (qKm_le 5 lom NF i)
  · intro i hi; dsimp only; rw [qKm_out 5 lom NF i (by omega), Nat.zero_and]
  · intro i h1 h2
    dsimp only
    rw [show qKm 5 lom NF i = 5 by unfold qKm; rw [ite_eq_left ⟨by omega, h2⟩]]
    exact q2pt3 row hrow f NF lo1 lo2 e1 e2 δ 24 13 21 31 5 o hf hlo he hw i h1 h2
  · unfold Q2w
    intro i h1 h2
    try dsimp only
    rw [show qKm 5 lom NF i = 5 by unfold qKm; rw [ite_eq_left ⟨by omega, h2⟩]]
    exact q2ptw row hrow f NF lo1 low lo2w e1 e2 δ 24 13 21 31 5 o hf hfw hlow1 hlow2 he hw i h1 h2

/-- Block B field values when the leftmost twin has a free leftmost cell (`qb_free`). -/
theorem q3ptw (row : List Bool) (hrow : row.length = 256) (f : Nat → Nat) (NF lo2 lo2w lo3 e2 e3 δ d0 d1 d2 d3 d4 pat o : Nat)
    (hf : Q2ok row lo2 NF e2 f) (hfw : Q2w row lo2w NF e2 f) (hlo : lo2 + δ + 9 ≤ lo3) (hlow : lo2w + δ + 12 ≤ lo3)
    (he : (e3 + 171 * δ + 2) % 256 = e2 % 256)
    (hw : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Bool, pat &&& ((
      ((rule110 a4 a5 a6).toNat + 4 * (rule110 a4 a5 a6 && rule110 a5 a6 a7).toNat) * d0 +
      ((rule110 a3 a4 a5).toNat + 4 * (rule110 a3 a4 a5 && rule110 a4 a5 a6).toNat) * d1 +
      ((rule110 a2 a3 a4).toNat + 4 * (rule110 a2 a3 a4 && rule110 a3 a4 a5).toNat) * d2 +
      ((rule110 a1 a2 a3).toNat + 4 * (rule110 a1 a2 a3 && rule110 a2 a3 a4).toNat) * d3 +
      ((rule110 a0 a1 a2).toNat + 4 * (rule110 a0 a1 a2 && rule110 a1 a2 a3).toNat) * d4) >>> o) =
      (rule110 (rule110 (rule110 a0 a1 a2) (rule110 a1 a2 a3) (rule110 a2 a3 a4))
        (rule110 (rule110 a1 a2 a3) (rule110 a2 a3 a4) (rule110 a3 a4 a5))
        (rule110 (rule110 a2 a3 a4) (rule110 a3 a4 a5) (rule110 a4 a5 a6))).toNat) (i : Nat) (hi1 : lo3 ≤ i) (hi2 : i < NF) :
    pat &&& (qs δ (fun i => f i * d0 + qs 3 f i * d1 + qs 6 f i * d2 + qs 9 f i * d3 + qs 12 f i * d4) i >>> o) =
      (cyc (iterRow 4 row) (118 + 171 * i + e3)).toNat := by
  rw [qs_ge δ _ i (by omega)]
  try dsimp only
  rw [qs_ge 3 _ (i - δ) (by omega), qs_ge 6 _ (i - δ) (by omega), qs_ge 9 _ (i - δ) (by omega),
    qs_ge 12 _ (i - δ) (by omega)]
  have ev : ∀ j c c', lo2 ≤ j → j < NF → (118 + 171 * j + e2) % 256 = c % 256 →
      (119 + 171 * j + e2) % 256 = c' % 256 →
      f j = (cyc (iterRow 2 row) c).toNat + 4 * (cyc (iterRow 2 row) c && cyc (iterRow 2 row) c').toNat := by
    intro j c c' h1 h2 hc hc'; rw [hf.2.2 j h1 h2, cyc_mod _ _ _ hc, cyc_mod _ _ _ hc']
  obtain ⟨x, hx⟩ := hfw (i - δ - 12) (by omega) (by omega)
  rw [ev (i - δ) (120 + 171 * i + e3) (121 + 171 * i + e3) (by omega) (by omega) (by omega) (by omega),
    ev (i - δ - 3) (119 + 171 * i + e3) (120 + 171 * i + e3) (by omega) (by omega) (by omega) (by omega),
    ev (i - δ - 6) (118 + 171 * i + e3) (119 + 171 * i + e3) (by omega) (by omega) (by omega) (by omega),
    ev (i - δ - 9) (117 + 171 * i + e3) (118 + 171 * i + e3) (by omega) (by omega) (by omega) (by omega), hx,
    cyc_mod (iterRow 1 row) (118 + 171 * (i - δ - 12) + e2) (116 + 171 * i + e3) (by omega),
    cyc_mod (iterRow 1 row) (119 + 171 * (i - δ - 12) + e2) (117 + 171 * i + e3) (by omega),
    cyc_mod (iterRow 2 row) (119 + 171 * (i - δ - 12) + e2) (117 + 171 * i + e3) (by omega)]
  rw [
    cstep row hrow 3 4 (117 + 171 * i + e3) (118 + 171 * i + e3) (119 + 171 * i + e3) rfl (by omega) (by omega),
    cstep row hrow 2 3 (116 + 171 * i + e3) (117 + 171 * i + e3) (118 + 171 * i + e3) rfl (by omega) (by omega),
    cstep row hrow 2 3 (117 + 171 * i + e3) (118 + 171 * i + e3) (119 + 171 * i + e3) rfl (by omega) (by omega),
    cstep row hrow 2 3 (118 + 171 * i + e3) (119 + 171 * i + e3) (120 + 171 * i + e3) rfl (by omega) (by omega),
    cstep row hrow 1 2 (115 + 171 * i + e3) (116 + 171 * i + e3) (117 + 171 * i + e3) rfl (by omega) (by omega),
    cstep row hrow 1 2 (116 + 171 * i + e3) (117 + 171 * i + e3) (118 + 171 * i + e3) rfl (by omega) (by omega),
    cstep row hrow 1 2 (117 + 171 * i + e3) (118 + 171 * i + e3) (119 + 171 * i + e3) rfl (by omega) (by omega),
    cstep row hrow 1 2 (118 + 171 * i + e3) (119 + 171 * i + e3) (120 + 171 * i + e3) rfl (by omega) (by omega),
    cstep row hrow 1 2 (119 + 171 * i + e3) (120 + 171 * i + e3) (121 + 171 * i + e3) rfl (by omega) (by omega),
    cstep row hrow 1 2 (120 + 171 * i + e3) (121 + 171 * i + e3) (122 + 171 * i + e3) rfl (by omega) (by omega)]
  rw [qb_free (cyc (iterRow 1 row) (115 + 171 * i + e3)) x]
  exact hw x _ _ _ _ _ _ _

/-- Block B as a plain piece when the twin fields `lo2w .. lo2 - 1` have a free leftmost cell: valid from `lo3` with
`lo2 + 9 ≤ lo3` (three fields earlier than `qst3`). -/
theorem qst3w (row : List Bool) (hrow : row.length = 256) (f : Nat → Nat) (b bo s o δ NP NF lom lo2 lo2w lo3 e2 e3 : Nat)
    (hf : Q2ok row lo2 NF e2 f) (hfw : Q2w row lo2w NF e2 f) (hrel : bo + 11 * δ = s + b + o) (ho : o ≤ 11)
    (hpat : 1 < 2 ^ (11 - o)) (hNP : NF + 12 ≤ NP) (hK0 : δ ≤ lom) (hlom : lom ≤ lo3) (hlo : lo2 + δ + 9 ≤ lo3)
    (hlow : lo2w + δ + 12 ≤ lo3) (he : (e3 + 171 * δ + 2) % 256 = e2 % 256)
    (hw : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Bool, 1 &&& ((
      ((rule110 a4 a5 a6).toNat + 4 * (rule110 a4 a5 a6 && rule110 a5 a6 a7).toNat) * 194 +
      ((rule110 a3 a4 a5).toNat + 4 * (rule110 a3 a4 a5 && rule110 a4 a5 a6).toNat) * 87 +
      ((rule110 a2 a3 a4).toNat + 4 * (rule110 a2 a3 a4 && rule110 a3 a4 a5).toNat) * 70 +
      ((rule110 a1 a2 a3).toNat + 4 * (rule110 a1 a2 a3 && rule110 a2 a3 a4).toNat) * 35 +
      ((rule110 a0 a1 a2).toNat + 4 * (rule110 a0 a1 a2 && rule110 a1 a2 a3).toNat) * 2) >>> o) =
      (rule110 (rule110 (rule110 a0 a1 a2) (rule110 a1 a2 a3) (rule110 a2 a3 a4))
        (rule110 (rule110 a1 a2 a3) (rule110 a2 a3 a4) (rule110 a3 a4 a5))
        (rule110 (rule110 a2 a3 a4) (rule110 a3 a4 a5) (rule110 a4 a5 a6))).toNat) :
    ∃ F, (2 ^ bo * pack 11 (qKm 1 lom NF) NP &&& 2 ^ s * (194 + 87 * 2 ^ 33 + 70 * 2 ^ 66 + 35 * 2 ^ 99 + 2 * 2 ^ 132) *
      (2 ^ b * pack 11 f NP) = 2 ^ bo * pack 11 F NP) ∧ Q3ok row lo3 NF e3 F := by
  refine ⟨_, qpieceG b bo s o δ NP (qKm 1 lom NF) f _ _ hrel ho
    (stencil11 b NP 194 87 70 35 2 f (by omega) (fun i hi => hf.2.1 i (by omega)))
    (fun i => by
      try dsimp only
      have h0 := hf.1 i
      have h3 := qs_le 3 _ 5 hf.1 i
      have h6 := qs_le 6 _ 5 hf.1 i
      have h9 := qs_le 9 _ 5 hf.1 i
      have h12 := qs_le 12 _ 5 hf.1 i
      exact Nat.lt_of_le_of_lt (show _ ≤ 1940 by omega) (by decide))
    (qKm_lt 1 lom NF _ hpat) (fun i hi => qKm_out 1 lom NF i (by omega)), ?_, ?_, ?_⟩
  · intro i; exact Nat.le_trans Nat.and_le_left (qKm_le 1 lom NF i)
  · intro i hi; dsimp only; rw [qKm_out 1 lom NF i (by omega), Nat.zero_and]
  · intro i h1 h2
    dsimp only
    rw [show qKm 1 lom NF i = 1 by unfold qKm; rw [ite_eq_left ⟨by omega, h2⟩]]
    exact q3ptw row hrow f NF lo2 lo2w lo3 e2 e3 δ 194 87 70 35 2 1 o hf hfw hlo hlow he hw i h1 h2

/-! ### The `t = 4` and `t = 8` arms: literal facts (design Z: each tail literal is `2^64` times its plain form) -/

set_option maxRecDepth 100000 in
theorem qJ4_eq : (qJ4 ()) = 2 ^ 64 * ((2 ^ 3328 - 1) ^^^ (2 ^ 1 * pack 11 (qT0 0 285) 300)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qKP14_eq : (qKP14_0 ()) = 2 ^ 64 * (2 ^ 3 * pack 11 (qKm 9 0 285) 300) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qKPS4_eq : (qKPS4_1 ()) = 2 ^ 64 * (2 ^ 5 * pack 11 (qKm 5 0 285) 300) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qKPB4_eq : (qKPB4_2 ()) = 2 ^ 64 * (2 ^ 11 * pack 11 (qKm 1 0 285) 300) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qP14_eq : (qP14_0 ()) = 2 ^ 0 * (69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qPS4_eq : (qPS4_1 ()) = 2 ^ 0 * (24 + 13 * 2 ^ 33 + 21 * 2 ^ 66 + 31 * 2 ^ 99 + 0 * 2 ^ 132) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qPB4_eq : (qPB4_2 ()) = 2 ^ 0 * (194 + 87 * 2 ^ 33 + 70 * 2 ^ 66 + 35 * 2 ^ 99 + 2 * 2 ^ 132) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qG4_eq : (qG4 ()) = 2 ^ 64 * pack 256 (fun _ => 1) 13 := by decide +kernel
set_option maxRecDepth 100000 in
theorem qKR4_eq : (qKR4 ()) = 2 ^ 17 * pack 32 (fun _ => 1) 8 := by decide +kernel
set_option maxRecDepth 100000 in
theorem qD1_z4 : (69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132) - 1 = 2 ^ 1 * pack 11 (fun i => if i = 0 then 34 else if i = 2 then 1024 else if i = 3 then 2 else if i = 5 then 1024 else if i = 6 then 3 else 0) 300 + 0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem qJ8_eq : (qJ8 ()) = 2 ^ 64 * ((2 ^ 3584 - 1) ^^^ (2 ^ 5 * pack 11 (qT0 0 312) 330)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qLPB8_eq : (qLPB8_2 ()) = 2 ^ 64 * ((2 ^ 3584 - 1) ^^^ (2 ^ 18 * pack 11 (qT0 0 312) 330)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qKP18_0_eq : (qKP18_0 ()) = 2 ^ 64 * (2 ^ 8 * pack 11 (qKm 9 0 312) 330) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qKPS8_1_eq : (qKPS8_1 ()) = 2 ^ 64 * (2 ^ 11 * pack 11 (qKm 5 0 312) 330) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qKP18_3_eq : (qKP18_3 ()) = 2 ^ 64 * (2 ^ 22 * pack 11 (qKm 9 0 312) 330) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qKPS8_4_eq : (qKPS8_4 ()) = 2 ^ 64 * (2 ^ 26 * pack 11 (qKm 5 0 312) 330) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qKPB8_5_eq : (qKPB8_5 ()) = 2 ^ 64 * (2 ^ 34 * pack 11 (qKm 1 0 312) 330) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qP18_0_eq : (qP18_0 ()) = 2 ^ 1 * (69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qPS8_1_eq : (qPS8_1 ()) = 2 ^ 1 * (24 + 13 * 2 ^ 33 + 21 * 2 ^ 66 + 31 * 2 ^ 99 + 0 * 2 ^ 132) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qPB8_2_eq : (qPB8_2 ()) = 2 ^ 1 * (194 + 87 * 2 ^ 33 + 70 * 2 ^ 66 + 35 * 2 ^ 99 + 2 * 2 ^ 132) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qP18_3_eq : (qP18_3 ()) = 2 ^ 2 * (69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qPS8_4_eq : (qPS8_4 ()) = 2 ^ 2 * (24 + 13 * 2 ^ 33 + 21 * 2 ^ 66 + 31 * 2 ^ 99 + 0 * 2 ^ 132) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qPB8_5_eq : (qPB8_5 ()) = 2 ^ 2 * (194 + 87 * 2 ^ 33 + 70 * 2 ^ 66 + 35 * 2 ^ 99 + 2 * 2 ^ 132) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qG8_eq : (qG8 ()) = 2 ^ 64 * pack 256 (fun _ => 1) 14 := by decide +kernel
set_option maxRecDepth 100000 in
theorem qKR8_eq : (qKR8 ()) = 2 ^ 25 * pack 32 (fun _ => 1) 8 := by decide +kernel
set_option maxRecDepth 100000 in
theorem qD1_z8a : (69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132) - 1 = 2 ^ 5 * pack 11 (fun i => if i = 0 then 2 else if i = 2 then 320 else if i = 5 then 448 else 0) 330 + 4 := by decide +kernel
set_option maxRecDepth 100000 in
theorem qD1_z8b : (69 + 5 * 2 ^ 33 + 7 * 2 ^ 66 + 0 * 2 ^ 99 + 0 * 2 ^ 132) - 1 = 2 ^ 18 * pack 11 (fun i => if i = 1 then 80 else if i = 4 then 112 else 0) 330 + 68 := by decide +kernel
theorem qp1_win : ∀ x y z : Bool, 9 &&& (((2 ^ 11 - 1) ^^^ ((!z).toNat * 69 + (!y).toNat * 5 + (!x).toNat * 7)) >>> 2) =
    (!rule110 x y z).toNat + 8 := by decide
theorem qs1_win : ∀ x y z w : Bool, 5 &&& ((((!w).toNat + 8) * 24 + ((!z).toNat + 8) * 13 + ((!y).toNat + 8) * 21 +
    ((!x).toNat + 8) * 31) >>> 2) = (rule110 x y z).toNat + 4 * (rule110 x y z && rule110 y z w).toNat := by decide
theorem qb_win : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Bool, 1 &&& ((
    ((rule110 a4 a5 a6).toNat + 4 * (rule110 a4 a5 a6 && rule110 a5 a6 a7).toNat) * 194 +
    ((rule110 a3 a4 a5).toNat + 4 * (rule110 a3 a4 a5 && rule110 a4 a5 a6).toNat) * 87 +
    ((rule110 a2 a3 a4).toNat + 4 * (rule110 a2 a3 a4 && rule110 a3 a4 a5).toNat) * 70 +
    ((rule110 a1 a2 a3).toNat + 4 * (rule110 a1 a2 a3 && rule110 a2 a3 a4).toNat) * 35 +
    ((rule110 a0 a1 a2).toNat + 4 * (rule110 a0 a1 a2 && rule110 a1 a2 a3).toNat) * 2) >>> 6) =
    (rule110 (rule110 (rule110 a0 a1 a2) (rule110 a1 a2 a3) (rule110 a2 a3 a4))
      (rule110 (rule110 a1 a2 a3) (rule110 a2 a3 a4) (rule110 a3 a4 a5))
      (rule110 (rule110 a2 a3 a4) (rule110 a3 a4 a5) (rule110 a4 a5 a6))).toNat := by decide +kernel

/-- Read-out tables (proof data only): cell `c` is read from field `qI c` of the final frame through copy `qM c`. -/
def qtI4 : Nat := 0x34998c6602e968ae54289389648229087e3c1c8d86630168a84e241087837188ac4a1f0c84c1a07007ebe9eef478bb9d6e872b89bedc6cb59a6d066b298ec460af976b85aac95eac54a9946a04ea692e9448a39168842a08fe7c3c9d8e670369a8ce6430978b6582a9489e4c2491886401e8e86e34188b85628128883e1c8cc5a271086c2a0f0480bf9f6f87abc9deec74b99c6e06eb69aed468b3996c862b097ebc5cad966b056aa94ea450a7936984aa491e8c44a1906803e9e8ee74389b8d66832988be5c2c958a650269288e44208f876381a8c85e2c1489846200ec6a2f1488c3a170882c09fefc7cbd9e6f076ba9cee470b79b6d86ab499ecc64b1986c05eae96eb458ab956a852a893e9c4ca59269046a290e84409f8f6783a9c8de6c
def qtM4 : Nat := 0x29cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb829cbb8
def qtI8 : Nat := 0x763a5cce370375b4d76a3459ccb6431584bf5e2e56cb3582b554a7522853c9b4c255248f462250c83401f4f4773a1c4dc6b34194c45f2e164ac53281349447221047c3b1c4d6652f964a64d239047635178a4461d0b8441604ff7e3e5ecf3783b5d4e772385bcdb6c355a4cf663258cc3602f574b75a2c55cab54295449f4e2652c9348235148742204fc7b3c1d4e46f361a4cc6330174b4572a1449c4b24114843f1e0e46d33984b65527924863d1b8c456250f864260d03803f5f4f77a3c5dceb74395c4df6e365acd36833594c7623057cbb5c2d564af562a54ca35027534974a2451c8b44215047f3e1e4ec73381b4d46732184bc5b2c154a44f261248c43200f474379a4c65d2b94496451f8e4662d1388436150782405fcfb7c3d5e4ef
def qtM8 : Nat := 0x72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a72ee0a
def qI4 (c : Nat) : Nat := (qtI4 >>> (9 * c)) % 512
def qM4 (c : Nat) : Nat := (qtM4 >>> (3 * c)) % 8
set_option maxRecDepth 100000 in
theorem qtab4 : ∀ c, c < 256 → (75 + 17 + 11 * qI4 c + 32 * qM4 c) % 256 = c ∧ 75 + 17 + 11 * qI4 c + 32 * qM4 c < 256 * 14 ∧
    qM4 c < 8 ∧ 27 ≤ qI4 c ∧ qI4 c < 285 ∧ (118 + 171 * qI4 c + 102) % 256 = c := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR4_w0 : ∀ c, c < 256 → (qTR4 ()).testBit (256 * 0 + c) =
    decide (256 * 0 + c = 75 + 17 + 11 * qI4 c + 32 * qM4 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR4_w1 : ∀ c, c < 256 → (qTR4 ()).testBit (256 * 1 + c) =
    decide (256 * 1 + c = 75 + 17 + 11 * qI4 c + 32 * qM4 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR4_w2 : ∀ c, c < 256 → (qTR4 ()).testBit (256 * 2 + c) =
    decide (256 * 2 + c = 75 + 17 + 11 * qI4 c + 32 * qM4 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR4_w3 : ∀ c, c < 256 → (qTR4 ()).testBit (256 * 3 + c) =
    decide (256 * 3 + c = 75 + 17 + 11 * qI4 c + 32 * qM4 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR4_w4 : ∀ c, c < 256 → (qTR4 ()).testBit (256 * 4 + c) =
    decide (256 * 4 + c = 75 + 17 + 11 * qI4 c + 32 * qM4 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR4_w5 : ∀ c, c < 256 → (qTR4 ()).testBit (256 * 5 + c) =
    decide (256 * 5 + c = 75 + 17 + 11 * qI4 c + 32 * qM4 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR4_w6 : ∀ c, c < 256 → (qTR4 ()).testBit (256 * 6 + c) =
    decide (256 * 6 + c = 75 + 17 + 11 * qI4 c + 32 * qM4 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR4_w7 : ∀ c, c < 256 → (qTR4 ()).testBit (256 * 7 + c) =
    decide (256 * 7 + c = 75 + 17 + 11 * qI4 c + 32 * qM4 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR4_w8 : ∀ c, c < 256 → (qTR4 ()).testBit (256 * 8 + c) =
    decide (256 * 8 + c = 75 + 17 + 11 * qI4 c + 32 * qM4 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR4_w9 : ∀ c, c < 256 → (qTR4 ()).testBit (256 * 9 + c) =
    decide (256 * 9 + c = 75 + 17 + 11 * qI4 c + 32 * qM4 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR4_w10 : ∀ c, c < 256 → (qTR4 ()).testBit (256 * 10 + c) =
    decide (256 * 10 + c = 75 + 17 + 11 * qI4 c + 32 * qM4 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR4_w11 : ∀ c, c < 256 → (qTR4 ()).testBit (256 * 11 + c) =
    decide (256 * 11 + c = 75 + 17 + 11 * qI4 c + 32 * qM4 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR4_w12 : ∀ c, c < 256 → (qTR4 ()).testBit (256 * 12 + c) =
    decide (256 * 12 + c = 75 + 17 + 11 * qI4 c + 32 * qM4 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR4_w13 : ∀ c, c < 256 → (qTR4 ()).testBit (256 * 13 + c) =
    decide (256 * 13 + c = 75 + 17 + 11 * qI4 c + 32 * qM4 c) := by decide +kernel
theorem qTR4_tb : ∀ w, w < 14 → ∀ c, c < 256 → (qTR4 ()).testBit (256 * w + c) =
    decide (256 * w + c = 75 + 17 + 11 * qI4 c + 32 * qM4 c) := by
  intro w hw
  have h : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact qTR4_w0
  · exact qTR4_w1
  · exact qTR4_w2
  · exact qTR4_w3
  · exact qTR4_w4
  · exact qTR4_w5
  · exact qTR4_w6
  · exact qTR4_w7
  · exact qTR4_w8
  · exact qTR4_w9
  · exact qTR4_w10
  · exact qTR4_w11
  · exact qTR4_w12
  · exact qTR4_w13
theorem qTR4_lt : (qTR4 ()) < 2 ^ (256 * 14) := by decide +kernel
def qI8 (c : Nat) : Nat := (qtI8 >>> (9 * c)) % 512
def qM8 (c : Nat) : Nat := (qtM8 >>> (3 * c)) % 8
set_option maxRecDepth 100000 in
theorem qtab8 : ∀ c, c < 256 → (98 + 25 + 11 * qI8 c + 32 * qM8 c) % 256 = c ∧ 98 + 25 + 11 * qI8 c + 32 * qM8 c < 256 * 15 ∧
    qM8 c < 8 ∧ 54 ≤ qI8 c ∧ qI8 c < 312 ∧ (118 + 171 * qI8 c + 229) % 256 = c := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR8_w0 : ∀ c, c < 256 → (qTR8 ()).testBit (256 * 0 + c) =
    decide (256 * 0 + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR8_w1 : ∀ c, c < 256 → (qTR8 ()).testBit (256 * 1 + c) =
    decide (256 * 1 + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR8_w2 : ∀ c, c < 256 → (qTR8 ()).testBit (256 * 2 + c) =
    decide (256 * 2 + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR8_w3 : ∀ c, c < 256 → (qTR8 ()).testBit (256 * 3 + c) =
    decide (256 * 3 + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR8_w4 : ∀ c, c < 256 → (qTR8 ()).testBit (256 * 4 + c) =
    decide (256 * 4 + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR8_w5 : ∀ c, c < 256 → (qTR8 ()).testBit (256 * 5 + c) =
    decide (256 * 5 + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR8_w6 : ∀ c, c < 256 → (qTR8 ()).testBit (256 * 6 + c) =
    decide (256 * 6 + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR8_w7 : ∀ c, c < 256 → (qTR8 ()).testBit (256 * 7 + c) =
    decide (256 * 7 + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR8_w8 : ∀ c, c < 256 → (qTR8 ()).testBit (256 * 8 + c) =
    decide (256 * 8 + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR8_w9 : ∀ c, c < 256 → (qTR8 ()).testBit (256 * 9 + c) =
    decide (256 * 9 + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR8_w10 : ∀ c, c < 256 → (qTR8 ()).testBit (256 * 10 + c) =
    decide (256 * 10 + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR8_w11 : ∀ c, c < 256 → (qTR8 ()).testBit (256 * 11 + c) =
    decide (256 * 11 + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR8_w12 : ∀ c, c < 256 → (qTR8 ()).testBit (256 * 12 + c) =
    decide (256 * 12 + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR8_w13 : ∀ c, c < 256 → (qTR8 ()).testBit (256 * 13 + c) =
    decide (256 * 13 + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qTR8_w14 : ∀ c, c < 256 → (qTR8 ()).testBit (256 * 14 + c) =
    decide (256 * 14 + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by decide +kernel
theorem qTR8_tb : ∀ w, w < 15 → ∀ c, c < 256 → (qTR8 ()).testBit (256 * w + c) =
    decide (256 * w + c = 98 + 25 + 11 * qI8 c + 32 * qM8 c) := by
  intro w hw
  have h : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 ∨ w = 14 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact qTR8_w0
  · exact qTR8_w1
  · exact qTR8_w2
  · exact qTR8_w3
  · exact qTR8_w4
  · exact qTR8_w5
  · exact qTR8_w6
  · exact qTR8_w7
  · exact qTR8_w8
  · exact qTR8_w9
  · exact qTR8_w10
  · exact qTR8_w11
  · exact qTR8_w12
  · exact qTR8_w13
  · exact qTR8_w14
theorem qTR8_lt : (qTR8 ()) < 2 ^ (256 * 15) := by decide +kernel

/-! ### One-limb hash multipliers and inert top bits (r20ca b12: f17's items B and D)

`genW` multiplies by `c1 2^33` and `c2 2^32`, so the Y and U masks sit 33 bits higher and the read mask 65 bits higher
(`genVW_scale`: the value before the remainder is `2^65 2^64` times the plain lane computation `genV`). One lane pitch is
65 bits, so at `t = 4` and `t = 8` lane `l` holds the cell of lane `l + 1` and the gathered row is the same
(`rot65_mod`, `rot65_bit`, `qfL_rot`). The top bits `2^16744` of the constant and `2^16704` of the `t = 4` multiplier lie
above the A mask (`genVW_top`). -/

/-- The plain generator before its remainder. -/
def genV (Ct Gm MaA MaY Mu Vm n : Nat) : Nat :=
  let X := Ct + Gm * n
  let A := MaA &&& (X ^^^ 65536 * X)
  let Y := MaY &&& (0x7feb352d * A)
  let U := Mu &&& (Y ^^^ 32768 * Y)
  Vm &&& (0x846ca68b * U)

/-- The generator with one-limb multipliers before its remainder. -/
def genVW (Ct Gm MaA MaY Mu Vm n : Nat) : Nat :=
  let X := Ct + Gm * n
  let A := MaA &&& (X ^^^ 65536 * X)
  let Y := MaY &&& (0xffd66a5a00000000 * A)
  let U := Mu &&& (Y ^^^ 32768 * Y)
  Vm &&& (0x846ca68b00000000 * U)

theorem genW_eq (Ct Gm MaA MaY Mu Vm n : Nat) :
    genW Ct Gm MaA MaY Mu Vm n = genVW Ct Gm MaA MaY Mu Vm n % (2 ^ 256 - 1) := by
  unfold genW genVW
  rfl

theorem genE_V (Ct Gm Ma Mu Vm n : Nat) : genV Ct Gm Ma Ma Mu Vm n % (2 ^ 256 - 1) = genE Ct Gm Ma Mu Vm n := by
  unfold genE genV
  rfl

set_option simprocs false in
/-- The literals are `2^64` times the lane packs, the Y and U masks `2^33` and the read mask `2^65` times their plain
forms, each plus one mask bit below `2^64` (inert, as in `genU_eq`). -/
theorem genVW_scale (Ct Gm Ma Mu Vm n ia iy iu iv : Nat) (hia : ia < 64) (hiy : iy < 64) (hiu : iu < 64) (hiv : iv < 64) :
    genVW (2 ^ 64 * Ct) (2 ^ 64 * Gm) (2 ^ 64 * Ma + 2 ^ ia) (2 ^ 33 * (2 ^ 64 * Ma) + 2 ^ iy)
      (2 ^ 33 * (2 ^ 64 * Mu) + 2 ^ iu) (2 ^ 65 * (2 ^ 64 * Vm) + 2 ^ iv) n =
      2 ^ 65 * (2 ^ 64 * genV Ct Gm Ma Ma Mu Vm n) := by
  have eV : ∀ U : Nat, 0x846ca68b00000000 * (2 ^ 33 * (2 ^ 64 * U)) = 2 ^ 65 * (2 ^ 64 * (0x846ca68b * U)) := by
    intro U
    rw [show (0x846ca68b00000000 : Nat) = 2 ^ 32 * 0x846ca68b by decide, show (2 : Nat) ^ 65 = 2 ^ 32 * 2 ^ 33 by decide]
    generalize (2 : Nat) ^ 32 = a
    generalize (2 : Nat) ^ 33 = b
    generalize (2 : Nat) ^ 64 = c
    ac_rfl
  unfold genVW genV
  dsimp only
  rw [Nat.mul_assoc (2 ^ 64) Gm n, ← Nat.mul_add]
  generalize Ct + Gm * n = X
  rw [Nat.mul_left_comm 65536 (2 ^ 64) X, xor_two_pow_mul, land_garb _ _ ia (lz_pow _) (lz_pow _) hia,
    land_two_pow_mul]
  generalize Ma &&& (X ^^^ 65536 * X) = A
  rw [show (0xffd66a5a00000000 : Nat) = 2 ^ 33 * 0x7feb352d by decide, Nat.mul_assoc (2 ^ 33) 0x7feb352d,
    Nat.mul_left_comm 0x7feb352d (2 ^ 64) A, land_garb _ _ iy (lz_mul _ _ (lz_pow _)) (lz_mul _ _ (lz_pow _)) hiy,
    land_two_pow_mul, land_two_pow_mul]
  generalize Ma &&& 0x7feb352d * A = Y
  rw [Nat.mul_left_comm 32768 (2 ^ 33) (2 ^ 64 * Y), Nat.mul_left_comm 32768 (2 ^ 64) Y, xor_two_pow_mul,
    xor_two_pow_mul, land_garb _ _ iu (lz_mul _ _ (lz_pow _)) (lz_mul _ _ (lz_pow _)) hiu, land_two_pow_mul,
    land_two_pow_mul]
  generalize Mu &&& (Y ^^^ 32768 * Y) = U
  rw [eV, land_garb _ _ iv (lz_mul _ _ (lz_pow _)) (lz_mul _ _ (lz_pow _)) hiv, land_two_pow_mul, land_two_pow_mul]

/-- Bits above the A mask in the constant and in the multiplier are inert: they add `2^K (c + g n)` to the lane sum. -/
theorem genVW_top (Ct Gm MaA MaY Mu Vm K c g n : Nat) (hM : MaA < 2 ^ K) :
    genVW (Ct + 2 ^ K * c) (Gm + 2 ^ K * g) MaA MaY Mu Vm n = genVW Ct Gm MaA MaY Mu Vm n := by
  have key : MaA &&& ((Ct + 2 ^ K * c + (Gm + 2 ^ K * g) * n) ^^^ 65536 * (Ct + 2 ^ K * c + (Gm + 2 ^ K * g) * n)) =
      MaA &&& ((Ct + Gm * n) ^^^ 65536 * (Ct + Gm * n)) := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hj : j < K
    · have e1 : ∀ x y : Nat, (x + 2 ^ K * y).testBit j = x.testBit j := by
        intro x y
        have h := Nat.testBit_mod_two_pow (x + 2 ^ K * y) K j
        rw [Nat.add_mul_mod_self_left, Nat.testBit_mod_two_pow] at h
        simpa [hj] using h.symm
      have e2 : Ct + 2 ^ K * c + (Gm + 2 ^ K * g) * n = (Ct + Gm * n) + 2 ^ K * (c + g * n) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
        ac_rfl
      rw [Nat.testBit_xor, Nat.testBit_xor, e2, Nat.mul_add 65536 (Ct + Gm * n) (2 ^ K * (c + g * n)),
        Nat.mul_left_comm 65536 (2 ^ K) (c + g * n), e1, e1]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) (by omega))),
        Bool.false_and, Bool.false_and]
  unfold genVW
  dsimp only
  rw [key]

theorem rot65_mod (r : Nat) (hr : r < 2 ^ 256 - 1) :
    r * 2 ^ 65 % (2 ^ 256 - 1) = 2 ^ 65 * (r % 2 ^ 191) + r / 2 ^ 191 := by
  have hd := Nat.div_add_mod r (2 ^ 191)
  have hm := Nat.mod_lt r (show 2 ^ 191 > 0 from Nat.two_pow_pos _)
  generalize r / 2 ^ 191 = q at hd ⊢
  generalize r % 2 ^ 191 = m at hd hm ⊢
  subst hd
  have e : (2 ^ 191 * q + m) * 2 ^ 65 = (2 ^ 65 * m + q) + q * (2 ^ 256 - 1) := by
    rw [Nat.add_mul, Nat.mul_comm (2 ^ 191) q, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm m,
      Nat.mul_sub, Nat.mul_one]
    have : q ≤ q * 2 ^ 256 := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  have hq : q < 2 ^ 65 := by
    have : 2 ^ 191 * q < 2 ^ 191 * 2 ^ 65 := by
      rw [← Nat.pow_add]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
  have h1 : m ≤ 2 ^ 191 - 1 := by omega
  have h2 : q ≤ 2 ^ 65 - 1 := by omega
  have h3 : 2 ^ 65 * m ≤ 2 ^ 65 * (2 ^ 191 - 1) := Nat.mul_le_mul_left _ h1
  have h4 : (2 : Nat) ^ 65 * (2 ^ 191 - 1) = 2 ^ 256 - 2 ^ 65 := by decide
  by_cases hmax : m = 2 ^ 191 - 1
  · subst hmax
    have : q ≠ 2 ^ 65 - 1 := by
      intro hq'; subst hq'; exact absurd hr (by decide)
    omega
  · have h5 : 2 ^ 65 * m < 2 ^ 65 * (2 ^ 191 - 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    omega

theorem rot65_bit (r j : Nat) (hr' : r < 2 ^ 256) (hj : j < 256) :
    (2 ^ 65 * (r % 2 ^ 191) + r / 2 ^ 191).testBit j = r.testBit ((j + 191) % 256) := by
  have hr : r / 2 ^ 191 < 2 ^ 65 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    rw [← Nat.pow_add]; exact hr'
  rw [Nat.testBit_two_pow_mul_add _ hr]
  by_cases h : j < 65
  · rw [ite_eq_left h, Nat.testBit_div_two_pow, show (j + 191) % 256 = j + 191 by omega]
  · rw [ite_eq_right h, Nat.testBit_mod_two_pow, show (j + 191) % 256 = j - 65 by omega]
    simp; omega

/-! ### The permuted generator -/

def qfL (l : Nat) : Nat := (33 * l + 190) % 256

/-- Lane map of the one-limb generator: lane `l` holds the cell of lane `l + 1` of `qfL`. -/
def qfL1 (l : Nat) : Nat := qfL ((l + 1) % 256)

set_option maxRecDepth 100000 in
theorem qCt4_pk : (qCt4 ()) =
    2 ^ 64 * pack 65 (fun l => if l = 1 then 2 else xL 0 (qfL1 l) + (2 ^ 48 - 4 * 2 ^ 32)) 256 +
      2 ^ 16704 * 2 ^ 40 := by decide +kernel
set_option maxRecDepth 100000 in
theorem qMaA4_lt : (wMaA4 ()) < 2 ^ 16704 := by decide +kernel
set_option maxRecDepth 100000 in
theorem qGm4_pk : (qGm4 ()) = 2 ^ 64 * pack 65 (fun l => if l = 1 then 0 else 1) 256 + 2 ^ 16704 * 1 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem wMaA4_pk : (wMaA4 ()) = 2 ^ 64 * (2 ^ 16 * pack 65 (fun _ => 2 ^ 32 - 1) 256) + 2 ^ 61 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem wMaY4_pk : (wMaY4 ()) = 2 ^ 33 * (2 ^ 64 * (2 ^ 16 * pack 65 (fun _ => 2 ^ 32 - 1) 256)) + 2 ^ 57 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem wMu4_pk : (wMu4 ()) = 2 ^ 33 * (2 ^ 64 * (2 ^ 31 * pack 65 (fun _ => 2 ^ 32 - 1) 256)) + 2 ^ 51 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem qVm4_pk : (qVm4 ()) =
    2 ^ 65 * (2 ^ 64 * (2 ^ 31 * (0x80000000 * pack 65 (fun l => if l = 226 then 0 else 1) 256))) + 2 ^ 45 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem qfL_facts : ∀ l < 256, (l = 1 ↔ qfL1 l = 0) ∧ (l = 226 ↔ qfL1 l = 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem qfL_rot : ∀ j < 256, qfL1 (193 * (((j + 191) % 256 + 130) % 256) % 256) = 225 * j % 256 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem qCt8_pk : (qCt8 ()) =
    2 ^ 64 * pack 65 (fun l => if l = 1 then 2 else xL 0 (qfL1 l) + (2 ^ 48 - 8 * 2 ^ 32)) 256 +
      2 ^ 16704 * 2 ^ 40 := by decide +kernel
set_option maxRecDepth 100000 in
theorem qMaA8_lt : (wMaA8 ()) < 2 ^ 16704 := by decide +kernel
set_option maxRecDepth 100000 in
theorem qGm8_pk : (qGm8 ()) = 2 ^ 64 * pack 65 (fun l => if l = 1 then 0 else 1) 256 + 2 ^ 16704 * 0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem wMaA8_pk : (wMaA8 ()) = 2 ^ 64 * (2 ^ 16 * pack 65 (fun _ => 2 ^ 32 - 1) 256) + 2 ^ 62 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem wMaY8_pk : (wMaY8 ()) = 2 ^ 33 * (2 ^ 64 * (2 ^ 16 * pack 65 (fun _ => 2 ^ 32 - 1) 256)) + 2 ^ 58 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem wMu8_pk : (wMu8 ()) = 2 ^ 33 * (2 ^ 64 * (2 ^ 31 * pack 65 (fun _ => 2 ^ 32 - 1) 256)) + 2 ^ 52 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem qVm8_pk : (qVm8 ()) =
    2 ^ 65 * (2 ^ 64 * (2 ^ 31 * (0x80000000 * pack 65 (fun l => if l = 226 then 0 else 1) 256))) + 2 ^ 46 := by
  decide +kernel

/-- The `t = 4` generator with one-limb multipliers gathers `R'`: bit `q` is cell `225 q mod 256` of the initial row. -/
theorem genQ4 (n : Nat) (hn : Nat.shiftRight n 32 = 4) :
    genW (qCt4 ()) (qGm4 ()) (wMaA4 ()) (wMaY4 ()) (wMu4 ()) (qVm4 ()) n =
      pack 1 (fun j => gR (Nat.land n 0xffffffff) (225 * j % 256)) 256 := by
  have ⟨hs, hnd⟩ := coreE_split 4 n hn
  rw [genW_eq, qCt4_pk, qGm4_pk, genVW_top _ _ _ _ _ _ 16704 _ _ n qMaA4_lt, wMaA4_pk, wMaY4_pk, wMu4_pk,
    qVm4_pk, genVW_scale _ _ _ _ _ n 61 57 51 45 (by decide) (by decide) (by decide) (by decide),
    Nat.mul_comm (2 ^ 65), Nat.mul_comm (2 ^ 64), ← mm (_ * 2 ^ 64) (2 ^ 65), ← mm _ (2 ^ 64), genE_V,
    genF_eq qfL1 1 226 98 4 n _ _ _ _ _ _ (by decide) hs hnd rfl rfl rfl rfl rfl qfL_facts (by decide) (by decide)
      (fun l _ => Nat.mod_lt _ (by decide))]
  have hP : pack 1 (fun j => gR (Nat.land n 0xffffffff) (qfL1 (193 * j % 256))) 256 < 2 ^ 256 - 1 :=
    pack1_lt_ones _ (fun i _ => gR_lt2 _ _) 98 (by decide) (by
      show gR _ (qfL1 (193 * 98 % 256)) = 0
      rw [show qfL1 (193 * 98 % 256) = 1 by decide]
      simp [gR])
  have hg1 : ∀ i < 256, gR (Nat.land n 0xffffffff) (qfL1 (193 * i % 256)) < 2 ^ 1 := fun i _ => gR_lt2 _ _
  have hg2 : ∀ i < 256, gR (Nat.land n 0xffffffff) (225 * i % 256) < 2 ^ 1 := fun i _ => gR_lt2 _ _
  have hQ : pack 1 (fun j => gR (Nat.land n 0xffffffff) (qfL1 (193 * j % 256))) 256 * 2 ^ 62 % (2 ^ 256 - 1) * 2 ^ 64 %
      (2 ^ 256 - 1) < 2 ^ 256 - 1 := Nat.mod_lt _ (by decide)
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < 256
  · rw [rot65_mod _ hQ, rot65_bit _ _ (Nat.lt_of_lt_of_le hQ (Nat.sub_le _ _)) hj,
      rot126 _ hP ((j + 191) % 256) (Nat.mod_lt _ (by decide)), testBit_pack 1 (by decide) _ 256 hg1,
      testBit_pack 1 (by decide) _ 256 hg2]
    simp only [Nat.div_one, Nat.mod_one]
    rw [qfL_rot j hj, decide_eq_true (Nat.mod_lt _ (by decide) : ((j + 191) % 256 + 130) % 256 < 256), decide_eq_true hj]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide))
        (Nat.le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (by omega)))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt 1 _ 256 hg2) (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- The `t = 8` generator with one-limb multipliers gathers `R'`: bit `q` is cell `225 q mod 256` of the initial row. -/
theorem genQ8 (n : Nat) (hn : Nat.shiftRight n 32 = 8) :
    genW (qCt8 ()) (qGm8 ()) (wMaA8 ()) (wMaY8 ()) (wMu8 ()) (qVm8 ()) n =
      pack 1 (fun j => gR (Nat.land n 0xffffffff) (225 * j % 256)) 256 := by
  have ⟨hs, hnd⟩ := coreE_split 8 n hn
  rw [genW_eq, qCt8_pk, qGm8_pk, genVW_top _ _ _ _ _ _ 16704 _ _ n qMaA8_lt, wMaA8_pk, wMaY8_pk, wMu8_pk,
    qVm8_pk, genVW_scale _ _ _ _ _ n 62 58 52 46 (by decide) (by decide) (by decide) (by decide),
    Nat.mul_comm (2 ^ 65), Nat.mul_comm (2 ^ 64), ← mm (_ * 2 ^ 64) (2 ^ 65), ← mm _ (2 ^ 64), genE_V,
    genF_eq qfL1 1 226 98 8 n _ _ _ _ _ _ (by decide) hs hnd rfl rfl rfl rfl rfl qfL_facts (by decide) (by decide)
      (fun l _ => Nat.mod_lt _ (by decide))]
  have hP : pack 1 (fun j => gR (Nat.land n 0xffffffff) (qfL1 (193 * j % 256))) 256 < 2 ^ 256 - 1 :=
    pack1_lt_ones _ (fun i _ => gR_lt2 _ _) 98 (by decide) (by
      show gR _ (qfL1 (193 * 98 % 256)) = 0
      rw [show qfL1 (193 * 98 % 256) = 1 by decide]
      simp [gR])
  have hg1 : ∀ i < 256, gR (Nat.land n 0xffffffff) (qfL1 (193 * i % 256)) < 2 ^ 1 := fun i _ => gR_lt2 _ _
  have hg2 : ∀ i < 256, gR (Nat.land n 0xffffffff) (225 * i % 256) < 2 ^ 1 := fun i _ => gR_lt2 _ _
  have hQ : pack 1 (fun j => gR (Nat.land n 0xffffffff) (qfL1 (193 * j % 256))) 256 * 2 ^ 62 % (2 ^ 256 - 1) * 2 ^ 64 %
      (2 ^ 256 - 1) < 2 ^ 256 - 1 := Nat.mod_lt _ (by decide)
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < 256
  · rw [rot65_mod _ hQ, rot65_bit _ _ (Nat.lt_of_lt_of_le hQ (Nat.sub_le _ _)) hj,
      rot126 _ hP ((j + 191) % 256) (Nat.mod_lt _ (by decide)), testBit_pack 1 (by decide) _ 256 hg1,
      testBit_pack 1 (by decide) _ 256 hg2]
    simp only [Nat.div_one, Nat.mod_one]
    rw [qfL_rot j hj, decide_eq_true (Nat.mod_lt _ (by decide) : ((j + 191) % 256 + 130) % 256 < 256), decide_eq_true hj]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide))
        (Nat.le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (by omega)))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt 1 _ 256 hg2) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem tailQ4_spec (seed : Nat) (hs : seed < 2 ^ 32) :
    tailQ4 (pack 1 (fun j => gR seed (225 * j % 256)) 256) = encodeRow (iterRow 4 (initRowFor seed)) := by
  have hrow := length_initRowFor seed
  have hGR : ∀ j, 0 ≤ j → j + 0 < 285 → (pack 256 (fun _ => 1) 13 * pack 1 (fun j => gR seed (225 * j % 256)) 256).testBit (1 + 11 * j) =
      cyc (initRowFor seed) (118 + 171 * j + 107) := by
    intro j _ hj
    rw [qGR seed 13 1 j hs (by omega)]
    exact cyc_mod _ _ _ (by omega)
  unfold tailQ4
  dsimp only
  simp only [p_land, p_mul, p_mod, p_lor]
  rw [qJ4_eq, qG4_eq, z64_or, or_split _ _ _ (qT0_lt 1 0 285 300 3328 (by decide) (by decide)), qT_subG, qKP14_eq, qP14_eq,
    z64_and]
  obtain ⟨F1, e1, h1, w1⟩ := qst1w (initRowFor seed) hrow _ (pack 256 (fun _ => 1) 13 * pack 1 (fun j => gR seed (225 * j % 256)) 256 / 2 ^ 3328)
    1 3 0 2 0 300 285 3328 0 0 0 7 107 106 0 6 (fun i => if i = 0 then 34 else if i = 2 then 1024 else if i = 3 then 2 else if i = 5 then 1024 else if i = 6 then 3 else 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) qD1_z4 (by decide)
    (fun j => by (try dsimp only); (repeat' split) <;> omega) (fun j hj => by (try dsimp only); (repeat' split) <;> omega) (by decide) (by decide) (by decide)
    hGR qp1_win (by decide) (fun j hj => by (try dsimp only); (repeat' split) <;> omega) qp1_weak
  rw [e1, qKPS4_eq, qPS4_eq, z64_and]
  obtain ⟨F2, e2, h2, w2⟩ := qst2w (initRowFor seed) hrow F1 3 5 0 2 0 300 285 0 7 6 16 15 106 104 h1 w1 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    qs1_win
  rw [e2, qKPB4_eq, qPB4_eq, z64_and]
  obtain ⟨F3, e3, h3⟩ := qst3w (initRowFor seed) hrow F2 5 11 0 6 0 300 285 0 16 15 27 104 102 h2 w2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) qb_win
  rw [e3, z64_b 11 75 _ rfl, rMR_eq, qreadoutF (initRowFor seed) hrow F3 (qTR4 ()) (qKR4 ()) 75 17 285 300 27 102 14 qI4 qM4
    h3 qKR4_eq qTR4_lt qTR4_tb qtab4 (by decide)]

theorem tailQ8_spec (seed : Nat) (hs : seed < 2 ^ 32) :
    tailQ8 (pack 1 (fun j => gR seed (225 * j % 256)) 256) = encodeRow (iterRow 8 (initRowFor seed)) := by
  have hrow := length_initRowFor seed
  have hrow4 : (iterRow 4 (initRowFor seed)).length = 256 := by rw [length_iterRow, hrow]
  have hGR : ∀ j, 0 ≤ j → j + 0 < 312 → (pack 256 (fun _ => 1) 14 * pack 1 (fun j => gR seed (225 * j % 256)) 256).testBit (5 + 11 * j) =
      cyc (initRowFor seed) (118 + 171 * j + 239) := by
    intro j _ hj
    rw [qGR seed 14 5 j hs (by omega)]
    exact cyc_mod _ _ _ (by omega)
  unfold tailQ8
  dsimp only
  simp only [p_land, p_mul, p_mod, p_lor]
  rw [qJ8_eq, qG8_eq, z64_or, or_split _ _ _ (qT0_lt 5 0 312 330 3584 (by decide) (by decide)), qT_subG, qKP18_0_eq,
    qP18_0_eq, z64_and]
  obtain ⟨F1, e1, h1⟩ := qst1 (initRowFor seed) hrow _ (pack 256 (fun _ => 1) 14 * pack 1 (fun j => gR seed (225 * j % 256)) 256 / 2 ^ 3584)
    5 8 1 2 0 330 312 3584 0 0 0 6 239 238 4 (fun i => if i = 0 then 2 else if i = 2 then 320 else if i = 5 then 448 else 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) qD1_z8a (by decide)
    (fun j => by (try dsimp only); (repeat' split) <;> omega) (fun j hj => by (try dsimp only); (repeat' split) <;> omega) (by decide) (by decide) (by decide)
    hGR qp1_win
  rw [e1, qKPS8_1_eq, qPS8_1_eq, z64_and]
  obtain ⟨F2, e2, h2⟩ := qst2 (initRowFor seed) hrow F1 8 11 1 2 0 330 312 0 6 15 238 236 h1 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) qs1_win
  rw [e2]
  obtain ⟨F3, -, -, hraw⟩ := qst3 (initRowFor seed) hrow F2 11 18 1 6 0 330 312 0 15 27 236 234 h2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) qb_win
  rw [qLPB8_eq, qPB8_2_eq, z64_or2, or_split _ _ _ (qT0_lt 18 0 312 330 3584 (by decide) (by decide)), qT_subG, qKP18_3_eq,
    qP18_3_eq, z64_and]
  obtain ⟨G1, e4, g1⟩ := qst1 (iterRow 4 (initRowFor seed)) hrow4 _
    (2 ^ 1 * (194 + 87 * 2 ^ 33 + 70 * 2 ^ 66 + 35 * 2 ^ 99 + 2 * 2 ^ 132) * (2 ^ 11 * pack 11 F2 330) / 2 ^ 3584)
    18 22 2 2 0 330 312 3584 0 27 0 33 234 233 68 (fun i => if i = 1 then 80 else if i = 4 then 112 else 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) qD1_z8b (by decide)
    (fun j => by (try dsimp only); (repeat' split) <;> omega) (fun j hj => by (try dsimp only); (repeat' split) <;> omega) (by decide) (by decide) (by decide)
    (fun j hj1 hj2 => hraw j hj1 (by omega)) qp1_win
  rw [e4, qKPS8_4_eq, qPS8_4_eq, z64_and]
  obtain ⟨G2, e5, g2⟩ := qst2 (iterRow 4 (initRowFor seed)) hrow4 G1 22 26 2 2 0 330 312 0 33 42 233 231 g1 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) qs1_win
  rw [e5, qKPB8_5_eq, qPB8_5_eq, z64_and]
  obtain ⟨G3, e6, g3, -⟩ := qst3 (iterRow 4 (initRowFor seed)) hrow4 G2 26 34 2 6 0 330 312 0 42 54 231 229 g2 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) qb_win
  rw [e6, z64_b 34 98 _ rfl, rMR_eq, qreadoutF (iterRow 4 (initRowFor seed)) hrow4 G3 (qTR8 ()) (qKR8 ()) 98 25 312 330 54 229
    15 qI8 qM8 g3 qKR8_eq qTR8_lt qTR8_tb qtab8 (by decide), ← iterRow_add]

def coreY8 (n : Nat) : Nat := tailQ8 (genW (qCt8 ()) (qGm8 ()) (wMaA8 ()) (wMaY8 ()) (wMu8 ()) (qVm8 ()) n)
def coreY4 (n : Nat) : Nat := tailQ4 (genW (qCt4 ()) (qGm4 ()) (wMaA4 ()) (wMaY4 ()) (wMu4 ()) (qVm4 ()) n)
/-- `stepU` with the doubling written `W + W` (no scalar operand). -/
def stepW (W : Nat) : Nat := let x := Nat.xor W (Nat.add W W); Nat.lor x (Nat.sub x W)

def evolveW (fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun T => T) (fun _ ih T => ih (stepW T)) fuel

def sCt (_ : Unit) : Nat := 0x1008105f0cd340001005978125ef400010031ea33f0b40001000a5c558274000100841d062dd10001005c8f27bf9100010035014951510001000d736ae31100010087341b8e6e0001005fa63d202e00010038185eb1ee000100108a8043ae0001008a4b30ef0b00010062bd5280cb0001003b2f74128b00010013a195a44b0001008d62464fa800010065d467e1680001003e4689732800010016b8ab04e800010090795bb04500010068eb7d4205000100415d9ed3c500010019cfc0658500010093907110e20001006c0292a2a20001004474b434620001001ce6d5c62200010096a786717f0001006f19a8033f000100478bc994ff0001001ffdeb26bf00010099be9bd21c0001007230bd63dc0001004aa2def59c000100231500875c00000000000000020001007547d2c4790001004db9f45639000100262c15e7f90000000000000002000100785ee8251600010050d109b6d600010029432b489600010001b54cda560001007b75fd85b300010053e81f17730001002c5a40a93300010004cc623af30001007e8d12e65000010056ff3478100001002f715609d000010007e3779b9000010081a42846ed0001005a1649d8ad00010032886b6a6d0001000afa8cfc2d00010084bb3da78a0001005d2d5f394a000100359f80cb0a0001000e11a25cca00010087d253082700010060447499e700010038b6962ba70001001128b7bd670001008ae96868c4000100635b89fa840001003bcdab8c44000100143fcd1e040001008e007dc96100010066729f5b210001003ee4c0ece10001001756e27ea100010091179329fe0001006989b4bbbe00010041fbd64d7e0001001a6df7df3e000100942ea88a9b0001006ca0ca1c5b0001004512ebae1b0001001d850d3fdb0001009745bdeb380001006fb7df7cf8000100482a010eb8000100209c22a0780001009a5cd34bd500010072cef4dd950001004b41166f5500010023b3380115000000000000000000010075e60a3e320001004e582bcff200010026ca4d61b2000000000000000000010078fd1f9ecf000100516f41308f00010029e162c24f000100025384540f0001007c1434ff6c000100548656912c0001002cf87822ec000100056a99b4ac0001007f2b4a6009000100579d6bf1c9000100300f8d83890001000881af154900010082425fc0a60001005ab48152660001003326a2e4260001000b98c475e600010085597521430001005dcb96b303000100363db844c30001000eafd9d68300010088708a81e000010060e2ac13a00001003954cda56000010011c6ef37200001008b879fe27d00010063f9c1743d0001003c6be305fd00010014de0497bd0001008e9eb5431a0001006710d6d4da0001003f82f8669a00010017f519f85a00010091b5caa3b70001006a27ec3577000100429a0dc7370001001b0c2f58f700010094cce004540001006d3f01961400010045b12327d40001001e2344b99400010097e3f564f1000100705616f6b100010048c8388871000100213a5a1a310001009afb0ac58e000100736d2c574e0001004bdf4de90e00010024516f7ace0000000000000000000100768441b7eb0001004ef66349ab000100276884db6b0000ffffdaa66d2b000100799b571888000100520d78aa480001002a7f9a3c0800010002f1bbcdc80001007cb26c792500010055248e0ae50001002d96af9ca50001000608d12e650001007fc981d9c2000100583ba36b8200010030adc4fd42000100091fe68f0200010082e0973a5f0001005b52b8cc1f00010033c4da5ddf0001000c36fbef9f00010085f7ac9afc0001005e69ce2cbc00010036dbefbe7c0001000f4e11503c000100890ec1fb990001006180e38d5900010039f3051f19000100126526b0d90001008c25d75c360001006497f8edf60001003d0a1a7fb6000100157c3c11760001008f3cecbcd300010067af0e4e9300010040212fe05300010018935172130001009254021d700001006ac623af3000010043384540f00001001baa66d2b0000100956b177e0d0001006ddd390fcd000100464f5aa18d0001001ec17c334d00010098822cdeaa00010070f44e706a000100496670022a00010021d89193ea0001009b99423f47000100740b63d1070001004c7d8562c700010024efa6f4870001009b99423f4700010077227931a40001004f949ac3640001002806bc55240001000078dde6e40001007a398e924100010052abb024010001002b1dd1b5c1000100038ff347810001007d50a3f2de00010055c2c5849e0001002e34e7165e00010006a708a81e0001008067b9537b00010058d9dae53b000100314bfc76fb00010009be1e08bb000100837eceb4180001005bf0f045d8000100346311d7980001000cd53369580001008695e414b50001005f0805a675000100377a2738350001000fec48c9f500010089acf97552000100621f1b07120001003a913c98d200010013035e2a920001008cc40ed5ef00010065363067af0001003da851f96f000100161a738b2f0001008fdb24368c000100684d45c84c00010040bf675a0c000100193188ebcc00010092f23997290001006b645b28e900010043d67cbaa90001001c489e4c6900010096094ef7c60001006e7b70898600010046ed921b460001001f5fb3ad060001009920645863000100719285ea230001004a04a77be30001002276c90da30001009c3779b90000010074a99b4ac00001004d1bbcdc80000100258dde6e400001009c3779b90000010077c0b0ab5d0001005032d23d1d00010028a4f3cedd000100011715609d0001007ad7c60bfa0001005349e79dba0001002bbc092f7a000100042e2ac13a0001007deedb6c970001005660fcfe570001002ed31e901700010007454021d70000000000000000
def sGm (_ : Unit) : Nat := 0x1000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000000
def sMaA (_ : Unit) : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00001000000000000000
def sMaY (_ : Unit) : Nat := 0x1fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe00000001fffffffe0000000000000100000000000000
def sMu (_ : Unit) : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000004000000000000
def sVm (_ : Unit) : Nat := 0x80000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000000000000000000080000000000000008000000000000000800000000000000000000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000000000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000000000000000000000000100000000000
def sG (_ : Unit) : Nat := 0x200000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000200000
def sJ (_ : Unit) : Nat := 0x18f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f8f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f8f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f8f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f8f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f8f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f8f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f8f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f8f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f8f1e3c78f1e3c78f1e3c78f1e3c78ffff0000000000000000
def sK1 (_ : Unit) : Nat := 0x810204081020408102040810204081020408081020408102040810204081020408102040810204081020408102040810204080810204081020408102040810204081020408102040810204081020408102040808102040810204081020408102040810204081020408102040810204081020408081020408102040810204081020408102040810204081020408102040810204080810204081020408102040810204081020408102040810204081020408102040808102040810204081020408102040810204081020408102040810204081020408081020408102040810204081020408102040810204081020408102040810204080810204081020408102040810204081020408102040810204081020408102040808102040810204081020408102040800000000000000000000000000000000000
def sK2 (_ : Unit) : Nat := 0x2040810204081020408102040810204081000204081020408102040810204081020408102040810204081020408102040810002040810204081020408102040810204081020408102040810204081020408100020408102040810204081020408102040810204081020408102040810204081000204081020408102040810204081020408102040810204081020408102040810202040810204081020408102040810204081020408102040810204081020408102020408102040810204081020408102040810204081020408102040810204081020204081020408102040810204081020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def sM (_ : Unit) : Nat := 0x50000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000007

/-- `t = 2` (r20ca b12: f13's 261-entry row with f17's items A, B, C): a generator on 261 lanes at pitch 64 with the
one-limb multipliers c1 2^33 and c2 2^32, whose gather mod 2^320 - 2^59 is 2^59 times the row with a 2-cell halo turned by
80 entries (bit q of the quotient part holds entry (q + 143) mod 261 of row, row0, row1, 0, row254, row255);
X = J lor (G R) with the frame from bit 80 and J zero below bit 64; piece 29 2^59 on 7-bit slots at bits
260 k + 7 i - 60 (37 per period of 260, from bit 80); piece 7 + 5 2^260 + 5 2^520; one remainder mod 2^261 - 1.
Every tail value before the answer is a multiple of 2^64. -/
def coreY2 (n : Nat) : Nat :=
  let X := Nat.add (sCt ()) (Nat.mul (sGm ()) n)
  let A := Nat.land (sMaA ()) (Nat.xor X (Nat.mul 65536 X))
  let Y := Nat.land (sMaY ()) (Nat.mul 0xffd66a5a00000000 A)
  let U := Nat.land (sMu ()) (Nat.xor Y (Nat.mul 32768 Y))
  let V := Nat.land (sVm ()) (Nat.mul 0x846ca68b00000000 U)
  let R := Nat.mod V (Nat.sub (Nat.shiftLeft 1 320) (Nat.shiftLeft 1 59))
  let X1 := Nat.lor (sJ ()) (Nat.mul (sG ()) R)
  let Y1 := Nat.land (sK1 ()) (Nat.mul 0xe800000000000000 X1)
  Nat.mod (Nat.land (sK2 ()) (Nat.mul (sM ()) Y1)) (Nat.sub (Nat.shiftLeft 1 261) 1)

theorem rot_swap (P : Nat) : P * 2 ^ 62 % (2 ^ 256 - 1) * 2 ^ 64 % (2 ^ 256 - 1) =
    P * 2 ^ 64 % (2 ^ 256 - 1) * 2 ^ 62 % (2 ^ 256 - 1) := by
  rw [mm, mm, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (2 ^ 62) (2 ^ 64)]

theorem lor_two_pow_mul (s a b : Nat) : 2 ^ s * a ||| 2 ^ s * b = 2 ^ s * (a ||| b) := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_or, Nat.testBit_two_pow_mul]
  cases decide (j ≥ s) <;> simp

theorem stepW_eq (W : Nat) : stepW W = stepU W := by
  unfold stepW stepU
  rw [show Nat.add W W = Nat.mul 2 W by rw [p_add, p_mul]; omega]

theorem evolveW_eq : ∀ t W, evolveW t W = evolveU t W := by
  intro t
  induction t with
  | zero => intro W; rfl
  | succ t ih =>
    intro W
    show evolveW t (stepW W) = evolveU t (stepU W)
    rw [ih, stepW_eq]

/-- The step commutes with `2^s` (xor, or, subtraction and doubling all do). -/
theorem stepU_scale (s W : Nat) : stepU (2 ^ s * W) = 2 ^ s * stepU W := by
  unfold stepU
  dsimp only
  simp only [p_xor, p_mul, p_lor, p_sub]
  rw [Nat.mul_left_comm 2 (2 ^ s) W, xor_two_pow_mul, ← Nat.mul_sub, lor_two_pow_mul]

theorem evolveU_scale (s : Nat) : ∀ t W, evolveU t (2 ^ s * W) = 2 ^ s * evolveU t W := by
  intro t
  induction t with
  | zero => intro W; rfl
  | succ t ih => intro W; rw [evolveU_succ, evolveU_succ, stepU_scale, ih]

/-- The zero-low copy `(2^64 + 2^320) E = 2^64 (1 + 2^256) E`: the steps commute with `2^64`, so the read-out
at 128 is the staged read-out at `62 + 2`. -/
theorem windowW (E : Nat) :
    (2 ^ 256 - 1) &&& (evolveW 2 ((2 ^ 64 + 2 ^ 320) * E) >>> 128) =
      (2 ^ 256 - 1) &&& (evolveU 2 ((1 + 2 ^ 256) * E) >>> (62 + 2)) := by
  have e : (2 ^ 64 + 2 ^ 320 : Nat) * E = 2 ^ 64 * ((1 + 2 ^ 256) * E) := by
    rw [show (2 : Nat) ^ 320 = 2 ^ 64 * 2 ^ 256 from Nat.pow_add 2 64 256, ← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
  rw [show (62 + 2 : Nat) = 64 from rfl, evolveW_eq, e, evolveU_scale, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by decide,
    Nat.mul_div_mul_left _ _ (by decide : 0 < 2 ^ 64)]

theorem genY_E (t n seed Ct : Nat) (ht : t ≤ 31) (hs : seed < 2 ^ 32) (hn : n = t * 2 ^ 32 + seed)
    (hCt : Ct = 2 ^ 64 * pack 65 (fun l => if l = 64 then 2 else xL 0 (fE64 l) + (2 ^ 48 - t * 2 ^ 32)) 256) :
    genE Ct (yGmE ()) (yMa ()) (yMu ()) (yVmE ()) n =
      pack 1 (fun j => gR seed (eCell (193 * j % 256))) 256 * 2 ^ 62 % (2 ^ 256 - 1) := by
  have hP : pack 1 (fun j => gR seed (fE64 (193 * j % 256))) 256 < 2 ^ 256 - 1 :=
    pack1_lt_ones _ (fun i _ => gR_lt2 _ _) 81 (by decide) (by simp [gR, fE64, eCell])
  rw [hCt, yGmE_pk, yMa_pk, yMu_pk, yVmE_pk, genE_scale,
    genF_eq fE64 64 17 81 t n seed _ _ _ _ _ ht hs hn rfl rfl rfl rfl rfl fE64_facts (by decide)
      (by simp [fE64, eCell]) (fun l _ => eCell_lt _),
    rot_swap, rotQ fE64 eCell seed fE64_rot hP]

theorem coreY8_spec (n : Nat) (hn : Nat.shiftRight n 32 = 8) :
    coreY8 n = encodeRow (iterRow 8 (initRowFor (Nat.land n 0xffffffff))) := by
  have ⟨hs, _⟩ := coreE_split 8 n hn
  unfold coreY8
  rw [genQ8 n hn]
  exact tailQ8_spec _ hs

theorem coreY4_spec (n : Nat) (hn : Nat.shiftRight n 32 = 4) :
    coreY4 n = encodeRow (iterRow 4 (initRowFor (Nat.land n 0xffffffff))) := by
  have ⟨hs, _⟩ := coreE_split 4 n hn
  unfold coreY4
  rw [genQ4 n hn]
  exact tailQ4_spec _ hs

/-! ## `t = 2` on a 261-entry row with 7-bit slots of period 260 (r20ca b8, b9, b10, b12): proof of `coreY2`

Lane `l` of the 261-lane generator outputs at bit `64 l + 191` (one-limb multipliers, `genVW_scale`). The gather is `2^59 R`
with `R` the remainder of the lane sum at bits `64 l + 132` mod `2^261 - 1`: the residue `(64 l + 132) mod 261` is bit `q` of
`R`, which holds entry `(q + 143) mod 261` of `A = (row0 .. row255, row0, row1, 0, row254, row255)`.
Entry kinds: one (entries 0, 256), zero (1, 257, 258), cell (the rest, cell `sCell a`).
The tail is read on a scaled frame (`zBridge`): `2^63 J`, `2^4 K1`, `2^4 K2`, the multiplier 29 and the frame at bit 143.
There slot `(k, i)` with `i < 37` sits at bit `3 + 260 k + 7 i` (true bit `260 k + 7 i - 60`); its flat index `37 k + i`
runs from 20 to 353. The read-out bit of a slot is true bit `260 k + 7 i + 5` (`zPi`, scaled `sPi`). -/

/-- Constant-one entries. -/
def sOne (a : Nat) : Bool := decide (a = 0) || decide (a = 256)
/-- Zero entries. -/
def sZero (a : Nat) : Bool := decide (a = 1) || (decide (257 ≤ a) && decide (a ≤ 258))
/-- Entry 258 (zero, not a cell). -/
def sGarb (a : Nat) : Bool := decide (258 ≤ a) && decide (a ≤ 258)
/-- Cell held by entry `a` (entries 1 and 257 hold cell 1, which is 0). -/
def sCell (a : Nat) : Nat := if a < 256 then a else if a ≤ 257 then a - 256 else a - 5
/-- Entry of lane `l`. -/
def sEnt (l : Nat) : Nat := ((64 * l + 132) % 261 + 143) % 261
/-- Lane `l` of the generator literals and its value. -/
def sCtL (l : Nat) : Nat :=
  if sOne (sEnt l) then 2 else if sZero (sEnt l) then 0 else xL 0 (sCell (sEnt l)) + (2 ^ 48 - 2 * 2 ^ 32)
def sGmL (l : Nat) : Nat := if sOne (sEnt l) || sZero (sEnt l) then 0 else 1
def sVmL (l : Nat) : Nat := if sZero (sEnt l) then 0 else 1
def sLane (seed l : Nat) : Nat := if sOne (sEnt l) then 2 else if sZero (sEnt l) then 0 else xL seed (sCell (sEnt l))
/-- Lane of residue `q` (`64` is a unit mod `261`, inverse `208`). -/
def sIota (q : Nat) : Nat := 208 * (q + 129) % 261
/-- Two-level pack: periods of 260 bits, each holding 37 slots of 7 bits. -/
def pk2 (f : Nat → Nat → Nat) (K : Nat) : Nat := pack 260 (fun k => pack 7 (f k) 37) K
/-- Slots of the frame and the kept read-out slots (period `k`, class `i`). -/
def sSl (k i : Nat) : Bool := decide (20 ≤ 37 * k + i) && decide (37 * k + i < 354) && decide (i < 37)
def sKp (k i : Nat) : Bool :=
  decide (94 ≤ 37 * k + i) && decide (37 * k + i < 354) && decide (i < 37) && decide ((260 * k + 7 * i + 5) % 261 < 256)
/-- Read-out bit of the flat slot `s = 37 k + i`, the flat slot of a bit, and the flat slot of output bit `r`. -/
def sPi (s : Nat) : Nat := 260 * (s / 37) + 7 * (s % 37) + 9
def sIo (q : Nat) : Nat := 37 * ((q - 9) / 260) + (q - 9) % 260 / 7
/-- True read-out bit of the flat slot `s` (`sPi s = zPi s + 4` on the scaled frame). -/
def zPi (s : Nat) : Nat := 260 * (s / 37) + 7 * (s % 37) + 5
def sRhoK (r : Nat) : Nat :=
  if r % 7 = 3 then (if r < 143 then 9 else 2) else if r % 7 < 3 then 5 - r % 7 else 12 - r % 7
def sRho (r : Nat) : Nat := 37 * sRhoK r + (r + sRhoK r - 5) / 7

set_option maxRecDepth 100000 in
theorem sCt_pk : (sCt ()) = 2 ^ 64 * pack 64 sCtL 261 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sGm_pk : (sGm ()) = 2 ^ 64 * pack 64 sGmL 261 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sMaA_pk : (sMaA ()) = 2 ^ 64 * (2 ^ 16 * pack 64 (fun _ => 2 ^ 32 - 1) 261) + 2 ^ 60 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sMaY_pk : (sMaY ()) = 2 ^ 33 * (2 ^ 64 * (2 ^ 16 * pack 64 (fun _ => 2 ^ 32 - 1) 261)) + 2 ^ 56 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sMu_pk : (sMu ()) = 2 ^ 33 * (2 ^ 64 * (2 ^ 31 * pack 64 (fun _ => 2 ^ 32 - 1) 261)) + 2 ^ 50 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sVm_pk : (sVm ()) = 2 ^ 65 * (2 ^ 64 * (2 ^ 31 * (0x80000000 * pack 64 sVmL 261))) + 2 ^ 44 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sG_pk : (sG ()) = 2 ^ 21 * pack 261 (fun _ => 1) 9 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sJ_eq : 2 ^ 63 * (sJ ()) =
    (2 ^ 2488 - 1) ^^^ (2 ^ 3 * pk2 (fun k i => if sSl k i then 7 else 0) 10 + (2 ^ 127 - 1)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sZm_lt : 2 ^ 3 * pk2 (fun k i => if sSl k i then 7 else 0) 10 + (2 ^ 127 - 1) < 2 ^ 2488 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sK1_pk : 2 ^ 4 * (sK1 ()) = 2 ^ 7 * pk2 (fun k i => if sSl k i then 1 else 0) 10 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sK2_pk : 2 ^ 4 * (sK2 ()) = 2 ^ 9 * pk2 (fun k i => if sKp k i then 1 else 0) 10 := by decide +kernel
theorem sM_eq : (sM ()) = 7 + 5 * 2 ^ 260 + 5 * 2 ^ 520 := by decide +kernel

set_option maxRecDepth 100000 in
theorem sIota_facts : ∀ q < 261, sIota q < 261 ∧ (64 * sIota q + 132) % 261 = q ∧ sEnt (sIota q) = (q + 143) % 261 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sIota_inv : ∀ l < 261, sIota ((64 * l + 132) % 261) = l := by decide +kernel
set_option maxRecDepth 100000 in
theorem sEnt_facts : ∀ a < 261, sGarb a = true ∨ (sGarb a = false ∧ sZero a = true ∧ sCell a = 1) ∨
    (sZero a = false ∧ sOne a = true ∧ sCell a = 0) ∨
    (sZero a = false ∧ sOne a = false ∧ 2 ≤ sCell a ∧ sCell a < 256) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sRho_facts : ∀ r < 256, sKp (sRho r / 37) (sRho r % 37) = true ∧ zPi (sRho r) % 261 = r ∧ sRho r < 370 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sRho_inv : ∀ s < 370, sKp (s / 37) (s % 37) = true → sRho (zPi s % 261) = s := by decide +kernel
set_option maxRecDepth 100000 in
/-- The cells read by the two-step cell of output bit `r`: the slot of `r` moved down by `d` periods, window bit `j`, is
cell `r - 2 + d + j` (mod 256). -/
theorem sMap : ∀ r < 256, 2 ≤ sRho r / 37 ∧ ∀ d < 3, sSl (sRho r / 37 - d) (sRho r % 37) = true ∧ ∀ j < 3,
    sGarb (((260 * (sRho r / 37 - d) + 7 * (sRho r % 37) + 121 + j) % 261 + 143) % 261) = false ∧
    sCell (((260 * (sRho r / 37 - d) + 7 * (sRho r % 37) + 121 + j) % 261 + 143) % 261) = (r + 254 + d + j) % 256 := by
  decide +kernel
theorem sZero_115 : sGarb (sEnt (sIota 115)) = true := by decide +kernel

/-- Piece 1 on a 7-bit slot: bit 4 does not depend on the carry from the slot below. -/
theorem p1S (a b c : Bool) (cy : Nat) (hcy : cy ≤ 1) :
    ((7 - (a.toNat + 2 * b.toNat + 4 * c.toNat)) * 29 % 128 + cy).testBit 4 = rule110 a b c := by
  rcases (show cy = 0 ∨ cy = 1 by omega) with h | h <;> subst h <;> cases a <;> cases b <;> cases c <;> decide
theorem p2S (x y z : Bool) :
    ((!z).toNat * 7 + (!y).toNat * 5 + (!x).toNat * 5).testBit 2 = rule110 z y x := by
  cases x <;> cases y <;> cases z <;> decide
theorem win7 (a b c : Bool) (j : Nat) (hj : j < 8) :
    (7 - (a.toNat + 2 * b.toNat + 4 * c.toNat)).testBit j =
      ((decide (j = 0) && !a) || (decide (j = 1) && !b) || (decide (j = 2) && !c)) := by
  cases a <;> cases b <;> cases c <;> revert j <;> decide

theorem sEnt_lt (l : Nat) : sEnt l < 261 := Nat.mod_lt _ (by decide)

theorem sCell_lane (l : Nat) (h1 : sOne (sEnt l) = false) (h2 : sZero (sEnt l) = false) : sCell (sEnt l) < 256 := by
  rcases sEnt_facts _ (sEnt_lt l) with h | h | h | h
  · unfold sGarb at h; unfold sZero at h2; simp at h h2; omega
  · rw [h.2.1] at h2; exact absurd h2 (by decide)
  · rw [h.2.1] at h1; exact absurd h1 (by decide)
  · exact h.2.2.2

/-- The lane computation on 261 lanes (as `genF_eq`): lane `l` outputs its bit at `64 l + 62`. -/
theorem genV_eq (n seed : Nat) (hs : seed < 2 ^ 32) (hn : n = 2 * 2 ^ 32 + seed) :
    genV (pack 64 sCtL 261) (pack 64 sGmL 261) (2 ^ 16 * pack 64 (fun _ => 2 ^ 32 - 1) 261)
      (2 ^ 16 * pack 64 (fun _ => 2 ^ 32 - 1) 261) (2 ^ 31 * pack 64 (fun _ => 2 ^ 32 - 1) 261)
      (2 ^ 31 * (0x80000000 * pack 64 sVmL 261)) n =
      2 ^ 62 * pack 64 (fun l => if sZero (sEnt l) then 0 else rbF (sLane seed l)) 261 := by
  have hd : (1 : Nat) ≤ 64 := by decide
  have h32 : (2 : Nat) ^ 32 - 1 < 2 ^ 64 := by decide
  have hXN : pack 64 sCtL 261 + pack 64 sGmL 261 * n = pack 64 (sLane (seed + 2 ^ 48)) 261 := by
    rw [pack_mul, pack_add]
    apply pack_congr; intro i _
    unfold sCtL sGmL sLane
    by_cases h1 : sOne (sEnt i) = true
    · simp [h1]
    · by_cases h2 : sZero (sEnt i) = true
      · simp [h1, h2]
      · simp only [h1, h2, Bool.false_eq_true, ite_false, Bool.or_self, Nat.one_mul]
        unfold xL
        subst hn
        omega
  have hxb : ∀ i < 261, sLane (seed + 2 ^ 48) i < 2 ^ 64 := by
    intro i _
    unfold sLane
    by_cases h1 : sOne (sEnt i) = true
    · rw [ite_eq_left h1]; decide
    · by_cases h2 : sZero (sEnt i) = true
      · rw [ite_eq_right h1, ite_eq_left h2]; decide
      · rw [ite_eq_right h1, ite_eq_right h2, xL_add48]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (xL_lt seed _ hs
          (sCell_lane i (by simpa using h1) (by simpa using h2))) _) (by decide)
  have hA : pack 64 (fun _ => 2 ^ 32 - 1) 261 &&& (pack 64 (sLane (seed + 2 ^ 48)) 261 ^^^
      (pack 64 (sLane (seed + 2 ^ 48)) 261 >>> 16)) = pack 64 (fun l => aF (sLane seed l)) 261 := by
    rw [Nat.and_comm, pack_xorshr_mask 64 hd 261 _ hxb 16 32 (by decide) (by decide)]
    apply pack_congr; intro i _
    show aF (sLane (seed + 2 ^ 48) i) = aF (sLane seed i)
    unfold sLane
    split
    · rfl
    · split
      · rfl
      · rw [xL_add48, aF_add48]
  have hY : pack 64 (fun _ => 2 ^ 32 - 1) 261 &&& (0x7feb352d * pack 64 (fun l => aF (sLane seed l)) 261) =
      pack 64 (fun l => yF (sLane seed l)) 261 := by
    rw [Nat.and_comm, Nat.mul_comm, pack_mul, pack_land 64 hd 261 _ _
      (fun i _ => by
        have : aF (sLane seed i) < 2 ^ 32 := Nat.and_lt_two_pow _ (by decide)
        omega) (fun _ _ => h32)]
    rfl
  have hyb : ∀ i < 261, yF (sLane seed i) < 2 ^ 64 := fun i _ =>
    Nat.lt_of_lt_of_le (Nat.and_lt_two_pow _ (show 2 ^ 32 - 1 < 2 ^ 32 by decide)) (by decide)
  have hU : pack 64 (fun _ => 2 ^ 32 - 1) 261 &&& (pack 64 (fun l => yF (sLane seed l)) 261 ^^^
      (pack 64 (fun l => yF (sLane seed l)) 261 >>> 15)) = pack 64 (fun l => uF (sLane seed l)) 261 := by
    rw [Nat.and_comm]
    exact pack_xorshr_mask 64 hd 261 _ hyb 15 32 (by decide) (by decide)
  have hV : (0x80000000 * pack 64 sVmL 261) &&& (0x846ca68b * pack 64 (fun l => uF (sLane seed l)) 261) =
      pack 64 (fun l => if sZero (sEnt l) then 0 else rbF (sLane seed l)) 261 * 2 ^ 31 := by
    rw [Nat.and_comm, Nat.mul_comm 0x846ca68b, Nat.mul_comm 0x80000000, pack_mul, pack_mul,
      pack_land 64 hd 261 _ _ (fun i _ => by have := uF_lt (sLane seed i); omega)
        (fun i _ => by unfold sVmL; split <;> decide), pack_mul]
    apply pack_congr; intro i _
    rw [show (0x80000000 : Nat) = 2 ^ 31 by decide]
    unfold rbF sVmL
    by_cases h : sZero (sEnt i) = true
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right h, Nat.one_mul, and_pow_eq]
      split <;> simp
  unfold genV
  dsimp only
  rw [hXN, show (65536 : Nat) = 2 ^ 16 by decide, xs1, hA,
    Nat.mul_left_comm 0x7feb352d (2 ^ 16), land_two_pow_mul, hY,
    show (32768 : Nat) = 2 ^ 15 by decide, xs3 16 15 31 _ _ rfl, hU,
    Nat.mul_left_comm 0x846ca68b (2 ^ 31), land_two_pow_mul, hV]
  rw [Nat.mul_comm _ (2 ^ 31), ← Nat.mul_assoc, ← Nat.pow_add]

/-!  The gather: one remainder mod `2^261 - 1` -/

/-- `∑_{l<k} c l * 2^(π l)`. -/
def psumG (π c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => psumG π c k + c k * 2 ^ (π k)

theorem pow_mod261 (a : Nat) : 2 ^ a % (2 ^ 261 - 1) = 2 ^ (a % 261) % (2 ^ 261 - 1) := by
  have e1 : (2 : Nat) ^ 261 % (2 ^ 261 - 1) = 1 := by decide
  conv => lhs; rw [← Nat.div_add_mod a 261, Nat.pow_add, Nat.pow_mul]
  have e2 : 1 % (2 ^ 261 - 1) = 1 := by decide
  rw [Nat.mul_mod, Nat.pow_mod, e1, Nat.one_pow, e2, Nat.one_mul, Nat.mod_mod]

theorem pack_mod261 (d e : Nat) (c : Nat → Nat) (k : Nat) :
    pack d c k * 2 ^ e % (2 ^ 261 - 1) = psumG (fun l => (d * l + e) % 261) c k % (2 ^ 261 - 1) := by
  induction k with
  | zero => simp [pack, psumG]
  | succ k ih =>
    simp only [pack, psumG]
    rw [Nat.add_mul, Nat.add_mod, ih, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_mod (c k), pow_mod261,
      ← Nat.mul_mod, ← Nat.add_mod]

theorem tb_add_pow (a p q : Nat) (h : a.testBit p = false) :
    (a + 2 ^ p).testBit q = (a.testBit q || decide (p = q)) := by
  rw [add_eq_or_of_and _ _ (by rw [and_pow_eq, ite_eq_right (by simp [h])]), Nat.testBit_or, Nat.testBit_two_pow]

theorem psum_tb (π ι c : Nat → Nat) (k : Nat) (hc : ∀ l < k, c l < 2) (hι : ∀ l < k, c l = 1 → ι (π l) = l) :
    ∀ q, (psumG π c k).testBit q = (decide (ι q < k) && decide (π (ι q) = q) && decide (c (ι q) = 1)) := by
  induction k with
  | zero => intro q; simp [psumG]
  | succ k ih =>
    intro q
    have ih' := ih (fun l hl => hc l (by omega)) (fun l hl h => hι l (by omega) h)
    simp only [psumG]
    have hck := hc k (by omega)
    rcases (show c k = 0 ∨ c k = 1 by omega) with h0 | h1
    · rw [h0, Nat.zero_mul, Nat.add_zero, ih' q]
      by_cases hq : ι q = k
      · rw [hq]; simp [h0]
      · have e : decide (ι q < k + 1) = decide (ι q < k) := decide_eq_decide.mpr (by omega)
        rw [e]
    · rw [h1, Nat.one_mul]
      have hk : ι (π k) = k := hι k (by omega) h1
      have hb : (psumG π c k).testBit (π k) = false := by rw [ih' (π k), hk]; simp
      rw [tb_add_pow _ _ _ hb, ih' q]
      by_cases hq : q = π k
      · subst hq; rw [hk]; simp [h1]
      · by_cases hι' : ι q = k
        · rw [hι']; simp [Ne.symm hq]
        · have e : decide (ι q < k + 1) = decide (ι q < k) := decide_eq_decide.mpr (by omega)
          rw [e]
          simp [Ne.symm hq]

theorem lt_of_tb (x n : Nat) (h : ∀ i, n ≤ i → x.testBit i = false) : x < 2 ^ n := by
  rcases Nat.lt_or_ge x (2 ^ n) with hx | hx
  · exact hx
  · exfalso
    have hl : n ≤ Nat.log2 x := by
      have hx0 : x ≠ 0 := by have := Nat.two_pow_pos n; omega
      exact (Nat.le_log2 hx0).2 hx
    have := h _ hl
    rw [Nat.testBit_log2 (by have := Nat.two_pow_pos n; omega)] at this
    exact absurd this (by decide)

/-- The gather delivers bit `q` of `R'` from lane `sIota q`. -/
theorem gather (b : Nat → Nat) (hb : ∀ l < 261, b l < 2) (h115 : b (sIota 115) = 0) :
    (pack 64 b 261 * 2 ^ 132 % (2 ^ 261 - 1) < 2 ^ 261) ∧ ∀ q, (pack 64 b 261 * 2 ^ 132 % (2 ^ 261 - 1)).testBit q =
      (decide (q < 261) && decide (b (sIota q) = 1)) := by
  have htb := psum_tb (fun l => (64 * l + 132) % 261) sIota b 261 hb (fun l hl _ => sIota_inv l hl)
  have htb' : ∀ q, (psumG (fun l => (64 * l + 132) % 261) b 261).testBit q =
      (decide (q < 261) && decide (b (sIota q) = 1)) := by
    intro q
    rw [htb q]
    by_cases hq : q < 261
    · have f := sIota_facts q hq
      simp [hq, f.1, f.2.1]
    · have : (64 * sIota q + 132) % 261 ≠ q := by have := Nat.mod_lt (64 * sIota q + 132) (show 261 > 0 by decide); omega
      simp [hq, this]
  have hlt : psumG (fun l => (64 * l + 132) % 261) b 261 < 2 ^ 261 :=
    lt_of_tb _ _ (fun i hi => by rw [htb' i]; simp; omega)
  have hne : psumG (fun l => (64 * l + 132) % 261) b 261 ≠ 2 ^ 261 - 1 := by
    intro h
    have := htb' 115
    rw [h, Nat.testBit_two_pow_sub_one, h115] at this
    exact absurd this (by decide)
  have hlt' : psumG (fun l => (64 * l + 132) % 261) b 261 < 2 ^ 261 - 1 := by omega
  rw [pack_mod261, Nat.mod_eq_of_lt hlt']
  exact ⟨hlt, htb'⟩

/-- The normalised gather divisor: `2^320 - 2^59 = 2^59 (2^261 - 1)` and the lane sum is a multiple of `2^59`. -/
theorem gather59 (P : Nat) : P * 2 ^ 191 % (2 ^ 320 - 2 ^ 59) = 2 ^ 59 * (P * 2 ^ 132 % (2 ^ 261 - 1)) := by
  rw [show (2 : Nat) ^ 320 - 2 ^ 59 = 2 ^ 59 * (2 ^ 261 - 1) by decide,
    show (2 : Nat) ^ 191 = 2 ^ 59 * 2 ^ 132 by decide, Nat.mul_left_comm, Nat.mul_mod_mul_left]

theorem psum_mod261 (π c : Nat → Nat) (k : Nat) :
    psumG π c k % (2 ^ 261 - 1) = psumG (fun l => π l % 261) c k % (2 ^ 261 - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [psumG]
    rw [Nat.add_mod, ih, Nat.mul_mod (c k), pow_mod261, ← Nat.mul_mod, ← Nat.add_mod]

/-!  Two-level packs: periods of 260 bits holding 37 slots of 7 bits -/

def shk (m : Nat) (f : Nat → Nat) (s : Nat) : Nat := if s < m then 0 else f (s - m)

theorem pack_shk (d m e : Nat) (he : e = d * m) (f : Nat → Nat) :
    ∀ k, pack d f k * 2 ^ e = pack d (shk m f) (k + m) := by
  subst he
  intro k
  induction k with
  | zero =>
    rw [Nat.zero_add, pack_zero d _ m (fun i hi => by simp [shk, hi])]
    simp [pack]
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega]
    simp only [pack]
    rw [Nat.add_mul, ih, show shk m f (k + m) = f k by unfold shk; rw [ite_eq_right (by omega), Nat.add_sub_cancel]]
    rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_add]

theorem shk_le (m : Nat) (f : Nat → Nat) (b : Nat) (h : ∀ s, f s ≤ b) (s : Nat) : shk m f s ≤ b := by
  unfold shk; split
  · omega
  · exact h _

theorem pack_one (d : Nat) (f : Nat → Nat) : pack d f 1 = f 0 := by simp [pack]

theorem pk2_mul (f : Nat → Nat → Nat) (c K : Nat) : pk2 f K * c = pk2 (fun k i => f k i * c) K := by
  unfold pk2
  rw [pack_mul]
  exact pack_congr 260 _ _ K (fun k _ => pack_mul 7 (f k) c 37)

theorem pk2_add (f g : Nat → Nat → Nat) (K : Nat) : pk2 f K + pk2 g K = pk2 (fun k i => f k i + g k i) K := by
  unfold pk2
  rw [pack_add]
  exact pack_congr 260 _ _ K (fun k _ => pack_add 7 (f k) (g k) 37)

theorem pk2_tail (f : Nat → Nat → Nat) (K K' : Nat) (hK : K ≤ K') (h0 : ∀ k i, K ≤ k → f k i = 0) :
    pk2 f K' = pk2 f K := by
  unfold pk2
  exact pack_tail 260 _ K K' hK (fun k h1 _ => pack_zero 7 _ 37 (fun i _ => h0 k i h1))

theorem pk2_shk (m e : Nat) (he : e = 260 * m) (f : Nat → Nat → Nat) (K : Nat) :
    pk2 f K * 2 ^ e = pk2 (fun k i => shk m (fun k' => f k' i) k) (K + m) := by
  unfold pk2
  rw [pack_shk 260 m e he]
  apply pack_congr; intro k _
  unfold shk
  by_cases h : k < m
  · simp only [ite_eq_left h]
    exact (pack_zero 7 _ 37 (fun _ _ => rfl)).symm
  · simp only [ite_eq_right h]

theorem testBit_pk2 (f : Nat → Nat → Nat) (K : Nat) (hf : ∀ k i, f k i < 2 ^ 7) (q : Nat) :
    (pk2 f K).testBit q =
      (decide (q / 260 < K) && (decide (q % 260 / 7 < 37) && (f (q / 260) (q % 260 / 7)).testBit (q % 260 % 7))) := by
  unfold pk2
  rw [testBit_pack 260 (by decide) _ K (fun k _ => Nat.lt_of_lt_of_le (pack_lt 7 (f k) 37 (fun i _ => hf k i))
    (Nat.pow_le_pow_right (by decide) (by decide))), testBit_pack 7 (by decide) _ 37 (fun i _ => hf _ i)]

/-- Coordinates of bit `q` above offset `o`: period `k`, class `i` (37 is the spare bit), bit `j` of the slot. -/
theorem slot_coords (q o : Nat) (hq : o ≤ q) :
    ∃ k i j, q = o + 260 * k + 7 * i + j ∧ j < 7 ∧ 7 * i + j < 260 ∧ (q - o) / 260 = k ∧ (q - o) % 260 / 7 = i ∧
      (q - o) % 260 % 7 = j :=
  ⟨(q - o) / 260, (q - o) % 260 / 7, (q - o) % 260 % 7, by omega, by omega, by omega, rfl, rfl, rfl⟩

/-- Coordinates of bit `j` of slot `(k, i)`. -/
theorem coords_of (k i j : Nat) (h : 7 * i + j < 260) (hj : j < 7) :
    (260 * k + 7 * i + j) / 260 = k ∧ (260 * k + 7 * i + j) % 260 / 7 = i ∧ (260 * k + 7 * i + j) % 260 % 7 = j := by
  have e : (260 * k + 7 * i + j) % 260 = 7 * i + j := by omega
  rw [e]
  omega

/-- Slot values below 255: the pack stays inside its period. -/
theorem pack7_lt (f : Nat → Nat) (hf : ∀ i, f i ≤ 254) (k : Nat) : pack 7 f k + 2 ≤ 2 * 2 ^ (7 * k) := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    simp only [pack]
    have e : (2 : Nat) ^ (7 * (k + 1)) = 128 * 2 ^ (7 * k) := by
      rw [show 7 * (k + 1) = 7 + 7 * k by omega, Nat.pow_add]
    have h := Nat.mul_le_mul_right (2 ^ (7 * k)) (hf k)
    rw [e]
    generalize (2 : Nat) ^ (7 * k) = T at ih h ⊢
    generalize f k * T = y at h ⊢
    omega

/-- Slots of 7 bits holding 8-bit values: bit `j` of slot `i` sees the slot value plus the carry of the slot below. -/
theorem tb_carry7 (f : Nat → Nat) (n : Nat) (hf : ∀ i, f i % 128 ≤ 126 ∧ f i ≤ 254) (i j : Nat) (hi : i < n) (hj : j < 7) :
    (pack 7 f n).testBit (7 * i + j) = (f i % 128 + shk 1 (fun i => f i / 128) i).testBit j := by
  have hc : ∀ s, shk 1 (fun i => f i / 128) s ≤ 1 :=
    shk_le 1 _ 1 (fun s => by have := hf s; show f s / 128 ≤ 1; omega)
  have e : pack 7 f n = pack 7 (fun i => (if i < n then f i % 128 else 0) + shk 1 (fun i => f i / 128) i) (n + 1) := by
    rw [← pack_add, ← pack_shk 7 1 7 rfl,
      pack_tail 7 (fun i => if i < n then f i % 128 else 0) n (n + 1) (by omega) (fun i h1 _ => ite_eq_right (by omega)),
      pack_mul, pack_add]
    apply pack_congr; intro s hs
    rw [ite_eq_left hs, show (2 : Nat) ^ 7 = 128 from rfl]
    omega
  rw [e, testBit_pack 7 (by decide) _ (n + 1) (fun s _ => by
      have h1 := hc s
      have h2 := hf s
      show (if s < n then f s % 128 else 0) + shk 1 (fun i => f i / 128) s < 128
      split <;> omega),
    show (7 * i + j) / 7 = i by omega, show (7 * i + j) % 7 = j by omega, decide_eq_true (show i < n + 1 by omega),
    Bool.true_and, ite_eq_left hi]

theorem tb_pk2_carry (f : Nat → Nat → Nat) (K : Nat) (hf : ∀ k i, f k i % 128 ≤ 126 ∧ f k i ≤ 254) (k i j : Nat)
    (hk : k < K) (hi : i < 37) (hj : j < 7) :
    (pk2 f K).testBit (260 * k + 7 * i + j) = (f k i % 128 + shk 1 (fun i => f k i / 128) i).testBit j := by
  unfold pk2
  rw [testBit_pack 260 (by decide) _ K (fun k _ => by
      have h := pack7_lt (f k) (fun i => (hf k i).2) 37
      exact Nat.lt_of_lt_of_le (show pack 7 (f k) 37 < 2 * 2 ^ (7 * 37) by omega) (by decide)),
    show (260 * k + 7 * i + j) / 260 = k by omega, show (260 * k + 7 * i + j) % 260 = 7 * i + j by omega,
    decide_eq_true hk, Bool.true_and]
  exact tb_carry7 (f k) 37 (hf k) i j hi hj

/-- A two-level pack whose first twenty slots are empty is a multiple of `2^140`. -/
theorem pk2_low (f : Nat → Nat → Nat) (K : Nat) (hf : ∀ i < 20, f 0 i = 0) : ∃ C, pk2 f (1 + K) = 2 ^ 140 * C := by
  refine ⟨pack 7 (fun j => f 0 (20 + j)) 17 + 2 ^ 120 * pack 260 (fun j => pack 7 (f (1 + j)) 37) K, ?_⟩
  have h0 : pack 7 (f 0) 37 = 2 ^ 140 * pack 7 (fun j => f 0 (20 + j)) 17 := by
    have h := pack_append 7 (f 0) 20 17
    rw [pack_zero 7 _ 20 hf, Nat.zero_add] at h
    exact h
  unfold pk2
  rw [pack_append 260 _ 1 K, pack_one, h0, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add]

/-- The complement of the scaled `J` adds `29 2^127 - 1` below the first slot (bit 143). -/
theorem tb_low28 (P C q : Nat) (h : P = 2 ^ 140 * C) (hq : 143 ≤ q) :
    (2 ^ 3 * P + (29 * 2 ^ 127 - 1)).testBit q = P.testBit (q - 3) := by
  subst h
  rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.testBit_two_pow_mul_add _ (by decide : 29 * 2 ^ 127 - 1 < 2 ^ (3 + 140)),
    ite_eq_right (by omega), Nat.testBit_two_pow_mul, decide_eq_true (show q - 3 ≥ 140 by omega), Bool.true_and,
    show q - (3 + 140) = q - 3 - 140 by omega]

/-- Ones of the complemented mask below the frame do not meet the frame. -/
theorem lowT (Zm GR L C0 G0 : Nat) (hZ : Zm = 2 ^ 143 * C0) (hG : GR = 2 ^ 143 * G0) (hL : L < 2 ^ 143) :
    Zm + L - ((Zm + L) &&& GR) = Zm - (Zm &&& GR) + L := by
  subst hZ hG
  have e : (2 ^ 143 * C0 + L) &&& 2 ^ 143 * G0 = 2 ^ 143 * C0 &&& 2 ^ 143 * G0 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hL, Nat.testBit_two_pow_mul,
      Nat.testBit_two_pow_mul]
    by_cases hj : j < 143
    · rw [ite_eq_left hj, decide_eq_false (show ¬ j ≥ 143 by omega)]; simp
    · rw [ite_eq_right hj, decide_eq_true (show j ≥ 143 by omega)]; simp
  rw [e]
  have hle : 2 ^ 143 * C0 &&& 2 ^ 143 * G0 ≤ 2 ^ 143 * C0 := Nat.and_le_left
  omega

/-- The tail on the scaled frame: `2^4` times the masked value is the staged form with `J`, `K1`, `K2` scaled by `2^63`,
`2^4`, `2^4`, the multiplier `29 2^59` replaced by `29` and the frame `G (2^59 R)` at bit 143. -/
theorem zBridge (K2 M K1 J G R : Nat) :
    2 ^ 4 * (K2 &&& M * (K1 &&& 0xe800000000000000 * (J ||| 2 ^ 21 * G * (2 ^ 59 * R)))) =
      2 ^ 4 * K2 &&& M * (2 ^ 4 * K1 &&& 29 * (2 ^ 63 * J ||| 2 ^ 143 * (G * R))) := by
  have e1 : ∀ X : Nat, 2 ^ 4 * (0xe800000000000000 * X) = 29 * (2 ^ 63 * X) := by
    intro X
    rw [show (0xe800000000000000 : Nat) = 29 * 2 ^ 59 by decide, show (2 : Nat) ^ 63 = 2 ^ 4 * 2 ^ 59 by decide]
    generalize (2 : Nat) ^ 4 = a
    generalize (2 : Nat) ^ 59 = b
    ac_rfl
  have e2 : 2 ^ 63 * (2 ^ 21 * G * (2 ^ 59 * R)) = 2 ^ 143 * (G * R) := by
    rw [show (2 : Nat) ^ 143 = 2 ^ 63 * (2 ^ 21 * 2 ^ 59) by decide]
    generalize (2 : Nat) ^ 63 = a
    generalize (2 : Nat) ^ 21 = b
    generalize (2 : Nat) ^ 59 = c
    ac_rfl
  rw [← land_two_pow_mul, Nat.mul_left_comm (2 ^ 4) M, ← land_two_pow_mul, e1, ← lor_two_pow_mul, e2]

/-- A read-out position moved up by `a` bits scales the sum by `2^a`. -/
theorem psum_shift (π c : Nat → Nat) (a : Nat) : ∀ k, psumG (fun s => π s + a) c k = 2 ^ a * psumG π c k := by
  intro k
  induction k with
  | zero => simp [psumG]
  | succ k ih =>
    simp only [psumG]
    rw [ih, Nat.mul_add, Nat.pow_add, Nat.mul_left_comm (2 ^ a) (c k), Nat.mul_comm (2 ^ a) (2 ^ (π k))]

/-!  The scaled frame: `2^63 X1 = 2^63 J lor 2^143 (G R)`, piece 1 by 29 on 7-bit slots at scaled bits `3 + 260 k + 7 i` -/

theorem sGR_tb (R : Nat) (hR : R < 2 ^ 261) (p : Nat) :
    (2 ^ 143 * (pack 261 (fun _ => 1) 9 * R)).testBit (143 + p) = (decide (p < 2349) && R.testBit (p % 261)) := by
  rw [Nat.testBit_two_pow_mul, decide_eq_true (show 143 + p ≥ 143 by omega), Bool.true_and,
    show 143 + p - 143 = p by omega, pack_mul,
    testBit_pack 261 (by decide) _ 9 (fun _ _ => by rw [Nat.one_mul]; exact hR), Nat.one_mul]
  have e : decide (p / 261 < 9) = decide (p < 2349) := decide_eq_decide.mpr (by omega)
  rw [e]

theorem sSl_b (k i : Nat) (h : sSl k i = true) : 20 ≤ 37 * k + i ∧ 37 * k + i < 354 ∧ i < 37 := by
  unfold sSl at h; simp at h; omega

theorem sKp_b (k i : Nat) (h : sKp k i = true) :
    94 ≤ 37 * k + i ∧ 37 * k + i < 354 ∧ i < 37 ∧ (260 * k + 7 * i + 5) % 261 < 256 := by
  unfold sKp at h; simp at h; omega

/-- Window bit `j` of slot `(k, i)` is bit `(260 k + 7 i + 121 + j) mod 261` of the gathered row. -/
theorem sGR_w (R : Nat) (hR : R < 2 ^ 261) (k i j : Nat) (hs : sSl k i = true) (hj : j < 3) :
    (2 ^ 143 * (pack 261 (fun _ => 1) 9 * R)).testBit (3 + 260 * k + 7 * i + j) =
      R.testBit ((260 * k + 7 * i + 121 + j) % 261) := by
  have hb := sSl_b k i hs
  rw [show 3 + 260 * k + 7 * i + j = 143 + (260 * k + 7 * i + j - 140) by omega, sGR_tb R hR,
    decide_eq_true (show 260 * k + 7 * i + j - 140 < 2349 by omega), Bool.true_and,
    show (260 * k + 7 * i + j - 140) % 261 = (260 * k + 7 * i + 121 + j) % 261 by omega]

/-- The window of slot `(k, i)` (frame bits `3 + 260 k + 7 i + j`, `j < 3`). -/
def wN (GR k i : Nat) : Nat :=
  (GR.testBit (3 + 260 * k + 7 * i + 0)).toNat + 2 * (GR.testBit (3 + 260 * k + 7 * i + 1)).toNat +
    4 * (GR.testBit (3 + 260 * k + 7 * i + 2)).toNat

theorem wN_le (GR k i : Nat) : wN GR k i ≤ 7 := by
  unfold wN
  cases GR.testBit (3 + 260 * k + 7 * i + 0) <;> cases GR.testBit (3 + 260 * k + 7 * i + 1) <;>
    cases GR.testBit (3 + 260 * k + 7 * i + 2) <;> decide

/-- The complemented window of slot `(k, i)`. -/
def zN (GR k i : Nat) : Nat := if sSl k i then 7 - wN GR k i else 0

theorem zN_le (GR k i : Nat) : zN GR k i ≤ 7 := by
  unfold zN; split <;> omega

theorem tb_ge (x j : Nat) (hx : x < 8) (hj : 3 ≤ j) : x.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hj)))

/-- The complemented windows: `Z = Zm - (Zm and GR)` holds `7 - w` in every slot. -/
theorem sZ_eq (GR : Nat) :
    2 ^ 3 * pk2 (fun k i => if sSl k i then 7 else 0) 10 -
        (2 ^ 3 * pk2 (fun k i => if sSl k i then 7 else 0) 10 &&& GR) = 2 ^ 3 * pk2 (zN GR) 10 := by
  rw [sub_submask _ _ (by rw [← Nat.and_assoc, Nat.and_self])]
  apply Nat.eq_of_testBit_eq; intro q
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul]
  by_cases hq : 3 ≤ q
  · rw [decide_eq_true (show q ≥ 3 from hq), Bool.true_and, Bool.true_and,
      testBit_pk2 _ 10 (fun k i => by split <;> decide),
      testBit_pk2 _ 10 (fun k i => by have := zN_le GR k i; show zN GR k i < 128; omega)]
    obtain ⟨k, i, j, hij, hj, hb, e1, e2, e3⟩ := slot_coords q 3 hq
    rw [e1, e2, e3]
    subst hij
    by_cases hs : sSl k i = true
    · have hb' := sSl_b k i hs
      unfold zN
      simp only [show k < 10 by omega, hb'.2.2, decide_true, Bool.true_and, ite_eq_left hs]
      unfold wN
      rw [win7 _ _ _ j (by omega)]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with h | h | h | h
      · subst h; cases GR.testBit (3 + 260 * k + 7 * i + 0) <;> simp
      · subst h; cases GR.testBit (3 + 260 * k + 7 * i + 1) <;> simp <;> decide
      · subst h; cases GR.testBit (3 + 260 * k + 7 * i + 2) <;> simp <;> decide
      · rw [tb_ge 7 j (by decide) h]
        simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
    · unfold zN
      rw [ite_eq_right hs, ite_eq_right hs]
      simp
  · simp [hq]

/-- Slot `(k, i)` of `Y1`: the complemented next cell of the window of the slot. -/
def aS (R k i : Nat) : Nat := if sSl k i then
  (!rule110 (R.testBit ((260 * k + 7 * i + 121 + 0) % 261)) (R.testBit ((260 * k + 7 * i + 121 + 1) % 261))
    (R.testBit ((260 * k + 7 * i + 121 + 2) % 261))).toNat
  else 0

theorem aS_le (R k i : Nat) : aS R k i ≤ 1 := by
  unfold aS; split
  · exact Nat.le_of_lt_succ (Bool.toNat_lt _)
  · omega

theorem sY1 (R : Nat) (hR : R < 2 ^ 261) :
    2 ^ 7 * pk2 (fun k i => if sSl k i then 1 else 0) 10 &&&
        29 * (((2 ^ 2488 - 1) ^^^ (2 ^ 3 * pk2 (fun k i => if sSl k i then 7 else 0) 10 + (2 ^ 127 - 1))) |||
          2 ^ 143 * (pack 261 (fun _ => 1) 9 * R)) = 2 ^ 7 * pk2 (aS R) 10 := by
  obtain ⟨C0, hC0⟩ : ∃ C, pk2 (fun k i => if sSl k i then 7 else 0) 10 = 2 ^ 140 * C :=
    pk2_low (fun k i => if sSl k i then 7 else 0) 9 (fun i hi => by
      show (if sSl 0 i then 7 else 0) = 0
      rw [ite_eq_right (fun h => by have := sSl_b 0 i h; omega)])
  have hZm : 2 ^ 3 * pk2 (fun k i => if sSl k i then 7 else 0) 10 = 2 ^ 143 * C0 := by
    rw [hC0, ← Nat.mul_assoc, ← Nat.pow_add]
  rw [or_split _ _ 2488 sZm_lt, lowT _ _ (2 ^ 127 - 1) C0 (pack 261 (fun _ => 1) 9 * R) hZm rfl (by decide)]
  generalize hGR : 2 ^ 143 * (pack 261 (fun _ => 1) 9 * R) = GR
  have hZ : 2 ^ 3 * pk2 (fun k i => if sSl k i then 7 else 0) 10 -
      (2 ^ 3 * pk2 (fun k i => if sSl k i then 7 else 0) 10 &&& GR) + (2 ^ 127 - 1) < 2 ^ 2488 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.sub_le _ _) _) sZm_lt
  rw [sZ_eq] at hZ ⊢
  have e28 : 29 * (2 ^ 3 * pk2 (zN GR) 10 + (2 ^ 127 - 1)) + 29 - 1 =
      2 ^ 3 * pk2 (fun k i => zN GR k i * 29) 10 + (29 * 2 ^ 127 - 1) := by
    rw [← pk2_mul]
    generalize pk2 (zN GR) 10 = P
    rw [show (2 : Nat) ^ 3 = 8 from rfl, show (2 : Nat) ^ 127 = 170141183460469231731687303715884105728 from rfl]
    omega
  obtain ⟨C, hC⟩ : ∃ C, pk2 (fun k i => zN GR k i * 29) 10 = 2 ^ 140 * C :=
    pk2_low (fun k i => zN GR k i * 29) 9 (fun i hi => by
      show zN GR 0 i * 29 = 0
      unfold zN
      rw [ite_eq_right (fun h => by have := sSl_b 0 i h; omega)])
  apply Nat.eq_of_testBit_eq; intro q
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul]
  by_cases hq : 7 ≤ q
  · rw [decide_eq_true (show q ≥ 7 from hq), Bool.true_and, Bool.true_and,
      testBit_pk2 _ 10 (fun k i => by split <;> decide),
      testBit_pk2 _ 10 (fun k i => by have := aS_le R k i; show aS R k i < 128; omega)]
    obtain ⟨k, i, j, hij, hj, hb, e1, e2, e3⟩ := slot_coords q 7 hq
    rw [e1, e2, e3]
    subst hij
    by_cases hs : sSl k i = true
    · have hb' := sSl_b k i hs
      simp only [show k < 10 by omega, hb'.2.2, decide_true, Bool.true_and, ite_eq_left hs]
      by_cases h0 : j = 0
      · subst h0
        rw [compl_mul 29 _ _ 2488 _ (by decide) hZ (by omega), e28, tb_low28 _ C _ hC (by omega),
          show 7 + 260 * k + 7 * i + 0 - 3 = 260 * k + 7 * i + 4 by omega,
          tb_pk2_carry _ 10 (fun k i => by
            have := zN_le GR k i
            show zN GR k i * 29 % 128 ≤ 126 ∧ zN GR k i * 29 ≤ 254
            omega) k i 4 (by omega) hb'.2.2 (by decide)]
        have hc : shk 1 (fun i => zN GR k i * 29 / 128) i ≤ 1 :=
          shk_le 1 _ 1 (fun s => by have := zN_le GR k s; show zN GR k s * 29 / 128 ≤ 1; omega) i
        generalize shk 1 (fun i => zN GR k i * 29 / 128) i = cy at hc
        unfold zN aS
        rw [ite_eq_left hs, ite_eq_left hs]
        unfold wN
        rw [p1S _ _ _ cy hc]
        subst hGR
        rw [sGR_w R hR k i 0 hs (by decide), sGR_w R hR k i 1 hs (by decide), sGR_w R hR k i 2 hs (by decide)]
        cases rule110 (R.testBit ((260 * k + 7 * i + 121 + 0) % 261)) (R.testBit ((260 * k + 7 * i + 121 + 1) % 261))
          (R.testBit ((260 * k + 7 * i + 121 + 2) % 261)) <;> rfl
      · have h1 : (1 : Nat).testBit j = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
        have h2 : (aS R k i).testBit j = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (aS_le R k i)
            (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))))
        rw [h1, h2, Bool.false_and]
    · have h2 : aS R k i = 0 := by unfold aS; rw [ite_eq_right hs]
      rw [ite_eq_right hs, h2]
      simp
  · rw [decide_eq_false (show ¬ q ≥ 7 from hq)]; simp

/-!  Piece 2: `7 + 5 2^260 + 5 2^520` adds the slots one and two periods below -/

theorem sY2 (a : Nat → Nat → Nat) (ha0 : ∀ k i, 10 ≤ k → a k i = 0) :
    (sM ()) * (2 ^ 7 * pk2 a 10) =
      2 ^ 7 * pk2 (fun k i => a k i * 7 + shk 1 (fun k' => a k' i) k * 5 + shk 2 (fun k' => a k' i) k * 5) 12 := by
  have p1 : pk2 a 10 * 2 ^ 260 = pk2 (fun k i => shk 1 (fun k' => a k' i) k) 12 := by
    rw [pk2_shk 1 260 (by decide)]
    exact (pk2_tail _ (10 + 1) 12 (by decide) (fun k i h => by
      show shk 1 (fun k' => a k' i) k = 0
      unfold shk
      rw [ite_eq_right (by omega)]
      exact ha0 _ i (by omega))).symm
  have p2 : pk2 a 10 * 2 ^ 520 = pk2 (fun k i => shk 2 (fun k' => a k' i) k) 12 := by
    rw [pk2_shk 2 520 (by decide)]
  have p0 : pk2 a 10 = pk2 a 12 := (pk2_tail a 10 12 (by decide) ha0).symm
  have alg : (7 + 5 * 2 ^ 260 + 5 * 2 ^ 520) * (2 ^ 7 * pk2 a 10) =
      2 ^ 7 * (pk2 a 10 * 7 + pk2 a 10 * 2 ^ 260 * 5 + pk2 a 10 * 2 ^ 520 * 5) := by
    generalize pk2 a 10 = P
    generalize (2 : Nat) ^ 260 = A
    generalize (2 : Nat) ^ 520 = B
    generalize (2 : Nat) ^ 7 = C
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl
  rw [sM_eq, alg, p1, p2, p0, pk2_mul, pk2_mul, pk2_mul, pk2_add, pk2_add]

/-!  Read-out: bit 6 of the kept slots (frame bit `9 + 260 k + 7 i`), one remainder mod `2^261 - 1` -/

theorem sOut0 (c : Nat → Nat → Nat) (hc : ∀ k i, c k i < 128) :
    2 ^ 9 * pk2 (fun k i => if sKp k i then 1 else 0) 10 &&& 2 ^ 7 * pk2 c 12 =
      psumG sPi (fun s => if sKp (s / 37) (s % 37) then ((c (s / 37) (s % 37)).testBit 2).toNat else 0) 370 := by
  have hι : ∀ l < 370, (fun s => if sKp (s / 37) (s % 37) then ((c (s / 37) (s % 37)).testBit 2).toNat else 0) l = 1 →
      sIo (sPi l) = l := by
    intro l _ _; unfold sIo sPi; omega
  have htb := psum_tb sPi sIo _ 370 (fun l _ => by
    show (if sKp (l / 37) (l % 37) then ((c (l / 37) (l % 37)).testBit 2).toNat else 0) < 2
    split
    · exact Bool.toNat_lt _
    · decide) hι
  apply Nat.eq_of_testBit_eq; intro q
  rw [htb q, Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul]
  by_cases hq : 9 ≤ q
  · rw [decide_eq_true (show q ≥ 9 from hq), decide_eq_true (show q ≥ 7 by omega), Bool.true_and, Bool.true_and,
      testBit_pk2 _ 10 (fun k i => by split <;> decide)]
    obtain ⟨k, i, j, hij, hj, hb, e1, e2, e3⟩ := slot_coords q 9 hq
    rw [e1, e2, e3]
    subst hij
    by_cases hk : sKp k i = true
    · have hb' := sKp_b k i hk
      simp only [show k < 10 by omega, hb'.2.2.1, decide_true, Bool.true_and, ite_eq_left hk]
      by_cases h0 : j = 0
      · subst h0
        have e4 : sIo (9 + 260 * k + 7 * i + 0) = 37 * k + i := by unfold sIo; omega
        have e5 : sPi (37 * k + i) = 9 + 260 * k + 7 * i + 0 := by unfold sPi; omega
        have e0 := coords_of k i 2 (by omega) (by decide)
        rw [testBit_pk2 _ 12 (fun k i => hc k i), show 9 + 260 * k + 7 * i + 0 - 7 = 260 * k + 7 * i + 2 by omega,
          e0.1, e0.2.1, e0.2.2,
          e4, e5, show (37 * k + i) / 37 = k by omega, show (37 * k + i) % 37 = i by omega, ite_eq_left hk]
        simp only [show k < 12 by omega, hb'.2.2.1, show 37 * k + i < 370 by omega, eq_self, decide_true, Bool.true_and]
        cases (c k i).testBit 2 <;> rfl
      · have h1 : (1 : Nat).testBit j = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
        have e6 : sPi (sIo (9 + 260 * k + 7 * i + j)) ≠ 9 + 260 * k + 7 * i + j := by unfold sPi sIo; omega
        rw [h1, Bool.false_and, decide_eq_false e6]
        simp
    · rw [ite_eq_right hk]
      by_cases hi : i < 37
      · have e8 : sIo (9 + 260 * k + 7 * i + j) / 37 = k := by unfold sIo; omega
        have e9 : sIo (9 + 260 * k + 7 * i + j) % 37 = i := by unfold sIo; omega
        rw [e8, e9, ite_eq_right hk]
        simp
      · have e6 : sPi (sIo (9 + 260 * k + 7 * i + j)) ≠ 9 + 260 * k + 7 * i + j := by unfold sPi sIo; omega
        rw [decide_eq_false e6]
        simp
  · have e6 : sPi (sIo q) ≠ q := by unfold sPi; omega
    rw [decide_eq_false (show ¬ q ≥ 9 from hq), decide_eq_false e6]
    simp

theorem sReadout (e : Nat → Nat) (he : ∀ s, e s < 2) (hek : ∀ s, e s = 1 → sKp (s / 37) (s % 37) = true) :
    psumG zPi e 370 % (2 ^ 261 - 1) < 2 ^ 256 ∧
      ∀ r < 256, (psumG zPi e 370 % (2 ^ 261 - 1)).testBit r = decide (e (sRho r) = 1) := by
  have htb := psum_tb (fun s => zPi s % 261) sRho e 370 (fun l _ => he l)
    (fun l hl h => sRho_inv l hl (hek l h))
  have hlt : psumG (fun s => zPi s % 261) e 370 < 2 ^ 256 := by
    apply lt_of_tb; intro i hi
    rw [htb i]
    by_cases h1 : e (sRho i) = 1
    · have hk := sKp_b _ _ (hek _ h1)
      have : zPi (sRho i) % 261 ≠ i := by unfold zPi; omega
      simp [this]
    · simp [h1]
  rw [psum_mod261, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (by decide))]
  refine ⟨hlt, fun r hr => ?_⟩
  have f := sRho_facts r hr
  rw [htb r]
  simp [f.2.2, f.2.1]

/-!  Assembly: `coreY2_spec` -/

/-- Slot sums of piece 2 and the kept read-out bits (flat slot index). -/
def cS (R k i : Nat) : Nat := aS R k i * 7 + shk 1 (fun k' => aS R k' i) k * 5 + shk 2 (fun k' => aS R k' i) k * 5
def eS (R s : Nat) : Nat := if sKp (s / 37) (s % 37) then ((cS R (s / 37) (s % 37)).testBit 2).toNat else 0
/-- Lane output bits of the generator. -/
def bS (seed l : Nat) : Nat := if sZero (sEnt l) then 0 else rbF (sLane seed l)

theorem sZero_iota115 : sZero (sEnt (sIota 115)) = true := by decide +kernel

theorem coreY2_eq (n : Nat) : coreY2 n = ((sK2 ()) &&& (sM ()) * ((sK1 ()) &&& 0xe800000000000000 * ((sJ ()) |||
    (sG ()) * (genVW (sCt ()) (sGm ()) (sMaA ()) (sMaY ()) (sMu ()) (sVm ()) n % (2 ^ 320 - 2 ^ 59))))) % (2 ^ 261 - 1) := by
  unfold coreY2 genVW
  rfl

theorem row_gR (seed : Nat) (hs : seed < 2 ^ 32) (c : Nat) (hc : c < 256) :
    (initRowFor seed).getD c false = (gR seed c).testBit 0 := by
  have h := congrArg (fun x => Nat.testBit x c) (gR_row seed hs)
  rw [testBit_encodeRow, testBit_pack 1 (by decide) _ 256 (fun i _ => gR_lt2 seed i), Nat.div_one, Nat.mod_one] at h
  rw [← h, decide_eq_true hc, Bool.true_and]

/-- Bit `q` of the gathered row is the cell of entry `(q + 143) mod 261` (entry 258 excluded). -/
theorem cellbit (seed : Nat) (hs : seed < 2 ^ 32) (q : Nat) (hq : q < 261) (hg : sGarb ((q + 143) % 261) = false) :
    decide (bS seed (sIota q) = 1) = (initRowFor seed).getD (sCell ((q + 143) % 261)) false := by
  have f := sIota_facts q hq
  have ha : (q + 143) % 261 < 261 := Nat.mod_lt _ (by decide)
  unfold bS sLane
  rw [f.2.2]
  generalize (q + 143) % 261 = a at hg ha ⊢
  rcases sEnt_facts a ha with h | h | h | h
  · rw [hg] at h; exact absurd h (by decide)
  · rw [ite_eq_left h.2.1, h.2.2, initRowFor_getD]; simp
  · rw [ite_eq_right (by rw [h.1]; decide), ite_eq_left h.2.1, rbF_two, h.2.2, initRowFor_getD]; simp
  · have h1 : sOne a = false := h.2.1
    have h2 : sZero a = false := h.1
    rw [ite_eq_right (by rw [h2]; decide), ite_eq_right (by rw [h1]; decide), ite_eq_right (by rw [h2]; decide), rbF_xL,
      row_gR seed hs _ h.2.2.2]
    unfold gR
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold rawB
    split <;> decide

theorem coreY2_spec (n : Nat) (hn : Nat.shiftRight n 32 = 2) :
    coreY2 n = encodeRow (iterRow 2 (initRowFor (Nat.land n 0xffffffff))) := by
  have ⟨hs, hnd⟩ := coreE_split 2 n hn
  generalize Nat.land n 0xffffffff = seed at hs hnd
  rw [coreY2_eq, sCt_pk, sGm_pk, sMaA_pk, sMaY_pk, sMu_pk, sVm_pk,
    genVW_scale _ _ _ _ _ n 60 56 50 44 (by decide) (by decide) (by decide) (by decide), genV_eq n seed hs hnd,
    ← Nat.mul_assoc (2 ^ 64) (2 ^ 62), ← Nat.pow_add, ← Nat.mul_assoc (2 ^ 65), ← Nat.pow_add,
    Nat.mul_comm (2 ^ (65 + (64 + 62))), show (65 + (64 + 62) : Nat) = 191 from rfl,
    show (fun l => if sZero (sEnt l) = true then 0 else rbF (sLane seed l)) = bS seed from rfl, gather59]
  have hb : ∀ l < 261, bS seed l < 2 := by
    intro l _; unfold bS; split
    · omega
    · unfold rbF; split <;> omega
  obtain ⟨hR, hRtb⟩ := gather (bS seed) hb (by unfold bS; rw [ite_eq_left sZero_iota115])
  generalize pack 64 (bS seed) 261 * 2 ^ 132 % (2 ^ 261 - 1) = R at hR hRtb
  have hT : 2 ^ 4 * ((sK2 ()) &&& (sM ()) * ((sK1 ()) &&& 0xe800000000000000 * ((sJ ()) ||| (sG ()) * (2 ^ 59 * R)))) =
      psumG sPi (eS R) 370 := by
    rw [sG_pk, zBridge, sK2_pk, sK1_pk, sJ_eq, sY1 R hR, sY2 (aS R) (fun k i hk => by
        unfold aS
        rw [ite_eq_right (fun h => by have := sSl_b k i h; omega)]),
      show (fun k i => aS R k i * 7 + shk 1 (fun k' => aS R k' i) k * 5 + shk 2 (fun k' => aS R k' i) k * 5) = cS R from rfl,
      sOut0 (cS R) (fun k i => by
        unfold cS
        have h1 := aS_le R k i
        have h2 := shk_le 1 (fun k' => aS R k' i) 1 (fun s => aS_le R s i) k
        have h3 := shk_le 2 (fun k' => aS R k' i) 1 (fun s => aS_le R s i) k
        omega),
      show (fun s => if sKp (s / 37) (s % 37) = true then ((cS R (s / 37) (s % 37)).testBit 2).toNat else 0) = eS R from rfl]
  have hsPi : sPi = fun s => zPi s + 4 := by
    funext s; unfold sPi zPi; omega
  have hT' : (sK2 ()) &&& (sM ()) * ((sK1 ()) &&& 0xe800000000000000 * ((sJ ()) ||| (sG ()) * (2 ^ 59 * R))) =
      psumG zPi (eS R) 370 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2 ^ 4)
    rw [hT, hsPi, psum_shift]
  rw [hT']
  obtain ⟨hO, hOtb⟩ := sReadout (eS R) (fun s => by unfold eS; split <;> first | exact Bool.toNat_lt _ | decide)
    (fun s h => by unfold eS at h; split at h; assumption; exact absurd h (by decide))
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_encodeRow]
  by_cases hi : i < 256
  · rw [hOtb i hi]
    obtain ⟨hK2, hmap⟩ := sMap i hi
    have hk := (sRho_facts i hi).1
    unfold eS
    generalize sRho i / 37 = K at hK2 hmap hk ⊢
    generalize sRho i % 37 = I at hmap hk ⊢
    have hcell : ∀ d < 3, ∀ j < 3, R.testBit ((260 * (K - d) + 7 * I + 121 + j) % 261) =
        cyc (initRowFor seed) (i + 254 + d + j) := by
      intro d hd j hj
      have hq := Nat.mod_lt (260 * (K - d) + 7 * I + 121 + j) (show 261 > 0 by decide)
      rw [hRtb, decide_eq_true hq, Bool.true_and, cellbit seed hs _ hq ((hmap d hd).2 j hj).1, ((hmap d hd).2 j hj).2]
      rfl
    have s0 : sSl K I = true := (hmap 0 (by decide)).1
    have s1 : sSl (K - 1) I = true := (hmap 1 (by decide)).1
    have s2 : sSl (K - 2) I = true := (hmap 2 (by decide)).1
    have c00 := hcell 0 (by decide) 0 (by decide)
    rw [show K - 0 = K by omega] at c00
    rw [show i + 254 + 0 + 0 = i + 254 by omega] at c00
    have c01 := hcell 0 (by decide) 1 (by decide)
    rw [show K - 0 = K by omega] at c01
    rw [show i + 254 + 0 + 1 = i + 255 by omega] at c01
    have c02 := hcell 0 (by decide) 2 (by decide)
    rw [show K - 0 = K by omega] at c02
    rw [show i + 254 + 0 + 2 = i + 256 by omega] at c02
    have c10 := hcell 1 (by decide) 0 (by decide)
    rw [show i + 254 + 1 + 0 = i + 255 by omega] at c10
    have c11 := hcell 1 (by decide) 1 (by decide)
    rw [show i + 254 + 1 + 1 = i + 256 by omega] at c11
    have c12 := hcell 1 (by decide) 2 (by decide)
    rw [show i + 254 + 1 + 2 = i + 257 by omega] at c12
    have c20 := hcell 2 (by decide) 0 (by decide)
    rw [show i + 254 + 2 + 0 = i + 256 by omega] at c20
    have c21 := hcell 2 (by decide) 1 (by decide)
    rw [show i + 254 + 2 + 1 = i + 257 by omega] at c21
    have c22 := hcell 2 (by decide) 2 (by decide)
    rw [show i + 254 + 2 + 2 = i + 258 by omega] at c22
    have key : (cS R K I).testBit 2 = (stepRow (stepRow (initRowFor seed))).getD i false := by
      unfold cS shk
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      set_option simprocs false in dsimp only
      unfold aS
      rw [ite_eq_left s0, ite_eq_left s1, ite_eq_left s2, p2S, c00, c01, c02, c10, c11, c12, c20, c21, c22]
      have hrow : (initRowFor seed).length = 256 := length_initRowFor seed
      have h1 : (stepRow (initRowFor seed)).length = 256 := by rw [length_stepRow, hrow]
      rw [← cyc_step _ hrow (i + 254) (i + 255) (i + 256) (by omega) (by omega),
        ← cyc_step _ hrow (i + 255) (i + 256) (i + 257) (by omega) (by omega),
        ← cyc_step _ hrow (i + 256) (i + 257) (i + 258) (by omega) (by omega),
        ← cyc_step _ h1 (i + 255) (i + 256) (i + 257) (by omega) (by omega)]
      unfold cyc
      rw [show (i + 256) % 256 = i by omega]
    rw [ite_eq_left hk, key]
    show _ = (stepRow (stepRow (initRowFor seed))).getD i false
    cases (stepRow (stepRow (initRowFor seed))).getD i false <;> rfl
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hO (Nat.pow_le_pow_right (by decide) (by omega))),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_iterRow, length_initRowFor]; omega)]
    rfl

/-! ## Unrolled step counts

The judge's step counts are small; for `t = 2, 4` the rotated design (`coreL`) and for `t = 8` design D8
(`coreD8`) are unrolled at elaboration time (their closed subterms become literals). Other step counts use
`implRef`. -/

def c2Src (n : Nat) : Nat := coreY2 n
def c4Src (n : Nat) : Nat := coreY4 n
def c8Src (n : Nat) : Nat := coreY8 n

open Lean in
/-- Evaluate a primitive `Nat` operation on two small literals. -/
meta def foldNat (n : Name) (args : Array Expr) : Option Expr :=
  if args.size != 2 then none else
  match args[0]!, args[1]! with
  | .lit (.natVal a), .lit (.natVal b) =>
    let r? : Option Nat :=
      if n == ``Nat.add then some (a + b) else if n == ``Nat.sub then some (a - b)
      else if n == ``Nat.mul then some (a * b) else if n == ``Nat.div then some (a / b)
      else if n == ``Nat.land then some (a &&& b)
      else if n == ``Nat.shiftLeft && b < 1000000 then some (a <<< b)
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


def c2 : Nat → Nat := inline% c2Src
def c4 : Nat → Nat := inline% c4Src
def c8 : Nat → Nat := inline% c8Src
def loopI : Nat → Nat := inline% implRef

kernel_rfl c2_eq : c2 = c2Src
kernel_rfl c4_eq : c4 = c4Src
kernel_rfl c8_eq : c8 = c8Src
kernel_rfl loopI_eq : loopI = implRef

/-- Compiled stand-in for `impl` (the kernel and the judge's `whnf` use `impl` itself). -/
def implCompiled (n : Nat) : Nat :=
  Bool.casesOn (motive := fun _ => Nat) (Nat.beq 4 (Nat.shiftRight n 32))
    (Bool.casesOn (motive := fun _ => Nat) (Nat.beq 8 (Nat.shiftRight n 32))
      (Bool.casesOn (motive := fun _ => Nat) (Nat.beq 2 (Nat.shiftRight n 32)) (loopI n) (c2 n))
      (c8 n))
    (c4 n)

/-- Dispatch on the step count: closed branches (constants) under the motive `Nat → Nat`,
applied to `n` once, so only the tests and the spine depend on `n`. -/
@[implemented_by implCompiled]
def implOld (n : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat → Nat)
    (Bool.rec (motive := fun _ => Nat → Nat)
      (Bool.rec (motive := fun _ => Nat → Nat) loopI c2 (Nat.beq 2 (Nat.shiftRight n 32)))
      c8 (Nat.beq 8 (Nat.shiftRight n 32)))
    c4 (Nat.beq 4 (Nat.shiftRight n 32)) n

theorem implOld_correct : ∀ n, implOld n = caSpecN n := by
  intro n
  have hspec : caSpecN n =
      encodeRow (iterRow (Nat.shiftRight n 32) (initRowFor (Nat.land n 0xffffffff))) := rfl
  unfold implOld
  cases h4 : Nat.beq 4 (Nat.shiftRight n 32)
  · dsimp only
    cases h8 : Nat.beq 8 (Nat.shiftRight n 32)
    · dsimp only
      cases h2 : Nat.beq 2 (Nat.shiftRight n 32)
      · dsimp only; rw [loopI_eq, implRef_correct]
      · dsimp only; rw [c2_eq]; unfold c2Src
        have e := (Nat.eq_of_beq_eq_true h2).symm
        rw [coreY2_spec _ e, hspec, e]
    · dsimp only; rw [c8_eq]; unfold c8Src
      have e := (Nat.eq_of_beq_eq_true h8).symm
      rw [coreY8_spec _ e, hspec, e]
  · dsimp only; rw [c4_eq]; unfold c4Src
    have e := (Nat.eq_of_beq_eq_true h4).symm
    rw [coreY4_spec _ e, hspec, e]

/-- `implOld` with the step count read by `Nat.div n 4294967296` (a scalar division, earlier in the
kernel's `reduce_nat` operator order than `shiftRight`). -/
@[implemented_by implCompiled]
def implOld2 (n : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat → Nat)
    (Bool.rec (motive := fun _ => Nat → Nat)
      (Bool.rec (motive := fun _ => Nat → Nat) loopI c2 (Nat.beq 2 (Nat.div n 4294967296)))
      c8 (Nat.beq 8 (Nat.div n 4294967296)))
    c4 (Nat.beq 4 (Nat.div n 4294967296)) n

theorem implOld2_eq (n : Nat) : implOld2 n = implOld n := by
  have h : Nat.div n 4294967296 = Nat.shiftRight n 32 := by
    rw [p_shr, Nat.shiftRight_eq_div_pow]; rfl
  unfold implOld2 implOld; rw [h]

/-- The dispatch of `implOld2` with the three tests passed as extra arguments: the deeper levels are
closed applications of `Bool.rec`, so only the top spine and the tests depend on `n`
(cycle r5f). Proved equal to `implOld2` by cases on the three tests. -/
@[implemented_by implCompiled]
def implArg (n : Nat) : Nat :=
  Bool.rec (motive := fun _ => Bool → Bool → Nat → Nat)
    (Bool.rec (motive := fun _ => Bool → Nat → Nat)
      (Bool.rec (motive := fun _ => Nat → Nat) loopI c2)
      (fun _ => c8))
    (fun _ _ => c4)
    (Nat.beq 4 (Nat.div n 4294967296)) (Nat.beq 8 (Nat.div n 4294967296))
    (Nat.beq 2 (Nat.div n 4294967296)) n

theorem implArg_eq (n : Nat) : implArg n = implOld2 n := by
  unfold implArg implOld2
  cases Nat.beq 4 (Nat.div n 4294967296) <;> cases Nat.beq 8 (Nat.div n 4294967296) <;>
    cases Nat.beq 2 (Nat.div n 4294967296) <;> rfl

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

/-- `impl`: the dispatch of `implArg` with the three cores written inline as closed lambdas (no
constant to unfold on the fast paths; definitionally equal to `implArg`, see `impl_eq`). -/
@[implemented_by implCompiled]
abbrev impl (n : Nat) : Nat := ofNatProj% (
  Bool.rec (motive := fun _ => Bool → Bool → Nat → Nat)
    (Bool.rec (motive := fun _ => Bool → Nat → Nat)
      (Bool.rec (motive := fun _ => Nat → Nat) (fun m => Nat.add (loopI m) (Nat.mul 0 0xfb2d83d49f55f95213bd94b39287b7a7b5376c5ba0eb5cd9ef9b183f6a2a1e755b8fe7ab3d3266c4d0d0d13832d1b65feff0ed6c975df2b6f470dce19d7eea5f89096257fd80b2f41977f80fb02eb3556f9efd3d5d603c47cf8d3e4802d7bc8c214c381d9415203b96ea63189b46079d800d9487f764b1fbb3f88499f29032f25203ce595bc4409f38c473a133df626379428cc1cc9a86f69e2b653d3b06db15a2439e6568743caaccb4f69aad7122b1b69cef919cbcaae4ac646b36ff78c14f594649733e24b4ab0dfbafbcd5db14c8fb76195e99719df0ef9c75efdd9173971c38bd4687d7d8db089d1403e8722320c72cb922c5b8433d3b413f20f2f72681312ee2047015c6b26308ff9d1060b5f96eaa90a409367dca5dc60b3542130f8e597d36d865181cf17ee3d30c8d04cd0cf944d4038e6808ead5878669cbfb1b1cca0609863aef12f47dfe187ba440cb650ead340f45e03e9c311a668c12f56cc53a197afcbc6b2c6f5ce665a62238c2d5c0e5c759875181ea8ce0d1b38fe2ab2692d8db7e31065cb8b3047e44675288b9b17ddfa9e7e9c317bde4a759833e83b9a0422353207aa167a2d68d23bcd8dd6ab6d1b9c585e8c13d4b0b0158ded785eadc796556e500aef3e2cc82f0f2bfd58beb0b26d0f74681591a777fb7b0c7df65d9409d355025dce4782db3f4799ecf340355a7431e0ba96313e1bd8d396be511b02f875db78d5c8fcf2c32650ea988db376b788ad8e454b0887881e1f02080868e8f6794f442e247dfcd3e174c6f45791b5f95debb41e616048bc720b37a479dc2e251da9641f3625795fdb74eb12978a95e780deffe8e34c925d8ce2767ebffc835d2bceb51580bc3b57e64f1f6ceff71d848a4f64caa3b97ce4aca7113f915febdc2ddbd0f91af56ca03f13c147182338812c3d03cf68c88bdb85bd95f23cd1fa8c780bc59266cd1867013ee50333e5a3d2b816593ba879616220836319c853d0f0b1484a068487263089d9679d257dacdb4907fa62b3c01a2c1d993d27246c473486ef89536382d291079b34f03b188b5c412c9a2755bb1cf53334c165942dace042ffea3386164060a565c3d2dde31e195b45077003cf1f25196515dfc059a72ddc75c44a4e511c3e67e5af4b9e9ed2c9f100033fee70abfc59de15ed698bf54956cb2aaa659e0a202b37d89606814c1dceff5ac147bff0c5dc13b0f107d4391b96b1f226b7a5fbbb7ce8c33c502633988ba9ee3dc9bbc78ba54b047dbb5d10b6cd268fbd607bd203bb7fe24e6ebb12f884a2c3dcb2897494fc2bcb6ed700c877869ea9a8f423e0994bee807cbf015c678d4b1d2b714d84feca5853f30bab8de4e657ec5b7df45a6b364c24769f2c705a0b535ec679ee593217d75aa24ec9bd4737782b30de6e6d19d79308315c9ba1c939356b63ae164f51c24fcaef083d9bec9c416e360b04738e16008b2cd84a9c9ee11dc3d2294c156aa31d229dcb4a0427f4bdb901b9b70392d7894b3782fc3cbf946efd2bde1b6f4a9a4f5e66139abca5038f6d67d886a8d9baa9c1abc61207255f099327f5e51d42aaace16f946e6e4b4049722c29f5875a6fcca4817a6fde39273ded75dd70e0f83af1ba8a3c48dd170f3209d234a6ed317917029a1fe87735e725846fd70c391d0c53ea7052a8bdf445d2fe90c49f8832f1c828a1dbc71a0dfbdf96144d5a5221a8a91f12e1e06e933d664eafe965daccd7eed58373a05c74fc62304fd235876032d7eabb8afaa65c0bec15cd14b08f75f094a23db5be4d2680141a211278a429d52c917cdc18e11f2eab2493342ab096906de67b95601c6cdf281b52b6f9504b44a5335499463fdf01de6e780975afe8a370f7c713fc83fa6725544a0507fda441d0e20eb816447df829884ac676e20f9cb01e7cbb63d738a82652f5d368fc34322fec8d71d84af790f83b5cf43308279e64875bd80b21f4cdc28d005979ae7e0522e3e3956b6b1b6bce26eb50562070cf2a054c2f0e7190c370cbcbd74166192be6d68c7ec59d828e44843bf3e3de763d21f4a88a0c6875e99298dfe04817cb23c8792a32e0ea9d043daebad29e792983738cd4f8f3dcd40317e82fc5410f49f2f71a95bdea273f31a3be4ac396fa4596cbc7d1a4fd6d7a813a6497b225a29b94a037eabb5b0ba01ad0b9f21539f786f58b6a4dbaabe3c721dc4c232e00ba286685f3bd9333518004d536a60d654275e41a1348a8e9b098a2783c38b42ab2105f988bdc90cd44621502245efe7ba480888ce95bbdb7e9a5e6e18201a249ecde5e2ed637d2d5f514ab265afede9a95749f697aa429a3d5d31cb4fd0b44a28b360ddb3d12595465c4f7efd40af8fd7df95c63f02294ca6a2c7d0bb8098af8cd27232bce9d9ab50b0736fa6452c043353e9bcb063cd0699051c08ab5e9307ff3083fd517ac73eefd874e35350c35e7ee609ddb23037196e2778e5df923fec6b400df931f8e0c972ca67a9b1aec4c2aff6bd78d51358feaea025926f30af4a15c2fd299b87be0123add4bf0f421fd3114f47bd96a3f5e25c0d4bb8b210cdb828ce1962761293938262cdd974e334d1e2156a417ae83ee84667b9f19867d642cc0b0046eb756823a4532e42312b1f431452b9eb220407d0ff5d7f5661e24dd3dddce1616354d0014446196a94075fe793e57cbcea67fe00da7151cbfe3ce9b2a375f9fa9ea186847f96b86e535472575443512388d1cc7a60f63d160984c09b1eb77c4bd8ebeafd88c1494dd72dd6e853ea9300d1a90e088e751b0e5ddee8667a2f3a1fc5a1312e0fcab28479277dd5cd0a65b697713252a7bf97d2b166c7c942b5751cbec71ec2b7fc0f680a648a602cf7c1c567b36de205a87c62ae729dda9586df11b34fa13452c6fbc1d59a9e2e1477c969786a70035d3929fe899e05b290330dfa5bb3074cbc42a630127436ce9bbb423709fb52276208726c3fc4d891e831f31fed106980445308c72e6afaa577a450246d0702be6224feb5ede48e314b007c61d2ca1e600dbf158083add7ca37ec334c240c98f044675151eecaebe6b7d75934d2dd82c1ee1dfbde7e81aa89588beb00fc77c3b169c67cde3517183126f535d2bcdaf427aaaae9820e6eb0c1cfc1c15c0abb0a156ad393da76cf8348da765785beaea91c00f3a9001797f26e283f63906982df39b903c592b21ade2079ccd04612416620e32a3d86ea6116ec8c7373176bbbd2d365c2a28237b68534de7ea1ae2b5dca733188088bf2d2ee287e50a37014e4cae4f587d8b6f3739a0bc9a7a64867e3a1f760208897b6948d82e7abe5357af515ecfc8af2227ac73fb896cfe5cf09d7bf7230c931317e97558156f5aad2c34e1f26ecc276f0c9167d333b7211e5e266f616c1a3ef6058ec9633772dadb390274fb7156509d0b5ba5406abd92a840bc97211f35078b0716e54a0cfa1cde6d6ac62658c4e120531edf127fcb6f6cf1d28c5dec5d8d7a211dc2c42769d4845f317487f58a079685d9e2c652d2c9309c66ba5a13679b83d9c30d4d5403fb076d16f325a45f31c20dba209694238ee42f0c62f56c6638ba06f3d7549363b9e07c043ec5a4eaa6f2f6e625be66bfdc57fbda44eee4d3baa6afebe04186976944f6956772ed3314955ba512ebf178fe6bb8f23b05a24d7f90978078c781c07dc3333adbad3df7190aa35e8843545f2ac36d6540d64d6be91cd856eb12946d0ab51cb72140d68490d8411a2db7f353097f364a31d5b5ac41b0c371998210c94ca7c4b59bd68a8d0453af1043d6fb5d513acee60b233d9a9a8675a752ef8152928b786343b8cbd37c2c07d1e4d3a6b0f7296122abb46073a3aff37e426ab50a2671941208a76a7fe79fa0d7bb7865ecebb6050cd338c3e32c43fb998e516806391f2975bb4b16ec37aa93a64f85688622c1eccda9a2dece9656fbae9108a6b79b396220e5bf3d9e9c5f0e5cb82163905fbc8d88cd97e28432ed38baa0694fd7443c8f48b9c603b0284a28d5c27147370e5367c27e537a3be4d44bcddc97580188b771f72d67b0140b0289130fe7534da48be9ad3575eed9b00b699331481b059ecfefebd63ca4a56369f2615ab875dfda98c610278af082e3934bb738e304ed940a9194bbf9552180b1c1b9eb429a608db74d40a94ecb2bf899982000fe5222adbb91b4d2e67b70c241dd2d84b96225684dc26dc8119ccc1a38324069ecf64a377191d10ffff02d3b8e8d3bbdc96dba0da6407fc91ecd545bc479a348b2c79cb27768f22e3a66abaa30eaa55b6200c9bb1b30aa547049243d6c144272ab8de00bef91a34761db134dbd5a3254173c743649ff08c3d3e3c062e243b268b9eaf5ffb07f6f6c574f5c46113b9597ed812c9d7e6fb13871662a97409508dfea8cfee89c5dc7e1af71441a373503d4c1344f60b570eca55a8f0d57acf670861d451eae15e7e36ad71b305e16b9d7fbbabf3e5d328bc75f8619e1faccf3e3691ee8b71fe3e877f8d8322ddb481ebafa830ca7bdc6ebbe0b7730fa4c1a2c835a2a4c1ec5baf2facc30ecd1ae114db0a4f24b5aa47f89dce9af54a862d4edde14f7e97ff2e4cdc87e99e70a2bcc7b474a0bb4d0907a85883acb8cbd673e24f0c592a7f034827a484379d24f6bde9c3d52020685400cd6e176eb491e4a5b88ff915a16e2c6f76fa48d11a3f776c05d7cd55847309edb7aea7297dd274b4c2783cfa66926fe7d98efd088d9f4d5139304b4b35b2d4ef6f2d9c422b556691c2014229b1caf55d0d7ec1dc79d8bcb8d06d391a20722a755144aa52b2ae2a190fca8c9894d3fd2023633f1f5bb02d3633f6c069aa3e57bdafe515dc5b6616f168c2b4e7a56a8cdedc3721d27d433fe8de897f23941d474eeebf0cf1388caee1b5eed39492d583aa93a0d6daea123553c4c10175377cbf1d294754733bab3bfedb57c8b1bc3faf9e3025b730076a03cb3a1a4b5294086f8703d17c44a46bff893bcb9796e4fb5cc5ed09a3605554823b7a135ee549b95330a36b4d813bb8d7574ef27fb327114736cef4b7ae920293ee69aacfb679b8d7682e5270dde43bc6e16bcd0b27fa976ad95b416a09c393ce935a663d67e5327dde7eaa48d87cec009dc2ce02bea0757da3227a88cc49d8d37dbf7925097b002a81a427f072b98cec5a25c70134576702e30c0088cf1e7d914853224efec500a61c32763871cdc4c639017f7cc1ce85b2c99fe9c6d983ccf934a310f240ce5a8d19de79dd49847e6b8fc4fe9be0feb969784c19e7dcb168888fdf22901e936a01687265e7fcd60da75347d78d7d1ed403dd894dca8f0a8b5c20e2d38820534183d5d0cb127aaadc4357aaf96901faa7724d11eb0f45cfdd8d75c974f218e0f37fe2e1b631adafdb1404376a0bdfc33c48e8056c8fed1f93c65d547b6d558a7b860fc6d9703079040f914d0b2e70ced732ad6a3f0752cfb829edebd36eed3ae926ca207d572c176bb661052152211533202d7a85cf73ee8c973522a07c01e579b05119006fe889f0d73e71d7bd037c89bf5e4b89b2790bb37031622093f4ddf6cc6e4fc6d41bbbcebb2055769246697e0dd27d8c9bc6a38a5df0a4977c941c2e6e7088200862b5b9bd51c5d49dbb9c6d01a70a1fe104860288f9910a95f5977832239e872b529194f82bb2f9fcda65db559ddc12c6df76a8bc074e5355c8fb3da465eb75e63b173dd16a618da90951e91797c7cc71cc4b0584190abb9564b20e8ca6530048b3c42ac4aeafa0951bdc462fe4e3a64798df659a645d9170ce1c1fde91287cf73b22e50aecbb0fc0f056e86e44a82eccae30ea35f77848765926167cafa6ae9828af3edcdf81ef69af5f536bb78a785a32eb3ba4720d8fbbd2b0942139ac5f026224e4abe32dab5babca367715f1bb7c954108394fbeb8773b210ebb0a8f7605fe2607ffd60aa6a86286603cb35ad8aeb289f02e55d22b2640f3f7ebaec0521955774619d0c3221d5a84099392c1b32e23e40da89b273d2bd8c3ba25259ff0a9460e03be1ddbdcdfca2f139fe2f5f075e076a4766e835cbac4197a21a7d99a7ff9b1946f8610bb9d1e04440073fb7e2819e1704869751292b4bc767074bd749d326eb92ccff3e8d637904042099b545f59ba25226c3ba3af98a0e32d6c74a7d51730e917df3f46dc453f733fcc4578f39f4bd072628392fdb544737ccc878182c531b0b7edcfb9a5bb7081dfd0dcba432db4ae3a4fc272ed64914f616895403bddac7f8ad4c28274a0c3113a6a1fa7d957f2f63af26bcc79c8c9a0db9581d65b93c0e9c10e4d291e71a9204db7cca56d3a79c71e6b2da449c407089cd0823eced49cc4a1bf12350d76c10958119c93691980c17c034413e30e48a65aed9cf7a68bf962ea776df1ec9f3926eed78efb750615dfcb51f95ce06e759b94c93c315d0251542b0282c8f6c67da63b2d0ee5d555829b7cdab016a578b2b4add3c0716c6d276b6b4e406b6990913f5825aab1d8d82a1c71287673ff4752a3907f88e9009be062c31b863b06ac36be7e6b1b436097a23dbd81b379a8e60baf982d90fe3fe10c113f841e58eaab76969dade12ebb5a0fd67f05637e082e146ed5c4586d1bea12ee3369e48c1beb72e4c475ec5c43bb51c09610872d7d74d1f1632cc770e0131ad4b39e59c6ff366f3d17f9e5b193404b444661bef2c90e5fbb671a1980d5456a537ce18e0df2fa300a35571d269bb1f6e477cb999f3547af7ca4a3c2f35efd7502d5f3b4d920320bf610a35a0d0dd5e5bd0ce9c55a6edbee6bf64d6c20f490895fb0d7c68edba8bc25da50167fa23ceedb28855e8773eabc32be6a36d0f73a0da82b6bc5633cfb8612e6a9f87d9ee266a1f5fa0f1ec0418320320e584d26c6bdba401361632594e65526ec116d23ab4b9f1ffabf8515335ae1785e79b0ab1f1219edc1e935b06ccdb82fda09698cc7f537cf3ff0b37565b342c0a56271cd425851577a1077e4ef063baab446b82b4d50156cf7a8487241387323c7802579d0af2386176d77ca74aa5dd8bfb8c3e67b166b0988a51a8d31cdfcf36d0a7b9fe920d0e9e6e929c623f26df0619dea5b391d99c048c57ea31f3c31193194f5e6e46789c3dca94cbaf7c85aa33d2f16dd9208c7d2b5f49d9bd50f2de3a42dc207752102558b92298d8e24666fd4a0c2ba0fef4289f9bf1650cae090823281be1d7c37b241eb5d86247f4a72d569b3596f6b6101c8e693b4f05e7cbca428cbd8cffa77ed3206bcd26290ba9c5856739929ed43e7a52684f91587bc1edc787cf10b121cc12747d9cc75582c3f3ddc148745ec0648e2dc9f1cd080b9810399e404ea9d535d3a4878b757981d60f5c8c257cfb800e5f0434efa15f57db9c87f690724939edef27729e40d23dc5c09a010ee5aec6c9b9cbd8edb046489545c7c302d38828594fadd7c558789ba9307bf90addab19234cae30cbe058ed5064c4203c6bf8b30f780ddf36b1680284e1b398793ddbebf9dfe3067f1e6a823d802974a1d387bb0918a55e9857d354cebb81c0913aa9acb35ae65454e512356c13887ada70788896f6612d4eac756508df48acb5f99b43263f3ffd936e6abf78bccc87a49919a540e067009ce53ea9afacda9dd9c8d2ea249c020b2b1635ae6df2b2a3cb2b324aaa9cd9843a4314b6ccdf9e39259e7b6eaca2b65307ef39ee79e2d95bc076570985c364ef5b838fb09e88ccb622d14ed5a464f99cd41f10893f3d0afd463788ed7c161f3b6d8052ac9f85d030601da20928b0464e3326af8dd54548d7548d06561560735f1c508e894821d956e8ee184cd07ff5ed83c36dc0ca137b99fbb78c18b300f9f2deec50b2d2165cd9cae4d10c93720613e893295c654b1fdc482a4772f6bfe22b76ebe060f4ae0ca4788f2afe8b28002d9605a366d8167d7e37631b392e1982408cc866dc705d9ced31496d69f23743324923e44d74576a68ec1a44226a13368dafd7ed29b33b7e287cb339c2833d37dd33d6ce5c865bdcf5bf93e99ae5519530312a928805fc9637a1725a74fcb0b7d2c17613edac2376d2a73f7400e4b70ba9c675dd8aa01ecc4f5d05e440c9079e5ad7c27b186d7e2885740a265cba8aae3d9d9df112f6499cf2f1ce1ffc557ed7b717863746d5c82816578b1b87caf0437b56bae4c1a550ba89fb4f85066adcb37eb298668a5d522dbc595b0fd10d64a18b8c0f94d8ff07c16c49822e322145ad4c624d84fdfdb76c0408f932e3ff3cc043e0af7abceda4de5eb4410dabaee269c2b45b23fbf45409c70628da879a325a7c3c7ed9a0d63b32d04d265858d133f931c2fa8b9d6b5aa6fa1f0789428df2f08b22100d2d4444eccc71913ac89c8c70a8e6777676ef1f05656a32572a3ad5e0e7c3185f7eed17430d0ab67a7e4779cc645bc484784d265a81e2a000d845287f59807fb8e7316a212bfa6e71e8754954e5dcb2ece608bf1868cb032027283cea00ff5333c75e3e3fd7aabdc816086288da3675741900db1ad97e3ffb142b185faf39d92f553acacd44f2d42db2fe2db41ed13211c7586b8a80a21a75daf7901e7ffe0fc464b38a1ccd81f56ffdddec3d35a208d61464f4e352073b9b857298e177888435c5226e5b3a62c9788740ad0b36a678dfafbd6dabfc470b920d82e064e149111aba2b921473013ab0ea17ec3de91315126cda97214750665eb123015fe328290bcd5b8118d75bc4930be179f5366b116008880312ce9a20c911542bab3d4a9a25fdab00dc58469b5d68db100f0af5f318d21aacade149c0f89d09579156a2836c4af14effd9a20b00cb26548b497fbbf61f41a22dc77611cc83388d701c99c02d4c4a4c22f725e49f0ee2d7707f0731e869fdc39ec35ab0460d4aded14a89ad1907f492f1f7055681db6cdce7c7b835a53dd10cea86dcfeacfe63bcef7eb59167d8d2efedc757aa066431a163b74737d5e51f3d5486cba4aecea1df7953ecc13429ba041b9a217e11241b983bb3e04356932ce7f69308657e86465dc55d7be2837fbefe46388e1cdb692a022686029bd1151283fbbaa798dcec0f9953509cb399d5c2d6ee29ef28709b70af12b445f4cf6bedd0e2a970c651eac123417bd1b0cd1089fcd60f1af97f6e9368754c6fbc8c3aaebb00ed4e472b41cc2748558ca446fc129cb014a994320f1767dbd27c3eac95afcf5318fcfb646aaae7c8763d6b130a1bab9b3f3b34498a752153160b8b49e8c5377bf893dbcc32dda63d407fb6f9114bd5df4706260099580c0cb85decbee124183a7476801856ac07d61a168b04d2303950657b5dd6ad17c23bccfc6038ec4abeb85ee78d5b28f778bf4c643586dddf42ddfdbb8b154c463a473ff9f7efb39d4e7a44be29376065163b5ed0d9fe0b0ce3da636d872d777c6ce9742a4230bff8d7b01b65b4eceee187545f7153879bd0cd00bb6817c0e6be5c2ceb8649e25cfdc4148df70d59aac1555cce95252f68badc4fedc0617d9126acdf484c9675d27c80613b7d04561d0b0aea54b8ed4a25a7ffc7ef6ff84527bf87abf62a8556a1c239eda0d3da9eff84dba672ffe2c3df306170b7208d4a6f19cbeede8e2ae21745be08913fdb7e20925f9ce5bb4b1bf014dd07c329f91fb6d3ffcbdf6015df524eeab98163b07f1b027c7373fb8c778a6d4077e023c18d60f123e54cb75c14d5a99756d076330268769c33d50c92bc2d148a2c562c22c7b71bded1e258d6f640371efc24edcc70107e96fedd0d4edfc61b2862908a9820958cd8bb3babda26229ad4abc0aafe292e2c442f2661735abaec6a63170cce36fef300728a6a36c997629e014cefe5490c6a98d123e95f8169e02a3e186ec4e0d20bd128034b0fca8156724d21d163d4a0ea26b296f731685a4dc30f6b8ee365ee73c2b3eb1d1ff2ae9569e998c1be50b2743f539ef8dfd4f9423098f1280bc1d4e05ef412cba4ac85f8ef60f9db5931c994540a9ce0084ab157518b154aedc7e5ff5d78041fba1baa87e4486dc1216fe939cdefe64c77c9eba60c652e291cd151eb1c7da73b336708d9607cc3b882c2bd67239f52ca67e077ec6689cbb3a789f1e9add639ed43c58254438e7bfb4b99bffdc33c6c22292642e9f97c79facb437f7341dcc6db5fcfbadf79faf3da0de45e16feb97826febdfed97cbc1cc732f00449c117226c2c63e5b6dc648892f5728fef7f244adcb6c4c0c070ab71749e1d72c06a2f632d70715e7e836ecaa9a5990e6602188283750e03ac8026f373d3bf68451e34abc4f91a1cbcd8d18813cb5ffef0978c7bac55ce993401a479e248e2e39c676bad37f48724189f8480e2f50ebc323db5cbeb68c51622a4b37b1f684623829b40f96913734f9e3145bab5274b51c42ce981337f7c3545bafd246514b6e1b7d2deb3fd7fcd470588f47b8daec24af0ec670b71731734e4a11af1a767d0564ebe85658fd7e09e06df429d38620f621f4ab8e28b8f1d9a818fd439a295c6718a64158aa7f39345e5c2a9ea77d7d06f874dd252efcfc170da002b5c2cda037eafa6586a319792772e1676171bde43283c3418d93be055ac224969b196c45af3c20260ad6c3a5a1fa05595486cf1e429eb5e79c6415290dff085a836e11046cc6e4bae04db0abf31476a7b4c330733842dc814972b86c3a68a0172c594d3b550f1c9060fa97c6f7ca6ce6ad8b11303d9287670da83906ff96dbaa932e17ce8bd981e7ff5efe328326b91c829d2b131293129121a187b1bb936f1b7c681a64d825daeb3d4dc6a8da57c94f87c768a581fa1efeaea611ba445a6df59e04d22ba12b44b7d1b95c0e544cab7572a6c5c0bc33280bc7ce1553f1f2fd8afb1c9f2be0501057b190a0c6a78526c605b1ff95c6366f0593ca0fe976add0fe3b39ffdf6198352302b3e852d56086cd578b036ec636cf8f843116c27ea3b15dadc0681cea42e2dd7999ba3017f5931422652006950bba18fbb1f25212fa7d77b34c18d2ba006c530d019ecd19ffccc74773c7673b30e6dd342b626c381a58914a239f479458e91273faadbae68f905dfeeec22bdb772ca2b80ecc59404bc01f6a8206c0637e0f3ba5cdee8873cc368cd0cc7c3b430c1cfdd424985dd23a7f1c6fdfde513eb61d06a7597e9b671602589880eb76dfee650d35276095022788af290642390d94fb5fa1a26a6677e66182b50b5fdfd04e71e531762f8aafa5a35ed2ee302a2726247f2e3f917ef14edd0ae4822e3a85d3a03bfa39d6dcd4fcae78d2fff7186c745c033f82c29bb54aa455a62a5a179f66d81d8fd756a08b5ff326df3a44f02fb58a1b0f71bc1f018646f13e4dad3dc126efa9da8c39dab5f6f9304bf211e7009218db8750c55b2eb2156455b965e944510c1b1005edd60af265d6870ac5ebe088675e8f69ad0f01a4998e0de8686b74d6fd28443a35cc5db5dd0c6344b73689fe596a0182a9f84e940b2764a0fd49efe674107949b0a012c1a765194dbb7a016f9666e023044a70c43126dfacb5949c5e3aed908d8f841e736a8cfaf2f984e24b5016a36529145ae1f6112c8dc67561d527c257cbed0b6cd3c5fe6a7b76b309c534c47abe95bc77c37584a071d16750db8420a60fc23653b8d95af47b1b2358de47c21c368e589fe179549ff06ef9d80f8ef66091b1d785c7fed5d9f788529c8e2c295988c970e6cd15558b75b95998652b6d1bb1d7d7f6ade7737d0533d9ebcba75d3f1472cb043e98c9bcbda3e0918865eead2b155b5dd2434f4a51e8a1737a9633ba6e2de665513b4c8560b87d0495fd752e49a105dcdb846b40471557cbfb2add7f2de891e53d0062a705b98d39f19581b4c06a10c27f4d070e7c50e993707766e5cd85b1d3c55e104b4163831ff47102cdb5c6b2214023589af75170da0202dc1329ae3412bb7a837daebd2dc424fdace9596d7e7327f148e23a5ae4cf971519da1fbdfa242632583e5c6f19ce965e866bda77573d7e563947734b161a278e8db59d02ae9a1ddff2200f8604266832e21c2090a4b46201e578cf8383ca8b6b11feb215df044d6596d844d4cfa0c5fe858078828daeb933fdd1955fd87b97a6ebbb8c28fdfe4926e121ff17dc49ed9c7b563eb56bb2536265bfac1b9dd19b29a81ae70184ac40ffa1f5b274f0fe3ca29b36eace1efa8b2a5c541f7ea8a75b664bcdc0d497788a1d50f17f01f6b1fc30470058c80dadb13c430204352d7f470dc7f474b72087ca37d993d4af26658b8d1832d841bf5ec441e50edb573c0c55ffcf944678dfd87ae4724d6343bde645e63cfee9610ba14e4f9259855591ecac7bd7eac723c47dc9f5a968a4defef5d28fd2b57fb292557948012549aa4e4e0c158459f1f0170321a9428a33d6278ba412ba60a1c1f24394a3d7423c6876ca155bb57b63fd69c0eb47638df4cc75e76948ed06e5a1046f5d3c26ebaf8daebb8ba77a7d1d26cbfedc58ae11780f23e8215039ff87d25d89944b6bcfe2fa98a918f3c70acb155cf6d92e17f46d4825174fa18537f7ea8e2f6bdc8e8e469efc6d11b69eb7f0b3deba6ae68a845868a44d9fe11dcd9bd5db9f50c4bbf86cfd73ede929cfc63ff196e6a14fa808e34a327b009be973fd84109328318da15a5af895e7549b954817a423fff4315d55f9943ee70e0b0479b604205825cc037a326b1baf47ab5e9eff29bbd3580fb64543cb9819a3f10a6d25c4b30fed88127c81a45c4a20591c3414c4f728ee7fdbe2aa20a9326202e331c97a9e14e11550a3d5a31f71900b74abadefedda18ba37ccaa82f4a8e09b17ce461be5ccf9973c309ba65845dc852d6f6eb74d7c61ba0301ece9b06a968a1d4eb13890fcb0509babb30b5a3a89a4bf689fec694e8a8feafc2911884c2f76c2e4c2a7595acdac86bc8afa8e08c541f5ec59c89ca99fb9f2f759630a7756735cba41be9f387ce8a2d561ad661868ec87ec3d1bbb054e43ba233435c500ff0bf87942b9abcbc15ae7a6d07979d864642a1947319b0bbbd82c6c8c888cb59d5134f88c3fde0e62dfc2fed0345fd1b97a63f4d0c7651a2b81aa3a4e15b81f74305f82f234eacccade4bb1637e41272bb64377a82f342b23b013ee0759e7108d5cde856a1142c474074cf4939b51ccdf9a1579d238a0fa8bc394cf587f65e618c72fe6c806a10adbdbf104eec5c0ac48ce046d2f39e9f88989cc04d544a93195b6d88daee00f9147befd1e3fe987082fd08061f561242bf94a495e0c8ab4433c2b033997b3a453c7770f2b6b24acb8ad4abe168e8f4c26a1866f64cc3b7a697f215f27c55673db8b7311447202d94bfbac91f19228adaadeb16357050183347c158e3e38ea9e73249ccb900796e38f4db61783ba7b29d15fe77b696f5f382670c0a96634d2be5ce2d8e543e6c2ec1a04c34317abae48a529d0c2897bf9f42c3626001b83e3ab308461239e2629765ea62f4f678e96b2c08360cf9c91bf21e95ab2d2a2c562865e85be7d72ca78bc90872a5b3e0ca019b95b41c78d1f2b863facbd7f026047d8135f42635a0bdceb7fff0d846b44cd4c14a91e8b5ad15f68ded852327d99682ee7230ae7eef65d160a920dcc1beecd4d9f2d2221f94ff889bce390e7ea3478e921ca347034e6ee89661de9694902ff5c2eca9be349a0dbbb8cc1e545296b124ec23b4973e916331aa82d375034e2e33cc5476823fbd9bea76bab744c744c0d12274d2cb5e195997c04f0c4fb08b1cde5d0a2e78fa34890ed56e3b9dd982350155dc3225d1b870b7e87f5788196319edb9883f20c220f009abc94089036b924279ade7067a7754b4134cc366b0a5976efd1382199231b84e51569e0843aa8f63366f8f88b34b06173f52f618c2b0fb850806daecde93b9c5a18265beb877b4ecf4ff22353421f4e99566e2b2f251c13410aebb534b414f1fae5ac7141bf15ef64a65b026c9e095994bb0a3331c16c33ff102922a7c9e92b41ebe7df2ad0426e49384c94858c644fb262f0b0ab43bb81ba20629e03bfd59b937a455bc08e733ed93da10a379f92b85216bd1bc9a446456bf6093461f4f545515734a4767f74084aad9a51322e0946dd2d6de33b32863ba3559154e5a7ca9f94b2a930a27666f458d8bf78ec8dd0f56c8b11bdc58227d002702e11cd1003a57ec685f316b5e7c09bfa8ef2a7d6527e628b52d1c735a799ea0b3b8e096a19ad5ac127c14cda22ff052fca429a3a0625768d7b5d9072f68682bc24ecde4b7f8385152a149635787ba0159bdfc7b357d8e45d36e687f37ff7261aa2567a13f844609ea788d4cd54ea8b38b6408031d1cc5a9c930a9fd2aebf4e1cb04a2183c1b8e91bdf4cc0bd3e252c2935c036ff1969cd20b2fac92b49aecef11166906c09a237eaea24e10be43ca9e4aee922b528a374c847ad2037a6697131da42aa51a0491a23076403cf3ad54b45b93fbec7f4f012f67692db7245e8c2b037c209a3b6d6f573dd477d2725900cf0e559e51e01b11fcf06c29171d954e7e641ed16dc31bd06ed5810cedef6307a4dd10165796bd29b800d9870e687623bef21cf4920b118d6138443da53bd5a2ee73490936ef1b72b3baa115cd9109111a9ab4f4132487a2f33399c1154335ad5c79a04703c4d2ab0718424b9bfd40ea8a18dee8ea7c8c76642d8e39692aaa834546118a0cc7567e672a7e3e32d4f337e76bd71bfdb56c22e55d5d768ff87f08b7f5bc6e2f51ba03c91a5fb77e823e429e190a6c30b0c15b76249c5a56547405050ab0711d56d250d03ec66fd9a1df18b3c948359cc012eb0950e4eb576d1bceb73bcb8259964e6b41ba0571af7e4cb20034da5d29e47f65412dc1792044e8b7203b29c265913ccdf20e1674eab7d0d65889bf3a9d12cca0ee4a3964cccd874028678c8447a36230fb8fe0d8f86ca9d09b7e1e7c5ae5c1e9e0c5e566ad8a8878c6ebb0eccb5633b65e671f58c83d880547f3eca5351f83963cb7b60564df120b04155974f56457daadbaae346ba192e811ee33f5a096d4c47d1dc773965474bbd45ca635c6ff3d94a48f76f010c585f585bbd719ae6f59a6ecab3947061c9b00d4aa6eb2755b615874e90e3e79302c91a71a92fb62b866ca2bd60e1de6a0032ab15c4fec841ab96813c281bae4cb93494981e56364b249d0cd01f585b03fe257c64a3cebfba7acaae37a72890495b214b910a183f9c26c573a4e26bd09f665f6f46dd3a0ba1edfe5debbe1b482d2f38215aa34d796c39a925beb0afdf84dd5739dfc0d2bbb9ef2f081f96cbe109188d9b7700198629563c79cd6b7e634fe91b6d446adc483bd4521c6dbfe7b7800aa0b93767ce7f672055d911e9ed0039554839c099980d2ec95b95d46eb0cccff99013bb1e3bd8fa0ca94a73929682dc21a188022626eba253ec11af8048d6b6b69a329b20b2c87b41c284826e96965228f06b43c10530f7c6e7fcdb849cfb461e8f09e88423bc1a2d28a51f9032b1fd5def4b6d8ec72d31e805b8f17250c05fad3c0d580d04c7b886dc26ad6090321dae858360a8fa27cf2fe4743e32d3aa7a727925870a952bf661bbb344af2cc6489771472084a5dd1daa2ba62b04aff2eb1aea65f2d1f108e82aaf30c363155f53aa3dcc26d3362692a4e059e424570a219aa3d004b9eb1ee4a53de0628f02191ce49021dfee72c43559be30e1eff9b9a0cbe3a2dff6d72cf5c969b0d70a271dceb79bb20ffa8c42e06b2338db434351a5409853e5d4912faae210bcad0a6109bf549e68555ef191e9237525909a634998c5248d5efa46cb5fc62d13151ae13f529810a083171926c39fa5897463889c5de69880d8098330786ca0435af5198c041eed7eed07826633f131b3729ee2733a434d7240fe64ac8473ebc2c3b81940bb2b219d08056beb81b0b672d619e59263732e27ff1899c06bd79583bfd1c924746f2cd41c3ce44bcf9f488d022426bb592d3e63c9d338826e727e061d6455ca78f30be6c07385f1f761d70f5be8055e243aae2988daf13b467d3a65e7eaf279d52837cc26af394f9cd07d7923b77af2dd8b761d678cd94806b849baa6c131aa462bd10b7fe176c270c2484361ec5eebc0ac41636ec5bce746e8d7efdd495d08cb6b317d59e2b963da78092fa2503a7747f4e67acca526b77a44d89546c671bc22811877b6fe9724339da90bee0fcf9bec572617087bedebfb2d957a4095c64ae4dd20eae4cfc6541d0d842bcf64d4e5ecc840c17e00c53c92a439a9a052ae4f82c74f597787c7bd1b9d0b0312c25d64443d82d701e901d1c38a396b0d613b5f51cf9dc54f759ecf0b45c73a603dabe7f99b2aabaf7f36cb18a78e48cdb0c0574baf346a67abb514604064e96556817a7e445c259b3803cd00c82df3730eaeaae4273f713ca944589ad6d3f246dc014520532253c92d75c6d610d2faf0fdff59b3e2c315390b34875981e6d17f7211c27cc1d09242d5ecce11faf403e226c799e8d522a3c9b18fad9c6bf0066502131195cadedd4800974118370be136cb73c336a4c3e733cdf45f89e42ea23ab46f512a6577b23dc4d4e7fa61bfe342af69b50ca5f4c50d210f9736f5b11440ca71ed8c0a9997175094676576d3ce4d77ed3b206118c184287990de1c82ff96707d174f1511d34d0aff0eff9dd1e079048a00fd28d3d88dc8b833ad9b9347951fc0f9550772b57fc75ba5fa19611955fde4d5d9587cff6f1c35b82ee237a4817f999d5c05834442f773afdcd96ee09720712195e1388309d2fde99aac9628ae6dac0a67ad841825ed35b68117475f1ac5dcc6f6574e4e9557e33a67d21a2ae4b61117c52bb1c7c023b52612cb381d3729deb1)) (inline% c2Src))
      (fun _ => inline% c8Src))
    (fun _ _ => inline% c4Src)
    (Nat.beq (nat_lit 4) (Nat.div n (nat_lit 4294967296)))
    (Nat.beq (nat_lit 8) (Nat.div n (nat_lit 4294967296)))
    (Nat.beq (nat_lit 2) (Nat.div n (nat_lit 4294967296))) n)

kernel_rfl impl_eq : impl = implArg

theorem impl_correct : ∀ n, impl n = caSpecN n := fun n => by
  rw [impl_eq, implArg_eq, implOld2_eq]; exact implOld_correct n

end Submission
