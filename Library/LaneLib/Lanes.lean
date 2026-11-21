module

public import Init

@[expose] public section

/-!
# ARX inside big integers: lanes, guard bits, duplicates (core Lean only)

Words of width `w` live in lanes of pitch `L = w + g` (`g` guard bits) inside one `Nat`:
`pack L [x0, x1, ...] = x0 + 2^L * (x1 + 2^L * ...)`.  Every lemma is stated for general
`L`, `w`, `g`; the SHA-256 entry instantiates them with `w = 32`, `L = 96` (so `g = 64`).

The basic lemmas are in "cons form" `x + 2^L * X` with `x < 2^L` and `X` unbounded, which is
what the entry's pair lemmas need (an unbounded top lane); they are then lifted to lists.
This file imports nothing beyond the prelude (`Init`).  Sections:
1 lane read-back, 2 lane-wise bitwise ops, 3 lane-wise addition and guard bits,
4 broadcast and masks, 5 rotation through a duplicate, 6 shifts of packed vectors and the
sigma functions on lanes, 7 carry containment under unmasked junk, 8 representation modulo
`2^w` (junk tolerance), 9 Boolean identities (two functions in two lanes), 10 bitwise circuits
are lane-parallel.
-/

namespace Lanes

/-- `pack L l`: the words of `l` in lanes of pitch `L`, first word lowest. -/
def pack (L : Nat) : List Nat → Nat
  | [] => 0
  | x :: l => x + 2 ^ L * pack L l

theorem pack_nil (L : Nat) : pack L [] = 0 := rfl
theorem pack_cons (L x : Nat) (l : List Nat) : pack L (x :: l) = x + 2 ^ L * pack L l := rfl

/-! ## 1. Reading lanes back -/

/-- A bit below the pitch reads the low lane. -/
theorem testBit_cons_lo (L x X r : Nat) (hx : x < 2 ^ L) (hr : r < L) :
    (x + 2 ^ L * X).testBit r = x.testBit r := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add X hx r, if_pos hr]

/-- A bit at or above the pitch reads the upper lanes (which may be unbounded). -/
theorem testBit_cons_hi (L x X j : Nat) (hx : x < 2 ^ L) :
    (x + 2 ^ L * X).testBit (L + j) = X.testBit j := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add X hx (L + j), if_neg (by omega),
    Nat.add_sub_cancel_left]

/-- Bit `r` of lane `q` of a packed list whose entries fit the lanes. -/
theorem pack_testBit (L : Nat) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ L) → ∀ (q r : Nat), r < L →
    (pack L l).testBit (L * q + r) = (l.getD q 0).testBit r
  | [], _, q, r, _ => by simp [pack]
  | x :: l, hl, 0, r, hr => by
    rw [Nat.mul_zero, Nat.zero_add, pack_cons, testBit_cons_lo L x _ r (hl x List.mem_cons_self) hr,
      List.getD_cons_zero]
  | x :: l, hl, q + 1, r, hr => by
    rw [show L * (q + 1) + r = L + (L * q + r) by rw [Nat.mul_add_one]; omega, pack_cons,
      testBit_cons_hi L x _ _ (hl x List.mem_cons_self),
      pack_testBit L l (fun y hy => hl y (List.mem_cons_of_mem x hy)) q r hr, List.getD_cons_succ]

/-- The low lane as a remainder. -/
theorem mod_cons (L x X : Nat) (hx : x < 2 ^ L) : (x + 2 ^ L * X) % 2 ^ L = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

/-- Dropping the low lane by a shift (the upper lanes may be unbounded). -/
theorem shiftRight_cons (L x X : Nat) (hx : x < 2 ^ L) : (x + 2 ^ L * X) >>> L = X := by
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm (2 ^ L) X,
    Nat.add_mul_div_right x X (Nat.two_pow_pos L), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem pack_lt (L : Nat) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ L) → pack L l < 2 ^ (L * l.length)
  | [], _ => by simp [pack]
  | x :: l, hl => by
    have ih := pack_lt L l (fun y hy => hl y (List.mem_cons_of_mem x hy))
    have hx := hl x List.mem_cons_self
    rw [pack_cons, List.length_cons, Nat.mul_add_one, Nat.pow_add, Nat.mul_comm (2 ^ (L * l.length))]
    have h3 : 2 ^ L * (pack L l + 1) ≤ 2 ^ L * 2 ^ (L * l.length) := Nat.mul_le_mul_left _ ih
    rw [Nat.mul_add_one] at h3
    omega

/-- Whole-lane shifts: `>>> (L * j)` drops `j` lanes. -/
theorem pack_shiftRight_lanes (L : Nat) : ∀ (j : Nat) (l : List Nat), (∀ x ∈ l, x < 2 ^ L) →
    pack L l >>> (L * j) = pack L (l.drop j)
  | 0, l, _ => by simp
  | j + 1, [], _ => by simp [pack]
  | j + 1, x :: l, hl => by
    rw [Nat.mul_add_one, Nat.add_comm (L * j) L, Nat.shiftRight_add, pack_cons,
      shiftRight_cons L x _ (hl x List.mem_cons_self), List.drop_succ_cons,
      pack_shiftRight_lanes L j l (fun y hy => hl y (List.mem_cons_of_mem x hy))]

/-- Concatenation of lane vectors (the entry's window slide `(V >>> 96) + (V' <<< 672)`). -/
theorem pack_append (L : Nat) : ∀ (a b : List Nat),
    pack L (a ++ b) = pack L a + 2 ^ (L * a.length) * pack L b
  | [], b => by simp [pack]
  | x :: a, b => by
    rw [List.cons_append, pack_cons, pack_cons, pack_append L a b, List.length_cons, Nat.mul_add_one,
      Nat.pow_add, Nat.mul_add]
    ac_rfl

theorem pack_replicate_zero (L : Nat) : ∀ (j : Nat), pack L (List.replicate j 0) = 0
  | 0 => rfl
  | j + 1 => by rw [List.replicate_succ, pack_cons, pack_replicate_zero L j]; simp

/-- Whole-lane left shifts insert `j` zero lanes. -/
theorem pack_shiftLeft_lanes (L j : Nat) (l : List Nat) :
    pack L l <<< (L * j) = pack L (List.replicate j 0 ++ l) := by
  rw [pack_append, pack_replicate_zero, List.length_replicate, Nat.zero_add, Nat.shiftLeft_eq,
    Nat.mul_comm (pack L l)]

theorem getD_drop : ∀ (l : List Nat) (q : Nat), (l.drop q).getD 0 0 = l.getD q 0
  | [], q => by simp
  | _ :: _, 0 => rfl
  | x :: l, q + 1 => by rw [List.drop_succ_cons, List.getD_cons_succ]; exact getD_drop l q

theorem pack_mod (L : Nat) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ L) → pack L l % 2 ^ L = l.getD 0 0
  | [], _ => by simp [pack]
  | x :: l, hl => by rw [pack_cons, mod_cons L x _ (hl x List.mem_cons_self), List.getD_cons_zero]

/-- Lane extraction: shift by whole lanes, then reduce modulo the pitch. -/
theorem pack_extract (L : Nat) (l : List Nat) (hl : ∀ x ∈ l, x < 2 ^ L) (q : Nat) :
    (pack L l >>> (L * q)) % 2 ^ L = l.getD q 0 := by
  rw [pack_shiftRight_lanes L q l hl,
    pack_mod L (l.drop q) (fun x hx => hl x (List.mem_of_mem_drop hx)), getD_drop]

/-! ## 2. Lane-wise bitwise operations (any pitch, no guard bits needed) -/

theorem xor_cons (L x y X Y : Nat) (hx : x < 2 ^ L) (hy : y < 2 ^ L) :
    (x + 2 ^ L * X) ^^^ (y + 2 ^ L * Y) = (x ^^^ y) + 2 ^ L * (X ^^^ Y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hxy : x ^^^ y < 2 ^ L := Nat.xor_lt_two_pow hx hy
  rw [Nat.testBit_xor, Nat.add_comm x, Nat.add_comm y, Nat.add_comm (x ^^^ y),
    Nat.testBit_two_pow_mul_add X hx, Nat.testBit_two_pow_mul_add Y hy,
    Nat.testBit_two_pow_mul_add (X ^^^ Y) hxy]
  by_cases hi : i < L <;> simp [hi]

theorem and_cons (L x y X Y : Nat) (hx : x < 2 ^ L) (hy : y < 2 ^ L) :
    (x + 2 ^ L * X) &&& (y + 2 ^ L * Y) = (x &&& y) + 2 ^ L * (X &&& Y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hxy : x &&& y < 2 ^ L := Nat.and_lt_two_pow x hy
  rw [Nat.testBit_and, Nat.add_comm x, Nat.add_comm y, Nat.add_comm (x &&& y),
    Nat.testBit_two_pow_mul_add X hx, Nat.testBit_two_pow_mul_add Y hy,
    Nat.testBit_two_pow_mul_add (X &&& Y) hxy]
  by_cases hi : i < L <;> simp [hi]

theorem or_cons (L x y X Y : Nat) (hx : x < 2 ^ L) (hy : y < 2 ^ L) :
    (x + 2 ^ L * X) ||| (y + 2 ^ L * Y) = (x ||| y) + 2 ^ L * (X ||| Y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hxy : x ||| y < 2 ^ L := Nat.or_lt_two_pow hx hy
  rw [Nat.testBit_or, Nat.add_comm x, Nat.add_comm y, Nat.add_comm (x ||| y),
    Nat.testBit_two_pow_mul_add X hx, Nat.testBit_two_pow_mul_add Y hy,
    Nat.testBit_two_pow_mul_add (X ||| Y) hxy]
  by_cases hi : i < L <;> simp [hi]

theorem pack_xor (L : Nat) : ∀ (a b : List Nat), (∀ x ∈ a, x < 2 ^ L) → (∀ x ∈ b, x < 2 ^ L) →
    a.length = b.length → pack L a ^^^ pack L b = pack L (List.zipWith (· ^^^ ·) a b)
  | [], [], _, _, _ => by simp [pack]
  | x :: a, y :: b, ha, hb, hl => by
    simp only [List.zipWith_cons_cons, pack_cons]
    rw [xor_cons L x y _ _ (ha x List.mem_cons_self) (hb y List.mem_cons_self),
      pack_xor L a b (fun z hz => ha z (List.mem_cons_of_mem x hz))
        (fun z hz => hb z (List.mem_cons_of_mem y hz)) (by simpa using hl)]
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

theorem pack_and (L : Nat) : ∀ (a b : List Nat), (∀ x ∈ a, x < 2 ^ L) → (∀ x ∈ b, x < 2 ^ L) →
    a.length = b.length → pack L a &&& pack L b = pack L (List.zipWith (· &&& ·) a b)
  | [], [], _, _, _ => by simp [pack]
  | x :: a, y :: b, ha, hb, hl => by
    simp only [List.zipWith_cons_cons, pack_cons]
    rw [and_cons L x y _ _ (ha x List.mem_cons_self) (hb y List.mem_cons_self),
      pack_and L a b (fun z hz => ha z (List.mem_cons_of_mem x hz))
        (fun z hz => hb z (List.mem_cons_of_mem y hz)) (by simpa using hl)]
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

/-! ## 3. Lane-wise addition; guard bits -/

theorem add_lanes_aux (x y P Q : Nat) : x + P + (y + Q) = x + y + (P + Q) := by omega

/-- Addition is lane-wise with no hypothesis at all (it is linear); the lanes are readable
when the lane sums fit, see `pack_testBit`. -/
theorem pack_add (L : Nat) : ∀ (a b : List Nat), a.length = b.length →
    pack L a + pack L b = pack L (List.zipWith (· + ·) a b)
  | [], [], _ => rfl
  | x :: a, y :: b, hl => by
    simp only [List.zipWith_cons_cons, pack_cons]
    rw [← pack_add L a b (by simpa using hl), Nat.mul_add, add_lanes_aux]
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

/-- Guard bits: `m` words below `2^w` sum below `2^L` as soon as `m * 2^w ≤ 2^L`
(so `g` guard bits allow `2^g` summands). -/
theorem sum_fits (w L m s : Nat) (hs : s < m * 2 ^ w) (hm : m * 2 ^ w ≤ 2 ^ L) : s < 2 ^ L :=
  Nat.lt_of_lt_of_le hs hm

/-- Two words below `2^w` with one guard bit: the lane sum fits. -/
theorem two_words_fit (w x y : Nat) (hx : x < 2 ^ w) (hy : y < 2 ^ w) : x + y < 2 ^ (w + 1) := by
  rw [Nat.pow_add, Nat.pow_one]; omega

/-- Lane-wise `add` modulo `2^w` from one lane sum and one mask (`g ≥ 1`). -/
theorem add_cons_mask (L w x y X Y M : Nat) (hw : w ≤ L) (hxy : x + y < 2 ^ L) :
    ((x + 2 ^ L * X) + (y + 2 ^ L * Y)) &&& ((2 ^ w - 1) + 2 ^ L * M) =
      (x + y) % 2 ^ w + 2 ^ L * ((X + Y) &&& M) := by
  have hm : 2 ^ w - 1 < 2 ^ L :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w) Nat.zero_lt_one)
      (Nat.pow_le_pow_right (by decide) hw)
  rw [add_lanes_aux, ← Nat.mul_add, and_cons L (x + y) _ _ _ hxy hm,
    Nat.and_two_pow_sub_one_eq_mod]

/-! ## 4. Broadcast by multiplication; lane masks -/

/-- Scaling every lane is multiplying the packed number (exact, no hypothesis). -/
theorem pack_mul (L c : Nat) : ∀ (l : List Nat), c * pack L l = pack L (l.map (c * ·))
  | [] => by simp [pack]
  | x :: l => by
    simp only [List.map_cons, pack_cons]
    rw [Nat.mul_add, ← pack_mul L c l, Nat.mul_left_comm c (2 ^ L) (pack L l)]

/-- `rep L k = ∑_{i<k} 2^(L i)`; multiplying by it broadcasts a word to `k` lanes. -/
def rep (L k : Nat) : Nat := pack L (List.replicate k 1)

theorem broadcast (L k c : Nat) : c * rep L k = pack L (List.replicate k c) := by
  simp only [rep, pack_mul, List.map_replicate, Nat.mul_one]

theorem mask_entry_lt (L w : Nat) (hw : w ≤ L) : 2 ^ w - 1 < 2 ^ L :=
  Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w) Nat.zero_lt_one)
    (Nat.pow_le_pow_right (by decide) hw)

/-- Masking with `k` lanes of `2^w - 1` reduces the first `k` lanes modulo `2^w` and clears
the rest (the entry's `lm8 &&& smallS0 X15` keeps 8 of 15 lanes). -/
theorem pack_mask (L w : Nat) (hw : w ≤ L) : ∀ (k : Nat) (l : List Nat), (∀ x ∈ l, x < 2 ^ L) →
    pack L l &&& pack L (List.replicate k (2 ^ w - 1)) = pack L ((l.take k).map (· % 2 ^ w))
  | 0, l, _ => by simp [pack]
  | k + 1, [], _ => by simp [pack]
  | k + 1, x :: l, hl => by
    rw [List.replicate_succ, List.take_succ_cons, List.map_cons, pack_cons, pack_cons, pack_cons,
      and_cons L x (2 ^ w - 1) _ _ (hl x List.mem_cons_self) (mask_entry_lt L w hw),
      Nat.and_two_pow_sub_one_eq_mod, pack_mask L w hw k l (fun y hy => hl y (List.mem_cons_of_mem x hy))]

/-! ## 5. Rotation through a duplicate -/

/-- Right rotation of a `w`-bit word, arithmetic form. -/
def rotr (w x r : Nat) : Nat := x / 2 ^ r + 2 ^ (w - r) * (x % 2 ^ r)

theorem dup_core (P Q q m : Nat) (hP : 0 < P) (hm : m < P) :
    (P * q + m) * (Q * P + 1) / P = q + Q * m + Q * P * q := by
  have e : (P * q + m) * (Q * P + 1) = m + P * (q * Q * P + m * Q + q) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    ac_rfl
  rw [e, Nat.add_mul_div_left m _ hP, Nat.div_eq_of_lt hm, Nat.zero_add]
  ac_rfl

/-- The duplicate `x * (2^w + 1)` shifted right by `r ≤ w` is the rotation plus the junk
`2^w * (x >>> r)` above the word: an exact identity, for every width and every `x`
(for `x < 2^w` the first summand is the `w`-bit rotation, `rotr_lt`). -/
theorem dup_shiftRight (w x r : Nat) (hr : r ≤ w) :
    (x * (2 ^ w + 1)) >>> r = rotr w x r + 2 ^ w * (x / 2 ^ r) := by
  have hw : 2 ^ w = 2 ^ (w - r) * 2 ^ r := by rw [← Nat.pow_add, Nat.sub_add_cancel hr]
  have hm : x % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
  have key := dup_core (2 ^ r) (2 ^ (w - r)) (x / 2 ^ r) (x % 2 ^ r) (Nat.two_pow_pos r) hm
  rw [Nat.div_add_mod, ← hw] at key
  rw [Nat.shiftRight_eq_div_pow, rotr]
  exact key

theorem rotr_lt (w x r : Nat) (hx : x < 2 ^ w) (hr : r ≤ w) : rotr w x r < 2 ^ w := by
  have hw : 2 ^ w = 2 ^ (w - r) * 2 ^ r := by rw [← Nat.pow_add, Nat.sub_add_cancel hr]
  have h1 : x / 2 ^ r < 2 ^ (w - r) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← hw]; exact hx
  have h2 : x % 2 ^ r + 1 ≤ 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
  have h3 : 2 ^ (w - r) * (x % 2 ^ r) + 2 ^ (w - r) ≤ 2 ^ (w - r) * 2 ^ r := by
    rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ h2
  rw [rotr, hw]
  omega

/-- The arithmetic rotation agrees with the shift-or-mask form of the specification. -/
theorem rotr_eq_or (w x r : Nat) (hx : x < 2 ^ w) (hr : r ≤ w) :
    ((x >>> r) ||| (x <<< (w - r))) % 2 ^ w = rotr w x r := by
  have hw : 2 ^ w = 2 ^ (w - r) * 2 ^ r := by rw [← Nat.pow_add, Nat.sub_add_cancel hr]
  have h1 : x >>> r < 2 ^ (w - r) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← hw]; exact hx
  have h2 : (x <<< (w - r)) % 2 ^ w = 2 ^ (w - r) * (x % 2 ^ r) := by
    rw [Nat.shiftLeft_eq, hw, Nat.mul_comm x, Nat.mul_mod_mul_left]
  rw [Nat.or_mod_two_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w r))),
    h2, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h1, rotr, Nat.shiftRight_eq_div_pow, Nat.add_comm]

/-- Reading the rotation off the duplicate: the low `w` bits (the entry's `rot_eq`, `w = 32`). -/
theorem dup_rotr (w x r : Nat) (hx : x < 2 ^ w) (hr : r ≤ w) :
    ((x * (2 ^ w + 1)) >>> r) % 2 ^ w = ((x >>> r) ||| (x <<< (w - r))) % 2 ^ w := by
  rw [dup_shiftRight w x r hr, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (rotr_lt w x r hx hr), rotr_eq_or w x r hx hr]

/-- The junk above the word is small: the shifted duplicate is below `2^(2w - r)`. -/
theorem dup_shiftRight_lt (w x r : Nat) (hx : x < 2 ^ w) (hr : r ≤ w) :
    (x * (2 ^ w + 1)) >>> r < 2 ^ (2 * w - r) := by
  rw [dup_shiftRight w x r hr]
  have h1 := rotr_lt w x r hx hr
  have hw : 2 ^ (2 * w - r) = 2 ^ w * 2 ^ (w - r) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hq : x / 2 ^ r < 2 ^ (w - r) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← Nat.pow_add, Nat.sub_add_cancel hr]; exact hx
  have h3 : 2 ^ w * (x / 2 ^ r) + 2 ^ w ≤ 2 ^ w * 2 ^ (w - r) := by
    rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ hq
  rw [hw]
  omega

/-- Composing shifts: the entry computes `D >>> 11` as `(D >>> 6) >>> 5` on a smaller operand. -/
theorem shiftRight_shiftRight (D a b : Nat) : (D >>> a) >>> b = D >>> (a + b) :=
  (Nat.shiftRight_add D a b).symm

/-- A duplicate of a word fits a lane of pitch `L ≥ 2w` (`g ≥ w`). -/
theorem dup_lt_pow (L w x : Nat) (hx : x < 2 ^ w) (hL : w + w ≤ L) : (2 ^ w + 1) * x < 2 ^ L := by
  have h1 : (2 ^ w + 1) * (x + 1) ≤ (2 ^ w + 1) * 2 ^ w := Nat.mul_le_mul_left _ hx
  rw [Nat.mul_add_one, Nat.add_one_mul (2 ^ w) (2 ^ w)] at h1
  have h2 : 2 ^ w * 2 ^ w ≤ 2 ^ L := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hL
  omega

/-! ## 6. Shifts of packed vectors, and the sigma functions on lanes -/

/-- After `>>> s`, bit `r` of lane `q` is bit `r` of the shifted lane, as long as `r + s < L`
(the bits at or above `L - s` are leaked from the next lane). -/
theorem pack_shiftRight_testBit (L : Nat) (l : List Nat) (hl : ∀ x ∈ l, x < 2 ^ L) (s q r : Nat)
    (hr : r + s < L) :
    (pack L l >>> s).testBit (L * q + r) = ((l.getD q 0) >>> s).testBit r := by
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, show s + (L * q + r) = L * q + (s + r) by omega,
    pack_testBit L l hl q (s + r) (by omega)]

theorem getD_map_mul (c : Nat) : ∀ (l : List Nat) (q : Nat), (l.map (c * ·)).getD q 0 = c * l.getD q 0
  | [], q => by simp
  | x :: l, 0 => by simp
  | x :: l, q + 1 => by simp only [List.map_cons, List.getD_cons_succ]; exact getD_map_mul c l q

/-- The shape of σ₀, σ₁: two shifts of the duplicate and one plain shift, xored. -/
def sigS (w r1 r2 s x : Nat) : Nat :=
  ((2 ^ w + 1) * x) >>> r1 ^^^ ((2 ^ w + 1) * x) >>> r2 ^^^ x >>> s

/-- The shape of Σ₀, Σ₁: three shifts of the duplicate, xored. -/
def sigB (w r1 r2 r3 x : Nat) : Nat :=
  ((2 ^ w + 1) * x) >>> r1 ^^^ ((2 ^ w + 1) * x) >>> r2 ^^^ ((2 ^ w + 1) * x) >>> r3

/-- σ on a packed vector is σ on every lane, on the bits below `L - max shift`
(the entry's `smallS0_lane`, `smallS1_lane`: `L = 96`, bits below 78 and 77). -/
theorem sigS_lane (L w r1 r2 s : Nat) (hL : w + w ≤ L) (l : List Nat) (hl : ∀ x ∈ l, x < 2 ^ w)
    (q r : Nat) (h1 : r + r1 < L) (h2 : r + r2 < L) (h3 : r + s < L) :
    (sigS w r1 r2 s (pack L l)).testBit (L * q + r) = (sigS w r1 r2 s (l.getD q 0)).testBit r := by
  have hL' : ∀ x ∈ l, x < 2 ^ L := fun x hx =>
    Nat.lt_of_lt_of_le (hl x hx) (Nat.pow_le_pow_right (by decide) (by omega))
  have hD : ∀ y ∈ l.map ((2 ^ w + 1) * ·), y < 2 ^ L := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact dup_lt_pow L w x (hl x hx) hL
  simp only [sigS, Nat.testBit_xor]
  rw [pack_mul, pack_shiftRight_testBit L _ hD r1 q r h1, pack_shiftRight_testBit L _ hD r2 q r h2,
    pack_shiftRight_testBit L l hL' s q r h3, getD_map_mul]

theorem sigB_lane (L w r1 r2 r3 : Nat) (hL : w + w ≤ L) (l : List Nat) (hl : ∀ x ∈ l, x < 2 ^ w)
    (q r : Nat) (h1 : r + r1 < L) (h2 : r + r2 < L) (h3 : r + r3 < L) :
    (sigB w r1 r2 r3 (pack L l)).testBit (L * q + r) = (sigB w r1 r2 r3 (l.getD q 0)).testBit r := by
  have hD : ∀ y ∈ l.map ((2 ^ w + 1) * ·), y < 2 ^ L := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact dup_lt_pow L w x (hl x hx) hL
  simp only [sigB, Nat.testBit_xor]
  rw [pack_mul, pack_shiftRight_testBit L _ hD r1 q r h1, pack_shiftRight_testBit L _ hD r2 q r h2,
    pack_shiftRight_testBit L _ hD r3 q r h3, getD_map_mul]

/-- Modulo `2^w` the σ shape is the specification's xor of rotations and a shift. -/
theorem sigS_mod (w r1 r2 s x : Nat) (hx : x < 2 ^ w) (h1 : r1 ≤ w) (h2 : r2 ≤ w) :
    sigS w r1 r2 s x % 2 ^ w =
      ((x >>> r1 ||| x <<< (w - r1)) % 2 ^ w) ^^^ ((x >>> r2 ||| x <<< (w - r2)) % 2 ^ w) ^^^
        (x >>> s) % 2 ^ w := by
  rw [sigS, Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, Nat.mul_comm (2 ^ w + 1) x,
    dup_rotr w x r1 hx h1, dup_rotr w x r2 hx h2]

theorem sigB_mod (w r1 r2 r3 x : Nat) (hx : x < 2 ^ w) (h1 : r1 ≤ w) (h2 : r2 ≤ w) (h3 : r3 ≤ w) :
    sigB w r1 r2 r3 x % 2 ^ w =
      ((x >>> r1 ||| x <<< (w - r1)) % 2 ^ w) ^^^ ((x >>> r2 ||| x <<< (w - r2)) % 2 ^ w) ^^^
        ((x >>> r3 ||| x <<< (w - r3)) % 2 ^ w) := by
  rw [sigB, Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, Nat.mul_comm (2 ^ w + 1) x,
    dup_rotr w x r1 hx h1, dup_rotr w x r2 hx h2, dup_rotr w x r3 hx h3]

/-! ## 7. Carry containment under unmasked junk (the pair lemma, in general) -/

/-- Lane `x` carries garbage at and above bit `B ≤ L`; adding `y` to it stays inside the lane
as soon as the clean part plus `y` stays below `2^B`. -/
theorem lane_add_fits (L B x y : Nat) (hB : B ≤ L) (hx : x < 2 ^ L) (hxy : x % 2 ^ B + y < 2 ^ B) :
    x + y < 2 ^ L := by
  have hw : 2 ^ L = 2 ^ B * 2 ^ (L - B) := by rw [← Nat.pow_add, Nat.add_sub_of_le hB]
  have hq : x / 2 ^ B < 2 ^ (L - B) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos B), Nat.mul_comm, ← hw]; exact hx
  have h3 : 2 ^ B * (x / 2 ^ B) + 2 ^ B ≤ 2 ^ B * 2 ^ (L - B) := by
    rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ hq
  have h4 := Nat.div_add_mod x (2 ^ B)
  rw [hw]
  omega

/-- And the low `B` bits of the lane sum are the clean sum. -/
theorem lane_add_mod (B x y : Nat) (hxy : x % 2 ^ B + y < 2 ^ B) :
    (x + y) % 2 ^ B = x % 2 ^ B + y := by
  have hy : y < 2 ^ B := by omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hxy]

/-- Two lanes with junk, added to two clean addends: the sum splits into lanes, the top lane is
exact and the bottom lane is right below `B` (the entry's `pair_lemma` with `B = 77`). -/
theorem pair_add (L B x y X Y : Nat) (hB : B ≤ L) (hx : x < 2 ^ L) (hxy : x % 2 ^ B + y < 2 ^ B) :
    ((x + 2 ^ L * X) + (y + 2 ^ L * Y)) >>> L = X + Y ∧
      ((x + 2 ^ L * X) + (y + 2 ^ L * Y)) % 2 ^ B = x % 2 ^ B + y := by
  have hf := lane_add_fits L B x y hB hx hxy
  have e : (x + 2 ^ L * X) + (y + 2 ^ L * Y) = (x + y) + 2 ^ L * (X + Y) := by
    rw [Nat.mul_add, add_lanes_aux]
  refine ⟨?_, ?_⟩
  · rw [e, shiftRight_cons L _ _ hf]
  · have hw : 2 ^ L = 2 ^ B * 2 ^ (L - B) := by rw [← Nat.pow_add, Nat.add_sub_of_le hB]
    rw [e, hw, Nat.mul_assoc, Nat.add_mul_mod_self_left, lane_add_mod B x y hxy]

/-! ## 8. Representation modulo `2^w`: junk above the word is harmless, except under shifts -/

theorem rep_add (w a a' b b' : Nat) (ha : a % 2 ^ w = a' % 2 ^ w) (hb : b % 2 ^ w = b' % 2 ^ w) :
    (a + b) % 2 ^ w = (a' + b') % 2 ^ w := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

theorem rep_mul (w a a' b b' : Nat) (ha : a % 2 ^ w = a' % 2 ^ w) (hb : b % 2 ^ w = b' % 2 ^ w) :
    (a * b) % 2 ^ w = (a' * b') % 2 ^ w := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

theorem rep_xor (w a a' b b' : Nat) (ha : a % 2 ^ w = a' % 2 ^ w) (hb : b % 2 ^ w = b' % 2 ^ w) :
    (a ^^^ b) % 2 ^ w = (a' ^^^ b') % 2 ^ w := by
  rw [Nat.xor_mod_two_pow, ha, hb, ← Nat.xor_mod_two_pow]

theorem rep_and (w a a' b b' : Nat) (ha : a % 2 ^ w = a' % 2 ^ w) (hb : b % 2 ^ w = b' % 2 ^ w) :
    (a &&& b) % 2 ^ w = (a' &&& b') % 2 ^ w := by
  rw [Nat.and_mod_two_pow, ha, hb, ← Nat.and_mod_two_pow]

theorem rep_or (w a a' b b' : Nat) (ha : a % 2 ^ w = a' % 2 ^ w) (hb : b % 2 ^ w = b' % 2 ^ w) :
    (a ||| b) % 2 ^ w = (a' ||| b') % 2 ^ w := by
  rw [Nat.or_mod_two_pow, ha, hb, ← Nat.or_mod_two_pow]

/-- Junk above the word is cleared by the mask (`Nat.land 0xffffffff` in the entry). -/
theorem rep_clear (w a j : Nat) : (a + 2 ^ w * j) &&& (2 ^ w - 1) = a % 2 ^ w := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left]

/-- Shifts are not junk tolerant: `0` and `2` agree modulo `2`, their halves do not. -/
theorem shiftRight_not_rep : ∃ a a' : Nat, a % 2 ^ 1 = a' % 2 ^ 1 ∧ (a >>> 1) % 2 ^ 1 ≠ (a' >>> 1) % 2 ^ 1 :=
  ⟨0, 2, by decide⟩

/-! ## 9. Boolean identities: one mux evaluates `Ch` and `Maj` -/

/-- The multiplexer `ch x y z = if x then y else z`, bitwise. -/
def ch (x y z : Nat) : Nat := z ^^^ (x &&& (y ^^^ z))
def maj (a b c : Nat) : Nat := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- `Maj` is `Ch` of other operands: `Maj a b c = Ch (a ^^^ b) c b` (the entry's `major`). -/
theorem maj_eq_ch (a b c : Nat) : maj a b c = ch (a ^^^ b) c b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [maj, ch, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

/-- The second form of the same fact: `Maj a b c = Ch a (b ||| c) (b &&& c)`. -/
theorem maj_eq_ch' (a b c : Nat) : maj a b c = ch a (b ||| c) (b &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [maj, ch, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

/-- The mux agrees with the specification's `(x &&& y) ^^^ (¬x &&& z)` for `w`-bit `y`, `z`
and any `x` (junk in the selector is harmless): the entry's `choose_eq`. -/
theorem ch_eq_spec (w x y z : Nat) (hy : y < 2 ^ w) (hz : z < 2 ^ w) :
    ch x y z = (x &&& y) ^^^ ((x ^^^ (2 ^ w - 1)) &&& z) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [ch, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < w
  · simp only [hi, decide_true]
    cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> rfl
  · have h1 : y.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : z.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, h1, h2]

/-- One operation sequence, two functions: the mux on `[e, a^^^b]`, `[f, c]`, `[g, b]` computes
`Ch e f g` in lane 0 and `Maj a b c` in lane 1, at any pitch `L` with `e, f, g < 2^L`
(the top lane needs no bound). -/
theorem ch_maj_lanes (L e f g a b c : Nat) (he : e < 2 ^ L) (hf : f < 2 ^ L) (hg : g < 2 ^ L) :
    ch (pack L [e, a ^^^ b]) (pack L [f, c]) (pack L [g, b]) = pack L [ch e f g, maj a b c] := by
  rw [maj_eq_ch]
  simp only [ch, pack_cons, pack_nil, Nat.mul_zero, Nat.add_zero]
  rw [xor_cons L f g c b hf hg, and_cons L e (f ^^^ g) (a ^^^ b) (c ^^^ b) he (Nat.xor_lt_two_pow hf hg),
    xor_cons L g (e &&& (f ^^^ g)) b ((a ^^^ b) &&& (c ^^^ b)) hg
      (Nat.and_lt_two_pow e (Nat.xor_lt_two_pow hf hg))]

/-! ## 10. Any bitwise circuit is lane-parallel (per-lane constants give per-lane functions) -/

/-- Bitwise expressions over variables and per-lane constant vectors. -/
inductive BE where
  | var (i : Nat)
  | cst (c : List Nat)
  | and (a b : BE)
  | or (a b : BE)
  | xor (a b : BE)

/-- Evaluation on packed values `env i` (constants are packed at pitch `L`). -/
def BE.evalP (L : Nat) (env : Nat → Nat) : BE → Nat
  | .var i => env i
  | .cst c => pack L c
  | .and a b => a.evalP L env &&& b.evalP L env
  | .or a b => a.evalP L env ||| b.evalP L env
  | .xor a b => a.evalP L env ^^^ b.evalP L env

/-- Evaluation in lane `q`, on lane values `lanes i q`. -/
def BE.evalL (lanes : Nat → Nat → Nat) (q : Nat) : BE → Nat
  | .var i => lanes i q
  | .cst c => c.getD q 0
  | .and a b => a.evalL lanes q &&& b.evalL lanes q
  | .or a b => a.evalL lanes q ||| b.evalL lanes q
  | .xor a b => a.evalL lanes q ^^^ b.evalL lanes q

/-- All constants fit the lanes. -/
def BE.good (L : Nat) : BE → Prop
  | .var _ => True
  | .cst c => ∀ x ∈ c, x < 2 ^ L
  | .and a b => a.good L ∧ b.good L
  | .or a b => a.good L ∧ b.good L
  | .xor a b => a.good L ∧ b.good L

/-- Bit `r` of lane `q` of the packed evaluation is bit `r` of the lane evaluation. -/
theorem BE.lane_testBit (L : Nat) (env : Nat → Nat) (lanes : Nat → Nat → Nat)
    (henv : ∀ i q r, r < L → (env i).testBit (L * q + r) = (lanes i q).testBit r) :
    ∀ (e : BE), e.good L → ∀ (q r : Nat), r < L →
      (e.evalP L env).testBit (L * q + r) = (e.evalL lanes q).testBit r
  | .var i, _, q, r, hr => henv i q r hr
  | .cst c, hc, q, r, hr => pack_testBit L c hc q r hr
  | .and a b, hg, q, r, hr => by
    obtain ⟨ha, hb⟩ := hg
    simp only [BE.evalP, BE.evalL, Nat.testBit_and]
    rw [BE.lane_testBit L env lanes henv a ha q r hr, BE.lane_testBit L env lanes henv b hb q r hr]
  | .or a b, hg, q, r, hr => by
    obtain ⟨ha, hb⟩ := hg
    simp only [BE.evalP, BE.evalL, Nat.testBit_or]
    rw [BE.lane_testBit L env lanes henv a ha q r hr, BE.lane_testBit L env lanes henv b hb q r hr]
  | .xor a b, hg, q, r, hr => by
    obtain ⟨ha, hb⟩ := hg
    simp only [BE.evalP, BE.evalL, Nat.testBit_xor]
    rw [BE.lane_testBit L env lanes henv a ha q r hr, BE.lane_testBit L env lanes henv b hb q r hr]

end Lanes
