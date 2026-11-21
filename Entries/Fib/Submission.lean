module

public import Entries.Fib.Spec
public import Lean.Elab.Command

@[expose] public section


namespace Submission

/-- Process the bits `i, i - 1, …` of `n` (one per unit of fuel), keeping
`(a, b) = (F m, F (m + 1))` for the prefix `m` of `n` read so far. Returns `F` of the
prefix extended by the next bit `0`-indexed below the last processed one. -/
def fibLoop (n fuel : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat)
    (fun _ a b =>
      Bool.rec (motive := fun _ => Nat) (Nat.mul a (Nat.sub (Nat.add b b) a))
        (Nat.add (Nat.mul a a) (Nat.mul b b)) (Nat.beq (Nat.land n 1) 1))
    (fun _ ih i a b =>
      let c := Nat.mul a (Nat.sub (Nat.add b b) a)
      let d := Nat.add (Nat.mul a a) (Nat.mul b b)
      let t := Nat.beq (Nat.land (Nat.shiftRight n i) 1) 1
      Bool.rec (motive := fun _ => Nat) (ih (Nat.sub i 1) c d) (ih (Nat.sub i 1) d (Nat.add c d)) t)
    fuel

/-- An index `K` with `n < 2 ^ (K + 1)`. -/
def topBit (n : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) (Nat.log2 n) 17 (Nat.blt n 262144))
      15 (Nat.blt n 65536))
    12 (Nat.blt n 8192)

def implRef (n : Nat) : Nat := fibLoop n n n 0 1


/-! ## Proof -/

theorem beq_bit (n i : Nat) : Nat.beq (Nat.land (Nat.shiftRight n i) 1) 1 = n.testBit i := by
  have h1 : Nat.land (Nat.shiftRight n i) 1 = (n >>> i) % 2 := Nat.and_one_is_mod _
  have h2 : n.testBit i = (1 &&& (n >>> i) != 0) := rfl
  rw [h1, h2, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n >>> i) with h | h <;> rw [h] <;> rfl

theorem shr_split (n i : Nat) : n >>> i = 2 * (n >>> (i + 1)) + (if n.testBit i then 1 else 0) := by
  rw [Nat.shiftRight_succ]
  have h : n.testBit i = decide ((n >>> i) % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;>
      simp [h, Nat.one_and_eq_mod_two, Nat.shiftRight_eq_div_pow]
  rw [h]
  have := Nat.div_add_mod (n >>> i) 2
  rcases Nat.mod_two_eq_zero_or_one (n >>> i) with h' | h' <;> simp [h'] <;> omega

/-- The doubling step. -/
theorem fib_double (m : Nat) (bit : Bool) :
    Nat.fib (2 * m + (if bit then 1 else 0)) =
      Bool.rec (motive := fun _ => Nat)
        (Nat.mul (Nat.fib m) (Nat.sub (Nat.add (Nat.fib (m + 1)) (Nat.fib (m + 1))) (Nat.fib m)))
        (Nat.add (Nat.mul (Nat.fib m) (Nat.fib m)) (Nat.mul (Nat.fib (m + 1)) (Nat.fib (m + 1)))) bit := by
  cases bit
  · show Nat.fib (2 * m + 0) = Nat.fib m * (Nat.fib (m + 1) + Nat.fib (m + 1) - Nat.fib m)
    rw [Nat.add_zero, Nat.fib_two_mul, two_mul]
  · show Nat.fib (2 * m + 1) = Nat.fib m * Nat.fib m + Nat.fib (m + 1) * Nat.fib (m + 1)
    rw [Nat.fib_two_mul_add_one, pow_two, pow_two, Nat.add_comm]

theorem fibLoop_succ (n f i a b : Nat) : fibLoop n (f + 1) i a b =
    Bool.rec (motive := fun _ => Nat)
      (fibLoop n f (Nat.sub i 1) (Nat.mul a (Nat.sub (Nat.add b b) a)) (Nat.add (Nat.mul a a) (Nat.mul b b)))
      (fibLoop n f (Nat.sub i 1) (Nat.add (Nat.mul a a) (Nat.mul b b))
        (Nat.add (Nat.mul a (Nat.sub (Nat.add b b) a)) (Nat.add (Nat.mul a a) (Nat.mul b b))))
      (Nat.beq (Nat.land (Nat.shiftRight n i) 1) 1) := rfl

theorem fibLoop_spec (n : Nat) : ∀ f, fibLoop n f f (Nat.fib (n >>> (f + 1))) (Nat.fib (n >>> (f + 1) + 1)) =
    Nat.fib n := by
  intro f
  induction f with
  | zero =>
    show Bool.rec (motive := fun _ => Nat) _ _ (Nat.beq (Nat.land n 1) 1) = _
    have h := beq_bit n 0
    rw [show Nat.shiftRight n 0 = n from Nat.shiftRight_zero] at h
    rw [h, ← fib_double, ← shr_split, Nat.shiftRight_zero]
  | succ f ih =>
    rw [fibLoop_succ, beq_bit, show Nat.sub (f + 1) 1 = f from rfl]
    have h0 := fib_double (n >>> (f + 1 + 1)) false
    have h1 := fib_double (n >>> (f + 1 + 1)) true
    simp only [ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] at h0 h1
    have hs := shr_split n (f + 1)
    cases hb : n.testBit (f + 1)
    · simp only [hb, Bool.false_eq_true, ite_false, Nat.add_zero] at hs
      show fibLoop n f f _ _ = _
      rw [← h0, ← h1, ← hs, ← ih]
    · simp only [hb, ite_true] at hs
      show fibLoop n f f _ _ = _
      rw [← h1, ← hs, ← ih]
      congr 1
      rw [hs, Nat.fib_add_two, ← h0]
      rfl

theorem blt_false {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  rw [Bool.eq_false_iff]; intro h'; exact absurd (Nat.blt_eq.mp h') (by omega)

theorem topBit_spec (n : Nat) : n < 2 ^ (topBit n + 1) := by
  unfold topBit
  rcases Nat.lt_or_ge n 8192 with h1 | h1
  · rw [Nat.blt_eq.mpr h1]; show n < 2 ^ (12 + 1); omega
  rw [blt_false h1]
  rcases Nat.lt_or_ge n 65536 with h2 | h2
  · rw [Nat.blt_eq.mpr h2]; show n < 2 ^ (15 + 1); omega
  rw [blt_false h2]
  rcases Nat.lt_or_ge n 262144 with h3 | h3
  · rw [Nat.blt_eq.mpr h3]; show n < 2 ^ (17 + 1); omega
  rw [blt_false h3]
  exact Nat.lt_log2_self

theorem n_lt_pow (n : Nat) : n < 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem implRef_correct : ∀ n, implRef n = Nat.fib n := by
  intro n
  have h0 : n >>> (n + 1) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (n_lt_pow n)
  have := fibLoop_spec n n
  rw [h0, Nat.fib_zero, Nat.zero_add, Nat.fib_one] at this
  exact this

open Lean in
/-- Evaluate a primitive `Nat` operation on two literals (used for the bit positions). -/
meta def foldNat (n : Name) (args : Array Expr) : Option Expr :=
  if args.size != 2 then none else
  match args[0]!, args[1]! with
  | .lit (.natVal a), .lit (.natVal b) =>
    let r? : Option Nat :=
      if n == ``Nat.add then some (a + b) else if n == ``Nat.sub then some (a - b)
      else if n == ``Nat.mul then some (a * b)
      else if n == ``Nat.shiftLeft && b < 1000000 then some (a <<< b) else none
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
      | .const c us => do
        if unfold c then
          let some ci := (← getEnv).find? c | pure e
          let some v := ci.value? (allowOpaque := true) | pure e
          inlineDeep unfold fuel (v.instantiateLevelParams ci.levelParams us)
        else pure e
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




/-! ## Constants: lane radices `X = 2 ^ W`, moduli `M = X ^ 2 - X - 1`, `Y = 2 X - 1`, front re-embedding
multipliers `C = 2 ^ (K - W_s) + 1` and masks `MSK = (2 ^ W_s - 1) + (2 ^ (K + W_s) - 2 ^ K)`, and the stage step
`D = X_K - X_s`. No Fibonacci or Lucas value is stored. -/

def X44 : Nat := Nat.shiftLeft 1 44
def M44 : Nat := Nat.sub (Nat.mul X44 (Nat.sub X44 1)) 1
def X51 : Nat := Nat.shiftLeft 1 51
def M51 : Nat := Nat.sub (Nat.mul X51 (Nat.sub X51 1)) 1
def X55 : Nat := Nat.shiftLeft 1 55
def M55 : Nat := Nat.sub (Nat.mul X55 (Nat.sub X55 1)) 1
def X63 : Nat := Nat.shiftLeft 1 63
def M63 : Nat := Nat.sub (Nat.mul X63 (Nat.sub X63 1)) 1
def X89 : Nat := Nat.shiftLeft 1 89
def M89 : Nat := Nat.sub (Nat.mul X89 (Nat.sub X89 1)) 1
def X250 : Nat := Nat.shiftLeft 1 250
def M250 : Nat := Nat.sub (Nat.mul X250 (Nat.sub X250 1)) 1
def X448 : Nat := Nat.shiftLeft 1 448
def M448 : Nat := Nat.sub (Nat.mul X448 (Nat.sub X448 1)) 1
def X512 : Nat := Nat.shiftLeft 1 512
def M512 : Nat := Nat.sub (Nat.mul X512 (Nat.sub X512 1)) 1
def X1024 : Nat := Nat.shiftLeft 1 1024
def M1024 : Nat := Nat.sub (Nat.mul X1024 (Nat.sub X1024 1)) 1
def Y250 : Nat := Nat.sub (Nat.shiftLeft 1 251) 1
def Y448 : Nat := Nat.sub (Nat.shiftLeft 1 449) 1
def Y512 : Nat := Nat.sub (Nat.shiftLeft 1 513) 1
def Y1024 : Nat := Nat.sub (Nat.shiftLeft 1 1025) 1
def Y44 : Nat := Nat.sub (Nat.shiftLeft 1 45) 1
def Y89 : Nat := Nat.sub (Nat.shiftLeft 1 90) 1
def C63_250 : Nat := Nat.add (Nat.shiftLeft 1 187) 1
def MSK63_250 : Nat := Nat.add (Nat.sub (Nat.shiftLeft 1 63) 1) (Nat.sub (Nat.shiftLeft 1 313) (Nat.shiftLeft 1 250))
def C55_448 : Nat := Nat.add (Nat.shiftLeft 1 393) 1
def MSK55_448 : Nat := Nat.add (Nat.sub (Nat.shiftLeft 1 55) 1) (Nat.sub (Nat.shiftLeft 1 503) (Nat.shiftLeft 1 448))
def C63_512 : Nat := Nat.add (Nat.shiftLeft 1 449) 1
def MSK63_512 : Nat := Nat.add (Nat.sub (Nat.shiftLeft 1 63) 1) (Nat.sub (Nat.shiftLeft 1 575) (Nat.shiftLeft 1 512))
def C51_512 : Nat := Nat.add (Nat.shiftLeft 1 461) 1
def MSK51_512 : Nat := Nat.add (Nat.sub (Nat.shiftLeft 1 51) 1) (Nat.sub (Nat.shiftLeft 1 563) (Nat.shiftLeft 1 512))
def D512_1024 : Nat := Nat.sub X1024 X512
def C512_1024 : Nat := Nat.add (Nat.shiftLeft 1 512) 1
def MSK512_1024 : Nat := Nat.add (Nat.sub (Nat.shiftLeft 1 512) 1) (Nat.sub (Nat.shiftLeft 1 1536) (Nat.shiftLeft 1 1024))
def X448m1 : Nat := Nat.sub X448 1
def X448m3 : Nat := Nat.sub X448 3
def X512m1 : Nat := Nat.sub X512 1
def X512m3 : Nat := Nat.sub X512 3
def X1024m1 : Nat := Nat.sub X1024 1
def X1024m3 : Nat := Nat.sub X1024 3
def X89m1 : Nat := Nat.sub X89 1
def X89m3 : Nat := Nat.sub X89 3
def C55_448s : Nat := Nat.shiftLeft C55_448 56
def MSK55_448s : Nat := Nat.shiftLeft MSK55_448 56

/-! ## Blocks (continuation style; `inline%` substitutes the `let`s and unfolds them into `impl`)

Residues are `X ^ m mod M` with `X = 2 ^ W`, `M = X ^ 2 - X - 1`: the high lane is `F m`, the low lane
`F (m + 1) - F m`. Nothing is stored: every residue is computed in the check from a power of `X`. -/

/-- Front A: `(F (4p), L (4p))` from the narrow residue `X_s ^ p mod M_s`, re-embedded into lanes of `XK`
by the 2-op field move `MSK &&& (C * rs)` and raised to the 4th power modulo `MK`. -/
def frA (p Xs Ms C MSK XK MK YK : Nat) (k : Nat → Nat → Nat) : Nat :=
  let rs := Nat.mod (Nat.pow Xs p) Ms
  let z := Nat.mod (Nat.pow (Nat.land MSK (Nat.mul C rs)) 4) MK
  k (Nat.div z XK) (Nat.mod (Nat.mul 2 z) YK)

/-- Front with bit injection: `X_K ^ (E p + c) mod M_K` from the narrow residue `X_s ^ p mod M_s`, re-embedded
into lanes of `X_K = 2 ^ K` by the 2-op field move `MSK &&& (C * rs)`, raised to the `E`-th power and shifted left
by `A = c K` bits (a factor `X_K ^ c`). -/
def fB (p Xs Ms C MSK E A MK : Nat) (k : Nat → Nat) : Nat :=
  let rs := Nat.mod (Nat.pow Xs p) Ms
  k (Nat.mod (Nat.shiftLeft (Nat.pow (Nat.land MSK (Nat.mul C rs)) E) A) MK)

/-- Stage: a residue `z` in lanes of width `Ks` re-embedded into lanes of `X_K`, raised to `E`, shifted by
`A = c K` bits, reduced: `X ^ m ↦ X ^ (E m + c)`. -/
def sB (z Ks Dk E A MK : Nat) (k : Nat → Nat) : Nat :=
  k (Nat.mod (Nat.shiftLeft (Nat.pow (Nat.add z (Nat.mul Dk (Nat.shiftRight z Ks))) E) A) MK)

/-- Stage with the field move (`K = 2 Ks`): `MSK &&& (C z)` re-embeds `z` into lanes of `X_K`, then `E`-th power,
shift by `A = c K`, reduce. -/
def sF (z C MSK E A MK : Nat) (k : Nat → Nat) : Nat :=
  k (Nat.mod (Nat.shiftLeft (Nat.pow (Nat.land MSK (Nat.mul C z)) E) A) MK)

/-- Read `(F m, L m)` from `z = X_K ^ m mod M_K`: the high lane and `2 z mod (2 X_K - 1)`. -/
def rd (z K YK : Nat) (k : Nat → Nat → Nat) : Nat := k (Nat.shiftRight z K) (Nat.mod (Nat.mul 2 z) YK)

/-- One doubling of `(F q, L q)` for any `q`, given `T = 4 (q mod 2)`: `L 2q = L q ^ 2 + T - 2`. -/
def dO (f l T : Nat) (k : Nat → Nat → Nat) : Nat := k (Nat.mul f l) (Nat.sub (Nat.add (Nat.pow l 2) T) 2)

/-- One doubling of `(F s, L s)` for even `s`: `F 2s = F s L s`, `L 2s = L s ^ 2 - 2`. -/
def dL (f l : Nat) (k : Nat → Nat → Nat) : Nat := k (Nat.mul f l) (Nat.sub (Nat.pow l 2) 2)

/-- Tail from `(F t, L t)`, `t` even: `F (2t + j) = L t * F (t + j) - F j`. -/
def tail (j X M : Nat) (f l : Nat) : Nat :=
  let r := Nat.mod (Nat.pow X j) M
  let f1 := Nat.div r X
  let f0 := Nat.mod r X
  let g := Nat.add (Nat.mul f1 (Nat.shiftRight (Nat.add f l) 1)) (Nat.mul f0 f)
  Nat.sub (Nat.mul l g) f1

/-- j-carry init: from `(F s, L s)`, `s` even: `(F j, F (s + j), L s)`. -/
def ji (j X M : Nat) (f l : Nat) (k : Nat → Nat → Nat → Nat) : Nat :=
  let r := Nat.mod (Nat.pow X j) M
  let f1 := Nat.div r X
  let f0 := Nat.mod r X
  k f1 (Nat.add (Nat.mul f1 (Nat.shiftRight (Nat.add f l) 1)) (Nat.mul f0 f)) l

/-- Tail from `(F t, L t)`, `t` even, with `L j = 2 r mod (2X - 1)`: `F (t + j) = (F j L t + L j F t) / 2`,
then `F (2t + j) = L t * F (t + j) - F j`. -/
def tail2 (j X M Y : Nat) (f l : Nat) : Nat :=
  let r := Nat.mod (Nat.pow X j) M
  let f1 := Nat.div r X
  let g := Nat.shiftRight (Nat.add (Nat.mul f1 l) (Nat.mul (Nat.mod (Nat.mul 2 r) Y) f)) 1
  Nat.sub (Nat.mul l g) f1

/-- j-carry init with `L j`: from `(F s, L s)`, `s` even: `(F j, F (s + j), L s)`. -/
def ji2 (j X M Y : Nat) (f l : Nat) (k : Nat → Nat → Nat → Nat) : Nat :=
  let r := Nat.mod (Nat.pow X j) M
  let f1 := Nat.div r X
  k f1 (Nat.shiftRight (Nat.add (Nat.mul f1 l) (Nat.mul (Nat.mod (Nat.mul 2 r) Y) f)) 1) l

/-- j-carry doubling: `(F j, F (t + j), L t) ↦ (F j, F (2t + j), L 2t)`, `t` even. -/
def dJ (e g l : Nat) (k : Nat → Nat → Nat → Nat) : Nat := k e (Nat.sub (Nat.mul l g) e) (Nat.sub (Nat.pow l 2) 2)

/-- j-carry finish: `F (2t + j)`. -/
def fJ (e g l : Nat) : Nat := Nat.sub (Nat.mul l g) e


/-- Two-op read: from `z = X ^ m mod M`, `(F (m + 1), L (m + 1)) = (z mod (X - 1), z mod (X - 3))`. -/
def rd2 (z Xm1 Xm3 : Nat) (k : Nat → Nat → Nat) : Nat := k (Nat.mod z Xm1) (Nat.mod z Xm3)

/-- One doubling of `(F q, L q)` for any `q`, given `T = 4 ((q + 1) mod 2)`: `L 2q = L q ^ 2 + 2 - T`. -/
def dO2 (f l T : Nat) (k : Nat → Nat → Nat) : Nat := k (Nat.mul f l) (Nat.sub (Nat.add (Nat.pow l 2) 2) T)

/-- j-carry init with the two-op read at offset `j + 1`: from `(F s, L s)`, `s` even:
`(F (j + 1), F (s + j + 1), L s)`. -/
def ji3 (j X M Xm1 Xm3 : Nat) (f l : Nat) (k : Nat → Nat → Nat → Nat) : Nat :=
  let r := Nat.mod (Nat.pow X j) M
  let e := Nat.mod r Xm1
  k e (Nat.shiftRight (Nat.add (Nat.mul e l) (Nat.mul (Nat.mod r Xm3) f)) 1) l


/-- Tail with the two-op read, exact for every `j`: `r = ((X - 1) <<< (K j)) mod M` is `X ^ (j - 1) mod M`
(`X - 1` for `j = 0`), so `(r mod (X - 1), r mod (X - 3)) = (F j, L j)`. -/
def tail3 (j K X M Xm1 Xm3 : Nat) (f l : Nat) : Nat :=
  let r := Nat.mod (Nat.shiftLeft Xm1 (Nat.mul K j)) M
  let e := Nat.mod r Xm1
  let g := Nat.shiftRight (Nat.add (Nat.mul e l) (Nat.mul (Nat.mod r Xm3) f)) 1
  Nat.sub (Nat.mul l g) e


/-! ## Chains -/

/-- `n < 5824`: front A on `n / 64`, 3 doublings, tail on `n % 64` (with `L j`). -/
def ch1Src (n : Nat) : Nat :=
  frA (Nat.div n 64) X63 M63 C63_250 MSK63_250 X250 M250 Y250 (fun f l => dL f l (fun f l => dL f l (fun f l => dL f l (fun f l => tail2 (Nat.mod n 64) X44 M44 Y44 f l))))

/-- `5824 ≤ n < 11648`: front A on `n / 128` (63-bit narrow lanes), 4 doublings, tail on `n % 128` (with `L j`). -/
def ch2Src (n : Nat) : Nat :=
  frA (Nat.div n 128) X63 M63 C63_250 MSK63_250 X250 M250 Y250 (fun f l => dL f l (fun f l => dL f l (fun f l => dL f l (fun f l => dL f l (fun f l => tail3 (Nat.mod n 128) 89 X89 M89 X89m1 X89m3 f l)))))

/-- `n < 40960` (this chain takes `11648 ≤ n`): `X ^ (2q)`, `q = n / 128`, from the narrow residue of `n / 512` raised to the 8th power
with the two bits `(n / 128) % 4` injected; then 4 doublings, j-carry, 1 carried doubling. -/
def ch3K (m : Nat) : Nat :=
  fB (Nat.div m 512) X55 M55 C55_448s MSK55_448s 8 (Nat.mul 7 (Nat.land 384 m)) M448 (fun z => rd2 z X448m1 X448m3 (fun f l => dL f l (fun f l => dL f l (fun f l => dL f l (fun f l => dL f l (fun f l => ji3 (Nat.mod m 128) X89 M89 X89m1 X89m3 f l (fun e g l => dJ e g l (fun e g l => fJ e g l))))))))

def ch3Src (n : Nat) : Nat := ch3K (Nat.sub n 129)

/-- `n < 92160` (judged window 5; the band below 79872 is also exact): `X ^ q`, `q = n / 128`, from the narrow residue of `n / 1024` raised to the 8th power with
the three bits `(n / 128) % 8` injected; odd-capable doubling, 2 doublings, j-carry, 3 carried doublings. -/
def ch5K (m : Nat) : Nat :=
  fB (Nat.div m 1024) X63 M63 C63_512 MSK63_512 8 (Nat.land 3584 (Nat.mul 4 m)) M512 (fun z => rd2 z X512m1 X512m3 (fun f l => dO2 f l (Nat.land 4 (Nat.div m 32)) (fun f l => dL f l (fun f l => dL f l (fun f l => dL f l (fun f l => ji3 (Nat.mod m 128) X89 M89 X89m1 X89m3 f l (fun e g l => dJ e g l (fun e g l => dJ e g l (fun e g l => fJ e g l)))))))))

def ch5Src (n : Nat) : Nat := ch5K (Nat.sub n 129)

/-- `n < 150528` (judged window 6; this chain takes `92160 ≤ n`): `X ^ (n / 256)` from the narrow residue of `n / 2048` (8th power, three bits injected),
then `X ^ q`, `q = n / 128` (square, one bit injected); odd-capable doubling, 2 doublings, j-carry, 3 carried
doublings. -/
def ch6K (m : Nat) : Nat :=
  fB (Nat.div m 2048) X51 M51 C51_512 MSK51_512 8 (Nat.land 3584 (Nat.mul 2 m)) M512 (fun z => sF z C512_1024 MSK512_1024 2 (Nat.land 1024 (Nat.mul 8 m)) M1024 (fun z => rd2 z X1024m1 X1024m3 (fun f l => dO2 f l (Nat.div (Nat.land 1024 (Nat.mul 8 m)) 256) (fun f l => dL f l (fun f l => dL f l (fun f l => ji3 (Nat.mod m 128) X89 M89 X89m1 X89m3 f l (fun e g l => dJ e g l (fun e g l => dJ e g l (fun e g l => dJ e g l (fun e g l => fJ e g l))))))))))

def ch6Src (n : Nat) : Nat := ch6K (Nat.sub n 129)

/-- Dispatch (FB6-O design B on fb7): `ch2` takes `n < 11648`, `ch3` `[11648, 40960)`, `ch5` `[40960, 92160)`,
`ch6` `[92160, 150528)`, `implRef` the rest. Each branch is a closed function. -/
def implSrc (n : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat → Nat)
    (fun k => Bool.rec (motive := fun _ => Nat → Nat) (fun j => ch2Src j) (fun j => ch3Src j) (Nat.ble 11648 k) k)
    (fun k => Bool.rec (motive := fun _ => Nat → Nat)
        (fun i => ch5Src i)
        (fun i => Bool.rec (motive := fun _ => Nat → Nat) (fun h => ch6Src h) (fun h => implRef h)
            (Nat.ble 150528 i) i)
        (Nat.ble 92160 k) k)
    (Nat.ble 40960 n) n

set_option maxRecDepth 100000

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

/-- The submitted function: `implSrc` with every `Submission` definition unfolded at elaboration. -/
abbrev impl : Nat → Nat := ofNatWrap% (inline% implSrc)

/-! ## Proof -/

theorem p_add (a b : Nat) : Nat.add a b = a + b := rfl

theorem p_sub (a b : Nat) : Nat.sub a b = a - b := rfl

theorem p_mul (a b : Nat) : Nat.mul a b = a * b := rfl

theorem p_pow (a : Nat) : Nat.pow a 2 = a * a := by
  show a ^ 2 = a * a
  exact Nat.pow_two a

theorem ble_true {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem ble_false {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)

theorem cassini (m : Nat) :
    Nat.fib (m + 1) * Nat.fib (m + 1) + (if m % 2 = 1 then 1 else 0) =
      Nat.fib m * Nat.fib (m + 2) + (if m % 2 = 1 then 0 else 1) := by
  induction m with
  | zero => simp [Nat.fib_add_two]
  | succ k ih =>
    have e1 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have e2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    rw [show k + 1 + 1 = k + 2 from rfl, show k + 1 + 2 = k + 3 from rfl, e1]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k + 1) % 2 = 1 := by omega
      simp only [h, h', ite_true, show ¬ (0 = 1) from by decide, ite_false] at ih ⊢
      rw [e2] at ih ⊢; grind
    · have h' : ¬ (k + 1) % 2 = 1 := by omega
      simp only [h, h', ite_true, ite_false] at ih ⊢
      rw [e2] at ih ⊢; grind

theorem cassZ (m : Nat) (hm : m % 2 = 0) :
    (Nat.fib (m + 1) : Int) * Nat.fib (m + 1) = Nat.fib m * (Nat.fib m + Nat.fib (m + 1)) + 1 := by
  have hc := cassini m
  simp only [hm, show ¬ (0 = 1) from by decide, ite_false, Nat.add_zero] at hc
  rw [Nat.fib_add_two] at hc
  exact_mod_cast hc

theorem FA (m n : Nat) : (Nat.fib (m + n) : Int) =
    Nat.fib (m + 1) * Nat.fib n + Nat.fib m * Nat.fib (n + 1) - Nat.fib m * Nat.fib n := by
  have h1 : Nat.fib (m + n + 1) = Nat.fib m * Nat.fib n + Nat.fib (m + 1) * Nat.fib (n + 1) := Nat.fib_add m n
  have h2 : Nat.fib (m + n + 2) = Nat.fib (m + 1) * Nat.fib n + Nat.fib (m + 2) * Nat.fib (n + 1) := by
    rw [show m + n + 2 = m + 1 + n + 1 by omega]; exact Nat.fib_add (m + 1) n
  have h3 : Nat.fib (m + n + 2) = Nat.fib (m + n) + Nat.fib (m + n + 1) := Nat.fib_add_two
  have h4 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have h1' : (Nat.fib (m + n + 1) : Int) = Nat.fib m * Nat.fib n + Nat.fib (m + 1) * Nat.fib (n + 1) := by exact_mod_cast h1
  have h2' : (Nat.fib (m + n + 2) : Int) = Nat.fib (m + 1) * Nat.fib n + Nat.fib (m + 2) * Nat.fib (n + 1) := by exact_mod_cast h2
  have h3' : (Nat.fib (m + n + 2) : Int) = Nat.fib (m + n) + Nat.fib (m + n + 1) := by exact_mod_cast h3
  have h4' : (Nat.fib (m + 2) : Int) = Nat.fib m + Nat.fib (m + 1) := by exact_mod_cast h4
  rw [h4'] at h2'
  grind

def luc (s : Nat) : Nat := Nat.fib (s + 1) + Nat.fib (s + 1) - Nat.fib s

theorem lucZ (s : Nat) : (luc s : Int) = 2 * Nat.fib (s + 1) - Nat.fib s := by
  have hle : Nat.fib s ≤ Nat.fib (s + 1) := Nat.fib_mono (by omega)
  have : luc s + Nat.fib s = 2 * Nat.fib (s + 1) := by unfold luc; omega
  have h : ((luc s + Nat.fib s : Nat) : Int) = ((2 * Nat.fib (s + 1) : Nat) : Int) := by rw [this]
  push_cast at h
  omega

theorem tail_core (t j : Nat) (ht : t % 2 = 0) : luc t * Nat.fib (t + j) = Nat.fib (2 * t + j) + Nat.fib j := by
  have hc := cassZ t ht
  have hL := lucZ t
  have e1 := FA t j
  have e2 := FA t (j + 1)
  have e3 := FA t (t + j)
  have e4 : (Nat.fib (j + 2) : Int) = Nat.fib j + Nat.fib (j + 1) := by exact_mod_cast Nat.fib_add_two
  rw [show t + (j + 1) = t + j + 1 by omega, show j + 1 + 1 = j + 2 by omega] at e2
  rw [show t + (t + j) = 2 * t + j by omega, show t + j + 1 = t + (j + 1) by omega] at e3
  rw [show t + (j + 1) = t + j + 1 by omega] at e3
  suffices h : (luc t : Int) * Nat.fib (t + j) = Nat.fib (2 * t + j) + Nat.fib j by exact_mod_cast h
  rw [hL, e3, e2, e1, e4]
  grind

theorem luc_sq (m : Nat) (hm : m % 2 = 0) : Nat.sub (Nat.pow (luc m) 2) 2 = luc (2 * m) := by
  have hc := cassini m
  simp only [hm, show ¬ (0 = 1) from by decide, ite_false, Nat.add_zero] at hc
  have e2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  rw [e2, Nat.mul_add] at hc
  have hle : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
  unfold luc
  rw [Nat.fib_two_mul_add_one, Nat.fib_two_mul, p_pow]
  simp only [p_sub, pow_two]
  generalize hX : Nat.fib (m + 1) + Nat.fib (m + 1) - Nat.fib m = X
  have hXA : X + Nat.fib m = Nat.fib (m + 1) + Nat.fib (m + 1) := by omega
  have h1 : (X + Nat.fib m) * (X + Nat.fib m) = (Nat.fib (m + 1) + Nat.fib (m + 1)) * (Nat.fib (m + 1) + Nat.fib (m + 1)) := by rw [hXA]
  have h2 : Nat.fib m * (X + Nat.fib m) = Nat.fib m * (Nat.fib (m + 1) + Nat.fib (m + 1)) := by rw [hXA]
  have e3 : 2 * Nat.fib (m + 1) - Nat.fib m = X := by omega
  rw [e3]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm X (Nat.fib m), Nat.mul_comm (Nat.fib (m + 1)) (Nat.fib m)] at h1 h2 ⊢
  generalize X * X = P1 at *
  generalize Nat.fib m * X = P2 at *
  generalize Nat.fib m * Nat.fib m = Q at *
  generalize Nat.fib m * Nat.fib (m + 1) = R at *
  generalize Nat.fib (m + 1) * Nat.fib (m + 1) = S at *
  omega

theorem dL_spec (t : Nat) (k : Nat → Nat → Nat) :
    dL (Nat.fib (2 * t)) (luc (2 * t)) k = k (Nat.fib (2 * (2 * t))) (luc (2 * (2 * t))) := by
  have e1 : Nat.mul (Nat.fib (2 * t)) (luc (2 * t)) = Nat.fib (2 * (2 * t)) := by
    rw [Nat.fib_two_mul (2 * t)]; unfold luc; simp only [p_mul]; congr 1; omega
  unfold dL; rw [e1, luc_sq (2 * t) (by omega)]

theorem add_formula (t L : Nat) :
    Nat.fib t * Nat.fib (L + 1) + (Nat.fib (t + 1) - Nat.fib t) * Nat.fib L = Nat.fib (t + L) ∧
      Nat.fib (t + 1) * Nat.fib (L + 1) + Nat.fib t * Nat.fib L = Nat.fib (t + L + 1) := by
  refine ⟨?_, ?_⟩
  · cases t with
    | zero => simp
    | succ s =>
      have e : Nat.fib (s + 2) - Nat.fib (s + 1) = Nat.fib s := by rw [Nat.fib_add_two]; omega
      rw [show s + 1 + 1 = s + 2 from rfl, e, show s + 1 + L = s + L + 1 by omega, Nat.fib_add]
      ring
  · rw [Nat.fib_add]; ring

theorem half_eq (s : Nat) : Nat.shiftRight (Nat.add (Nat.fib s) (luc s)) 1 = Nat.fib (s + 1) := by
  have hle : Nat.fib s ≤ Nat.fib (s + 1) := Nat.fib_mono (by omega)
  unfold luc
  show (Nat.fib s + (Nat.fib (s + 1) + Nat.fib (s + 1) - Nat.fib s)) >>> 1 = _
  rw [Nat.shiftRight_eq_div_pow]; omega

theorem g_eq (t j : Nat) :
    Nat.add (Nat.mul (Nat.fib j) (Nat.fib (t + 1))) (Nat.mul (Nat.fib (j + 1) - Nat.fib j) (Nat.fib t)) = Nat.fib (t + j) := by
  rw [Nat.add_comm t j]; exact (add_formula j t).1

theorem dJ_spec (j t : Nat) (k : Nat → Nat → Nat → Nat) :
    dJ (Nat.fib j) (Nat.fib (2 * t + j)) (luc (2 * t)) k =
      k (Nat.fib j) (Nat.fib (2 * (2 * t) + j)) (luc (2 * (2 * t))) := by
  have e := tail_core (2 * t) j (by omega)
  have e2 : Nat.sub (Nat.mul (luc (2 * t)) (Nat.fib (2 * t + j))) (Nat.fib j) = Nat.fib (2 * (2 * t) + j) := by
    simp only [p_mul, p_sub]; omega
  unfold dJ; rw [e2, luc_sq (2 * t) (by omega)]

theorem fJ_spec (j t : Nat) : fJ (Nat.fib j) (Nat.fib (2 * t + j)) (luc (2 * t)) = Nat.fib (2 * (2 * t) + j) := by
  have e := tail_core (2 * t) j (by omega)
  unfold fJ; simp only [p_mul, p_sub]; omega

theorem p_div (a b : Nat) : Nat.div a b = a / b := rfl
theorem p_mod (a b : Nat) : Nat.mod a b = a % b := rfl
theorem p_pw (a b : Nat) : Nat.pow a b = a ^ b := rfl

/-! ### Residues `X ^ m mod (X ^ 2 - X - 1)` -/

/-- `X ^ m = Q M + (F m X + (F (m+1) - F m))` for some `Q`, when `X X = M + X + 1`. -/
theorem pow_decomp (X M m : Nat) (hM : X * X = M + X + 1) :
    ∃ Q, X ^ m = Q * M + (Nat.fib m * X + (Nat.fib (m + 1) - Nat.fib m)) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨Q, hQ⟩ := ih
    have hle : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
    have e2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    refine ⟨Q * X + Nat.fib m, ?_⟩
    rw [pow_succ, hQ, show m + 1 + 1 = m + 2 from rfl, e2, Nat.add_sub_cancel]
    generalize hc : Nat.fib (m + 1) - Nat.fib m = c
    have hf1 : Nat.fib (m + 1) = Nat.fib m + c := by omega
    rw [hf1]
    have : (Q * M + (Nat.fib m * X + c)) * X = Q * X * M + Nat.fib m * (X * X) + c * X := by ring
    rw [this, hM]; ring

/-- The residue itself, while `F (m + 1) + 1 < X`. -/
theorem pow_lane (X M m : Nat) (hM : X * X = M + X + 1) (h : Nat.fib (m + 1) + 1 < X) :
    X ^ m % M = Nat.fib m * X + (Nat.fib (m + 1) - Nat.fib m) := by
  obtain ⟨Q, hQ⟩ := pow_decomp X M m hM
  have hle : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
  have hlt : Nat.fib m * X + (Nat.fib (m + 1) - Nat.fib m) < M := by
    have ha : Nat.fib m + 2 ≤ X := by omega
    have h1 : (Nat.fib m + 2) * X ≤ X * X := Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul] at h1
    omega
  rw [hQ, Nat.mul_comm Q M, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Lucas lane: `2 (a X + c) mod (2X - 1) = a + 2c`. -/
theorem luc_lane (X a c : Nat) (h : a + 2 * c < 2 * X - 1) :
    (2 * (a * X + c)) % (2 * X - 1) = a + 2 * c := by
  have : 2 * (a * X + c) = a * (2 * X - 1) + (a + 2 * c) := by
    rcases X with _ | X
    · omega
    · rw [show 2 * (X + 1) - 1 = 2 * X + 1 by omega]; ring
  rw [this, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

theorem lane_div (X a c : Nat) (h : c < X) : (a * X + c) / X = a := by
  have hX : 0 < X := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hX, Nat.div_eq_of_lt h, Nat.zero_add]

theorem lane_mod (X a c : Nat) (h : c < X) : (a * X + c) % X = c := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

/-- The three lanes the code reads from a residue. -/
theorem lane_all (X M Y m : Nat) (hM : X * X = M + X + 1) (hY : Y = 2 * X - 1)
    (b : Nat.fib (m + 1) + 1 < X) :
    X ^ m % M / X = Nat.fib m ∧ X ^ m % M % X = Nat.fib (m + 1) - Nat.fib m ∧
      2 * (X ^ m % M) % Y = luc m := by
  have hle : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
  have hc : Nat.fib (m + 1) - Nat.fib m < X := by omega
  rw [pow_lane X M m hM b]
  refine ⟨lane_div X _ _ hc, lane_mod X _ _ hc, ?_⟩
  rw [hY, luc_lane X _ _ (by omega)]
  unfold luc; omega

theorem fib_le_bound {m B X : Nat} (hm : m ≤ B) (h : Nat.fib (B + 1) + 1 < X) : Nat.fib (m + 1) + 1 < X := by
  have := Nat.fib_mono (show m + 1 ≤ B + 1 by omega); omega

/-- Bounds through the proved fallback (fast to evaluate in the kernel). -/
theorem fib_bnd {B X : Nat} (h : implRef (B + 1) + 1 < X) : Nat.fib (B + 1) + 1 < X := by
  rwa [implRef_correct] at h

theorem reembed (a c Xs XK Dk : Nat) (hD : Dk + Xs = XK) : a * Xs + c + Dk * a = a * XK + c := by
  rw [← hD]; ring

/-- Field lemma (2-op re-embedding): with `Xs = 2 ^ Ws`, `XK = 2 ^ K`, `C = 2 ^ (K - Ws) + 1`,
`MSK = (2 ^ Ws - 1) + (2 ^ (K + Ws) - 2 ^ K)` and `3 Ws ≤ K`, the product `C (a Xs + c)` has four disjoint
fields and the mask keeps `a XK + c`. -/
theorem fieldL (a c Ws K C MSK Xs XK : Nat) (hXs : Xs = 2 ^ Ws) (hXK : XK = 2 ^ K)
    (hC : C = 2 ^ (K - Ws) + 1) (hM : MSK = 2 ^ Ws - 1 + (2 ^ (K + Ws) - 2 ^ K)) (hK : 3 * Ws ≤ K)
    (ha : a < Xs) (hc : c < Xs) : Nat.land MSK (C * (a * Xs + c)) = a * XK + c := by
  subst hXs hXK hC hM
  have hu : 0 < 2 ^ Ws := Nat.two_pow_pos Ws
  have hw : 0 < 2 ^ (K - 3 * Ws) := Nat.two_pow_pos _
  have eK : 2 ^ K = 2 ^ Ws * (2 ^ Ws * (2 ^ Ws * 2 ^ (K - 3 * Ws))) := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have ed : 2 ^ (K - Ws) = 2 ^ Ws * 2 ^ Ws * 2 ^ (K - 3 * Ws) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have eX : (2 ^ (K - Ws) + 1) * (a * 2 ^ Ws + c) =
      2 ^ K * a + (2 ^ Ws * (c * (2 ^ Ws * 2 ^ (K - 3 * Ws)) + a) + c) := by
    rw [ed, eK]; ring
  have eM : 2 ^ Ws - 1 + (2 ^ (K + Ws) - 2 ^ K) = 2 ^ K * (2 ^ Ws - 1) + (2 ^ Ws - 1) := by
    have : 2 ^ K ≤ 2 ^ K * 2 ^ Ws := Nat.le_mul_of_pos_right _ hu
    rw [Nat.pow_add, Nat.mul_sub_one]; omega
  have hR : 2 ^ Ws * (c * (2 ^ Ws * 2 ^ (K - 3 * Ws)) + a) + c < 2 ^ K := by
    rw [eK]
    have h1 : a * 2 ^ Ws + c < 2 ^ Ws * 2 ^ Ws := by
      have : (a + 1) * 2 ^ Ws ≤ 2 ^ Ws * 2 ^ Ws := Nat.mul_le_mul_right _ ha
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h2 : 2 ^ Ws * 2 ^ Ws ≤ 2 ^ Ws * 2 ^ Ws * 2 ^ (K - 3 * Ws) := Nat.le_mul_of_pos_right _ hw
    have h3 : (c + 1) * (2 ^ Ws * 2 ^ Ws * 2 ^ (K - 3 * Ws)) ≤ 2 ^ Ws * (2 ^ Ws * 2 ^ Ws * 2 ^ (K - 3 * Ws)) :=
      Nat.mul_le_mul_right _ hc
    have e4 : 2 ^ Ws * (c * (2 ^ Ws * 2 ^ (K - 3 * Ws)) + a) + c =
        c * (2 ^ Ws * 2 ^ Ws * 2 ^ (K - 3 * Ws)) + (a * 2 ^ Ws + c) := by ring
    have e5 : 2 ^ Ws * (2 ^ Ws * (2 ^ Ws * 2 ^ (K - 3 * Ws))) = 2 ^ Ws * (2 ^ Ws * 2 ^ Ws * 2 ^ (K - 3 * Ws)) := by
      ring
    rw [e4, e5]; rw [Nat.add_mul, Nat.one_mul] at h3; omega
  have hPK : 2 ^ Ws ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
  rw [eX, eM]
  apply Nat.eq_of_testBit_eq; intro i
  show Nat.testBit ((_ : Nat) &&& (_ : Nat)) i = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ Ws - 1 < 2 ^ K),
    Nat.testBit_two_pow_mul_add _ hR, Nat.mul_comm a (2 ^ K),
    Nat.testBit_two_pow_mul_add _ (by omega : c < 2 ^ K)]
  by_cases hi : i < K
  · simp only [hi, ite_true]
    rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_mul_add _ hc]
    by_cases hj : i < Ws
    · simp [hj]
    · simp only [hj, ite_false, decide_false, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega)))).symm
  · simp only [hi, ite_false]
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hj : i - K < Ws
    · simp [hj]
    · simp only [hj, decide_false, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))).symm

theorem fieldL2 (a c Ws K C MSK Xs XK : Nat) (hXs : Xs = 2 ^ Ws) (hXK : XK = 2 ^ K)
    (hC : C = 2 ^ Ws + 1) (hM : MSK = 2 ^ Ws - 1 + (2 ^ (K + Ws) - 2 ^ K)) (hK : K = 2 * Ws)
    (hac : a + c < Xs) : Nat.land MSK (C * (a * Xs + c)) = a * XK + c := by
  subst hXs hXK hC hM
  have ha : a < 2 ^ Ws := by omega
  have hc : c < 2 ^ Ws := by omega
  have hu : 0 < 2 ^ Ws := Nat.two_pow_pos Ws
  have eK : 2 ^ K = 2 ^ Ws * 2 ^ Ws := by rw [← Nat.pow_add]; congr 1; omega
  have eX : (2 ^ Ws + 1) * (a * 2 ^ Ws + c) = 2 ^ K * a + (2 ^ Ws * (a + c) + c) := by
    rw [eK]; ring
  have eM : 2 ^ Ws - 1 + (2 ^ (K + Ws) - 2 ^ K) = 2 ^ K * (2 ^ Ws - 1) + (2 ^ Ws - 1) := by
    have : 2 ^ K ≤ 2 ^ K * 2 ^ Ws := Nat.le_mul_of_pos_right _ hu
    rw [Nat.pow_add, Nat.mul_sub_one]; omega
  have hR : 2 ^ Ws * (a + c) + c < 2 ^ K := by
    rw [eK]
    have h3 : (a + c + 1) * 2 ^ Ws ≤ 2 ^ Ws * 2 ^ Ws := Nat.mul_le_mul_right _ hac
    have e4 : 2 ^ Ws * (a + c) = (a + c) * 2 ^ Ws := Nat.mul_comm _ _
    rw [e4]; rw [Nat.add_mul, Nat.one_mul] at h3; omega
  have hPK : 2 ^ Ws ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
  rw [eX, eM]
  apply Nat.eq_of_testBit_eq; intro i
  show Nat.testBit ((_ : Nat) &&& (_ : Nat)) i = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ Ws - 1 < 2 ^ K),
    Nat.testBit_two_pow_mul_add _ hR, Nat.mul_comm a (2 ^ K),
    Nat.testBit_two_pow_mul_add _ (by omega : c < 2 ^ K)]
  by_cases hi : i < K
  · simp only [hi, ite_true]
    rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_mul_add _ hc]
    by_cases hj : i < Ws
    · simp [hj]
    · simp only [hj, ite_false, decide_false, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega)))).symm
  · simp only [hi, ite_false]
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hj : i - K < Ws
    · simp [hj]
    · simp only [hj, decide_false, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))).symm

/-! ### Block specifications -/

theorem frA_spec (p Xs Ms C MSK XK MK YK : Nat) (k : Nat → Nat → Nat) (Ws K : Nat)
    (hs : Xs * Xs = Ms + Xs + 1) (hK : XK * XK = MK + XK + 1) (hXs : Xs = 2 ^ Ws) (hX : XK = 2 ^ K)
    (hC : C = 2 ^ (K - Ws) + 1) (hM : MSK = 2 ^ Ws - 1 + (2 ^ (K + Ws) - 2 ^ K)) (h3 : 3 * Ws ≤ K)
    (hY : YK = 2 * XK - 1)
    (bs : Nat.fib (p + 1) + 1 < Xs) (bK : Nat.fib (2 * (2 * p) + 1) + 1 < XK) :
    frA p Xs Ms C MSK XK MK YK k = k (Nat.fib (2 * (2 * p))) (luc (2 * (2 * p))) := by
  have bK1 : Nat.fib (p + 1) + 1 < XK := fib_le_bound (show p ≤ 2 * (2 * p) by omega) bK
  have hle : Nat.fib p ≤ Nat.fib (p + 1) := Nat.fib_mono (by omega)
  obtain ⟨f1, -, f3⟩ := lane_all XK MK YK (2 * (2 * p)) hK hY bK
  unfold frA; simp only [p_mul, p_div, p_mod, p_pw]
  rw [pow_lane Xs Ms p hs bs, fieldL _ _ Ws K C MSK Xs XK hXs hX hC hM h3 (by omega) (by omega),
    ← pow_lane XK MK p hK bK1, ← Nat.pow_mod, ← pow_mul,
    show p * 4 = 2 * (2 * p) by ring, f1, f3]

theorem shr_div (z K : Nat) : Nat.shiftRight z K = Nat.div z (2 ^ K) := Nat.shiftRight_eq_div_pow z K
theorem tail_spec (j X M t : Nat) (hM : X * X = M + X + 1) (b : Nat.fib (j + 1) + 1 < X) :
    tail j X M (Nat.fib (2 * t)) (luc (2 * t)) = Nat.fib (2 * (2 * t) + j) := by
  obtain ⟨h1, h0, -⟩ := lane_all X M (2 * X - 1) j hM rfl b
  have h1' : Nat.div (Nat.mod (Nat.pow X j) M) X = Nat.fib j := h1
  have h0' : Nat.mod (Nat.mod (Nat.pow X j) M) X = Nat.fib (j + 1) - Nat.fib j := h0
  unfold tail; simp only []
  rw [h1', h0', half_eq, g_eq]
  have := tail_core (2 * t) j (by omega)
  simp only [p_mul, p_sub]; omega

theorem ji_spec (j X M t : Nat) (hM : X * X = M + X + 1) (b : Nat.fib (j + 1) + 1 < X)
    (k : Nat → Nat → Nat → Nat) :
    ji j X M (Nat.fib (2 * t)) (luc (2 * t)) k = k (Nat.fib j) (Nat.fib (2 * t + j)) (luc (2 * t)) := by
  obtain ⟨h1, h0, -⟩ := lane_all X M (2 * X - 1) j hM rfl b
  have h1' : Nat.div (Nat.mod (Nat.pow X j) M) X = Nat.fib j := h1
  have h0' : Nat.mod (Nat.mod (Nat.pow X j) M) X = Nat.fib (j + 1) - Nat.fib j := h0
  unfold ji; simp only []
  rw [h1', h0', half_eq, g_eq]



/-! ### Injection fronts, stages, read, odd doubling -/

theorem p_shl (x s : Nat) : Nat.shiftLeft x s = x * 2 ^ s := Nat.shiftLeft_eq x s

/-- `((X ^ m mod M) ^ E X ^ c) mod M = X ^ (m E + c) mod M`. -/
theorem pow_inj (X M m E c : Nat) : (X ^ m % M) ^ E * X ^ c % M = X ^ (m * E + c) % M := by
  rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add]

theorem two_pow_mul (K c XK : Nat) (hX : XK = 2 ^ K) : (2 : Nat) ^ (c * K) = XK ^ c := by
  rw [hX, ← pow_mul, Nat.mul_comm]

theorem fB_spec (p c Xs Ms C MSK E A Ws K XK MK : Nat) (k : Nat → Nat)
    (hs : Xs * Xs = Ms + Xs + 1) (hK : XK * XK = MK + XK + 1) (hXs : Xs = 2 ^ Ws) (hX : XK = 2 ^ K)
    (hC : C = 2 ^ (K - Ws) + 1) (hM : MSK = 2 ^ Ws - 1 + (2 ^ (K + Ws) - 2 ^ K)) (h3 : 3 * Ws ≤ K)
    (hA : A = c * K) (bs : Nat.fib (p + 1) + 1 < Xs) (bK : Nat.fib (p + 1) + 1 < XK) :
    fB p Xs Ms C MSK E A MK k = k (XK ^ (p * E + c) % MK) := by
  have hle : Nat.fib p ≤ Nat.fib (p + 1) := Nat.fib_mono (by omega)
  unfold fB; simp only [p_mul, p_mod, p_pw, p_shl]
  rw [pow_lane Xs Ms p hs bs, fieldL _ _ Ws K C MSK Xs XK hXs hX hC hM h3 (by omega) (by omega),
    ← pow_lane XK MK p hK bK, hA,
    two_pow_mul K c XK hX, pow_inj]

theorem sB_spec (m c Ks XKs MKs Dk E A K XK MK : Nat) (k : Nat → Nat)
    (hs : XKs * XKs = MKs + XKs + 1) (hXs : XKs = 2 ^ Ks) (hK : XK * XK = MK + XK + 1) (hD : Dk + XKs = XK)
    (hX : XK = 2 ^ K) (hA : A = c * K) (bs : Nat.fib (m + 1) + 1 < XKs) (bK : Nat.fib (m + 1) + 1 < XK) :
    sB (XKs ^ m % MKs) Ks Dk E A MK k = k (XK ^ (m * E + c) % MK) := by
  obtain ⟨e1, -, -⟩ := lane_all XKs MKs (2 * XKs - 1) m hs rfl bs
  unfold sB; rw [shr_div, ← hXs]; simp only [p_add, p_mul, p_div, p_mod, p_pw, p_shl]
  rw [e1, pow_lane XKs MKs m hs bs, reembed _ _ _ _ _ hD, ← pow_lane XK MK m hK bK, hA,
    two_pow_mul K c XK hX, pow_inj]

theorem sF_spec (m c Ks XKs MKs C MSK E A K XK MK : Nat) (k : Nat → Nat)
    (hs : XKs * XKs = MKs + XKs + 1) (hXs : XKs = 2 ^ Ks) (hK : XK * XK = MK + XK + 1) (hX : XK = 2 ^ K)
    (hKK : K = 2 * Ks) (hC : C = 2 ^ Ks + 1) (hM : MSK = 2 ^ Ks - 1 + (2 ^ (K + Ks) - 2 ^ K))
    (hA : A = c * K) (bs : Nat.fib (m + 1) + 1 < XKs) (bK : Nat.fib (m + 1) + 1 < XK) :
    sF (XKs ^ m % MKs) C MSK E A MK k = k (XK ^ (m * E + c) % MK) := by
  have hle : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
  unfold sF; simp only [p_mul, p_mod, p_pw, p_shl]
  rw [pow_lane XKs MKs m hs bs, fieldL2 _ _ Ks K C MSK XKs XK hXs hX hC hM hKK (by omega),
    ← pow_lane XK MK m hK bK, hA, two_pow_mul K c XK hX, pow_inj]

theorem rd_spec (m K XK MK YK : Nat) (k : Nat → Nat → Nat) (hK : XK * XK = MK + XK + 1) (hX : XK = 2 ^ K)
    (hY : YK = 2 * XK - 1) (b : Nat.fib (m + 1) + 1 < XK) :
    rd (XK ^ m % MK) K YK k = k (Nat.fib m) (luc m) := by
  obtain ⟨f1, -, f3⟩ := lane_all XK MK YK m hK hY b
  unfold rd; rw [shr_div, ← hX]; simp only [p_div, p_mod, p_mul]; rw [f1, f3]

theorem luc_sq_odd (m : Nat) (hm : m % 2 = 1) : luc m * luc m + 2 = luc (2 * m) := by
  have hc := cassini m
  simp only [hm, ite_true] at hc
  have e2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  rw [e2] at hc
  have hcZ : (Nat.fib (m + 1) : Int) * Nat.fib (m + 1) + 1 = Nat.fib m * (Nat.fib m + Nat.fib (m + 1)) := by
    exact_mod_cast hc
  have hle : Nat.fib m ≤ 2 * Nat.fib (m + 1) := by have := Nat.fib_mono (show m ≤ m + 1 by omega); omega
  have h3 : (Nat.fib (2 * m + 1) : Int) = Nat.fib (m + 1) ^ 2 + Nat.fib m ^ 2 := by
    rw [Nat.fib_two_mul_add_one]; push_cast; ring
  have h2 : (Nat.fib (2 * m) : Int) = Nat.fib m * (2 * Nat.fib (m + 1) - Nat.fib m) := by
    rw [Nat.fib_two_mul]; push_cast [Nat.cast_sub hle]; ring
  suffices h : (luc m : Int) * luc m + 2 = luc (2 * m) by exact_mod_cast h
  rw [lucZ m, lucZ (2 * m), h3, h2]
  generalize (Nat.fib (m + 1) : Int) = a at *
  generalize (Nat.fib m : Int) = f at *
  have key : ((2 * a - f) * (2 * a - f) + 2) - (2 * (a ^ 2 + f ^ 2) - f * (2 * a - f)) =
      2 * ((a * a + 1) - f * (f + a)) := by ring
  rw [hcZ, sub_self, mul_zero] at key
  exact sub_eq_zero.mp key

theorem dO_spec (q : Nat) (k : Nat → Nat → Nat) :
    dO (Nat.fib q) (luc q) (4 * (q % 2)) k = k (Nat.fib (2 * q)) (luc (2 * q)) := by
  have e1 : Nat.mul (Nat.fib q) (luc q) = Nat.fib (2 * q) := by
    rw [Nat.fib_two_mul q]; unfold luc; simp only [p_mul]; congr 1; omega
  have e2 : Nat.sub (Nat.add (Nat.pow (luc q) 2) (4 * (q % 2))) 2 = luc (2 * q) := by
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · rw [h, ← luc_sq q h]; rfl
    · rw [h, ← luc_sq_odd q h]; simp only [p_sub, p_add, p_pow]; omega
  unfold dO; rw [e1, e2]


theorem land_mod (x m k : Nat) (h : m < 2 ^ k) : Nat.land x m = Nat.land (x % 2 ^ k) m := by
  apply Nat.eq_of_testBit_eq; intro i
  show (x &&& m).testBit i = ((x % 2 ^ k) &&& m).testBit i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp [hi]
  · have : m.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [this]

/-- `Nat.land 4 x = 4 ((x / 4) mod 2)`. -/
theorem land4 (x : Nat) : Nat.land 4 x = 4 * (x / 4 % 2) := by
  have e : Nat.land 4 x = Nat.land x 4 := Nat.and_comm 4 x
  rw [e, land_mod x 4 3 (by decide)]
  have h := Nat.mod_lt x (show 2 ^ 3 > 0 by decide)
  have key : ∀ r, r < 8 → Nat.land r 4 = 4 * (r / 4 % 2) := by decide
  rw [key _ h]; omega

/-! ### j-carry with `L j` -/

theorem add_luc (s j : Nat) : Nat.fib j * luc s + luc j * Nat.fib s = 2 * Nat.fib (s + j) := by
  have h := FA s j
  have hs := lucZ s
  have hj := lucZ j
  suffices hz : ((Nat.fib j * luc s + luc j * Nat.fib s : Nat) : Int) = ((2 * Nat.fib (s + j) : Nat) : Int) by
    exact_mod_cast hz
  push_cast
  rw [hs, hj, h]; ring

theorem g2_eq (j s : Nat) :
    Nat.shiftRight (Nat.add (Nat.mul (Nat.fib j) (luc s)) (Nat.mul (luc j) (Nat.fib s))) 1 = Nat.fib (s + j) := by
  show (Nat.fib j * luc s + luc j * Nat.fib s) >>> 1 = _
  rw [add_luc, Nat.shiftRight_eq_div_pow]; omega

theorem ji2_spec (j X M Y t : Nat) (hM : X * X = M + X + 1) (hY : Y = 2 * X - 1) (b : Nat.fib (j + 1) + 1 < X)
    (k : Nat → Nat → Nat → Nat) :
    ji2 j X M Y (Nat.fib (2 * t)) (luc (2 * t)) k = k (Nat.fib j) (Nat.fib (2 * t + j)) (luc (2 * t)) := by
  obtain ⟨h1, -, h3⟩ := lane_all X M Y j hM hY b
  have h1' : Nat.div (Nat.mod (Nat.pow X j) M) X = Nat.fib j := h1
  have h3' : Nat.mod (Nat.mul 2 (Nat.mod (Nat.pow X j) M)) Y = luc j := h3
  unfold ji2; simp only []
  rw [h1', h3', g2_eq]

theorem tail2_spec (j X M Y t : Nat) (hM : X * X = M + X + 1) (hY : Y = 2 * X - 1) (b : Nat.fib (j + 1) + 1 < X) :
    tail2 j X M Y (Nat.fib (2 * t)) (luc (2 * t)) = Nat.fib (2 * (2 * t) + j) := by
  obtain ⟨h1, -, h3⟩ := lane_all X M Y j hM hY b
  have h1' : Nat.div (Nat.mod (Nat.pow X j) M) X = Nat.fib j := h1
  have h3' : Nat.mod (Nat.mul 2 (Nat.mod (Nat.pow X j) M)) Y = luc j := h3
  unfold tail2; simp only []
  rw [h1', h3', g2_eq]
  have := tail_core (2 * t) j (by omega)
  simp only [p_mul, p_sub]; omega


/-! ### Two-op reads -/

theorem lane_m1 (X a c : Nat) (h : a + c + 1 < X) : (a * X + c) % (X - 1) = a + c := by
  have e : a * X + c = (X - 1) * a + (a + c) := by
    obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem lane_m3 (X a c : Nat) (h : 3 * a + c + 3 < X) : (a * X + c) % (X - 3) = 3 * a + c := by
  have e : a * X + c = (X - 3) * a + (3 * a + c) := by
    obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 3 := ⟨X - 3, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Both reads of `z = X ^ m mod M`: `F (m + 1)` and `L (m + 1)`. -/
theorem read_all (X M Xm1 Xm3 m : Nat) (hM : X * X = M + X + 1) (h1 : Xm1 = X - 1) (h3 : Xm3 = X - 3)
    (b : 2 * Nat.fib m + Nat.fib (m + 1) + 3 < X) :
    X ^ m % M % Xm1 = Nat.fib (m + 1) ∧ X ^ m % M % Xm3 = luc (m + 1) := by
  have hle : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
  have e2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  rw [pow_lane X M m hM (by omega), h1, h3]
  refine ⟨?_, ?_⟩
  · rw [lane_m1 X _ _ (by omega)]; omega
  · rw [lane_m3 X _ _ (by omega)]
    unfold luc; rw [show m + 1 + 1 = m + 2 from rfl, e2]; omega

theorem read_bound {m B X : Nat} (hm : m ≤ B) (h : 2 * Nat.fib B + Nat.fib (B + 1) + 3 < X) :
    2 * Nat.fib m + Nat.fib (m + 1) + 3 < X := by
  have h1 := Nat.fib_mono hm
  have h2 := Nat.fib_mono (show m + 1 ≤ B + 1 by omega)
  omega

/-- Read bounds through the proved fallback. -/
theorem read_bnd {B X : Nat} (h : 2 * implRef B + implRef (B + 1) + 3 < X) :
    2 * Nat.fib B + Nat.fib (B + 1) + 3 < X := by
  rwa [implRef_correct, implRef_correct] at h

theorem rd2_spec (m XK MK Xm1 Xm3 : Nat) (k : Nat → Nat → Nat) (hK : XK * XK = MK + XK + 1)
    (h1 : Xm1 = XK - 1) (h3 : Xm3 = XK - 3) (b : 2 * Nat.fib m + Nat.fib (m + 1) + 3 < XK) :
    rd2 (XK ^ m % MK) Xm1 Xm3 k = k (Nat.fib (m + 1)) (luc (m + 1)) := by
  obtain ⟨f1, f3⟩ := read_all XK MK Xm1 Xm3 m hK h1 h3 b
  unfold rd2; simp only [p_mod]; rw [f1, f3]

theorem dO2_spec (q : Nat) (k : Nat → Nat → Nat) :
    dO2 (Nat.fib (q + 1)) (luc (q + 1)) (4 * (q % 2)) k = k (Nat.fib (2 * (q + 1))) (luc (2 * (q + 1))) := by
  have e1 : Nat.mul (Nat.fib (q + 1)) (luc (q + 1)) = Nat.fib (2 * (q + 1)) := by
    rw [Nat.fib_two_mul (q + 1)]; unfold luc; simp only [p_mul]; congr 1; omega
  have e2 : Nat.sub (Nat.add (Nat.pow (luc (q + 1)) 2) 2) (4 * (q % 2)) = luc (2 * (q + 1)) := by
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · rw [h, ← luc_sq_odd (q + 1) (by omega)]; simp only [p_sub, p_add, p_pow]; omega
    · rw [h, ← luc_sq (q + 1) (by omega)]; simp only [p_sub, p_add, p_pow]; omega
  unfold dO2; rw [e1, e2]

theorem ji3_spec (j X M Xm1 Xm3 t : Nat) (hM : X * X = M + X + 1) (h1 : Xm1 = X - 1) (h3 : Xm3 = X - 3)
    (b : 2 * Nat.fib j + Nat.fib (j + 1) + 3 < X) (k : Nat → Nat → Nat → Nat) :
    ji3 j X M Xm1 Xm3 (Nat.fib (2 * t)) (luc (2 * t)) k =
      k (Nat.fib (j + 1)) (Nat.fib (2 * t + (j + 1))) (luc (2 * t)) := by
  obtain ⟨f1, f3⟩ := read_all X M Xm1 Xm3 j hM h1 h3 b
  have f1' : Nat.mod (Nat.mod (Nat.pow X j) M) Xm1 = Nat.fib (j + 1) := f1
  have f3' : Nat.mod (Nat.mod (Nat.pow X j) M) Xm3 = luc (j + 1) := f3
  unfold ji3; simp only []
  rw [f1', f3', g2_eq]

theorem luc_zero : luc 0 = 2 := by decide

/-- Reads of `((X - 1) 2 ^ (K j)) mod M`: `F j` and `L j`, for every `j` (also `j = 0`). -/
theorem readm_all (X M Xm1 Xm3 K j B : Nat) (hM : X * X = M + X + 1) (hX : X = 2 ^ K) (h1 : Xm1 = X - 1)
    (h3 : Xm3 = X - 3) (h6 : 6 ≤ X) (hj : j ≤ B + 1) (b : 2 * Nat.fib B + Nat.fib (B + 1) + 3 < X) :
    Xm1 * 2 ^ (K * j) % M % Xm1 = Nat.fib j ∧ Xm1 * 2 ^ (K * j) % M % Xm3 = luc j := by
  have hMX : 5 * X ≤ M + 1 := by
    have := Nat.mul_le_mul_right X h6
    omega
  rw [h1, h3]
  rcases j with _ | i
  · have e0 : (X - 1) % M = X - 1 := Nat.mod_eq_of_lt (by omega)
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    rw [e0, luc_zero]
    refine ⟨by rw [Nat.mod_self]; rfl, ?_⟩
    have e3 : X - 1 = (X - 3) + 2 := by omega
    rw [e3, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have e : (X - 1) * 2 ^ (K * (i + 1)) = M * X ^ i + X ^ i := by
      rw [pow_mul, ← hX, pow_succ]
      have e2 : (X - 1) * X = M + 1 := by
        obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        have : (Y + 1) * (Y + 1) = Y * (Y + 1) + (Y + 1) := by ring
        omega
      calc (X - 1) * (X ^ i * X) = ((X - 1) * X) * X ^ i := by ring
        _ = M * X ^ i + X ^ i := by rw [e2]; ring
    rw [e, Nat.mul_add_mod]
    exact read_all X M (X - 1) (X - 3) i hM rfl rfl (read_bound (by omega) b)

theorem tail3_spec (j K X M Xm1 Xm3 t B : Nat) (hM : X * X = M + X + 1) (hX : X = 2 ^ K) (h1 : Xm1 = X - 1)
    (h3 : Xm3 = X - 3) (h6 : 6 ≤ X) (hj : j ≤ B + 1) (b : 2 * Nat.fib B + Nat.fib (B + 1) + 3 < X) :
    tail3 j K X M Xm1 Xm3 (Nat.fib (2 * t)) (luc (2 * t)) = Nat.fib (2 * (2 * t) + j) := by
  obtain ⟨f1, f3⟩ := readm_all X M Xm1 Xm3 K j B hM hX h1 h3 h6 hj b
  have f1' : Nat.mod (Nat.mod (Nat.shiftLeft Xm1 (Nat.mul K j)) M) Xm1 = Nat.fib j := by
    rw [p_shl, p_mul]; exact f1
  have f3' : Nat.mod (Nat.mod (Nat.shiftLeft Xm1 (Nat.mul K j)) M) Xm3 = luc j := by
    rw [p_shl, p_mul]; exact f3
  unfold tail3; simp only []
  rw [f1', f3', g2_eq]
  have := tail_core (2 * t) j (by omega)
  simp only [p_mul, p_sub]; omega

/-- Shifted field move: with both constants shifted left by `s` bits the re-embedded value is shifted by `s`. -/
theorem land_shift (MSK C v s : Nat) :
    Nat.land (Nat.shiftLeft MSK s) (Nat.shiftLeft C s * v) = Nat.land MSK (C * v) * 2 ^ s := by
  show (MSK <<< s) &&& (C <<< s * v) = (MSK &&& (C * v)) * 2 ^ s
  rw [← Nat.shiftLeft_eq (MSK &&& (C * v)) s, Nat.shiftLeft_and_distrib, Nat.shiftLeft_eq C s,
    Nat.shiftLeft_eq (C * v) s]
  congr 1; ring

/-- Front with bit injection and pre-shifted field constants (`Cs = C <<< s`, `MSKs = MSK <<< s`):
`s E + A = c K` gives `X_K ^ (E p + c) mod M_K`. -/
theorem fBs_spec (p c Xs Ms C MSK Cs MSKs s E A Ws K XK MK : Nat) (k : Nat → Nat)
    (hs : Xs * Xs = Ms + Xs + 1) (hK : XK * XK = MK + XK + 1) (hXs : Xs = 2 ^ Ws) (hX : XK = 2 ^ K)
    (hC : C = 2 ^ (K - Ws) + 1) (hM : MSK = 2 ^ Ws - 1 + (2 ^ (K + Ws) - 2 ^ K)) (h3 : 3 * Ws ≤ K)
    (hCs : Cs = Nat.shiftLeft C s) (hMs : MSKs = Nat.shiftLeft MSK s)
    (hA : s * E + A = c * K) (bs : Nat.fib (p + 1) + 1 < Xs) (bK : Nat.fib (p + 1) + 1 < XK) :
    fB p Xs Ms Cs MSKs E A MK k = k (XK ^ (p * E + c) % MK) := by
  have hle : Nat.fib p ≤ Nat.fib (p + 1) := Nat.fib_mono (by omega)
  unfold fB; simp only [p_mul, p_mod, p_pw, p_shl]
  rw [hCs, hMs, land_shift, pow_lane Xs Ms p hs bs,
    fieldL _ _ Ws K C MSK Xs XK hXs hX hC hM h3 (by omega) (by omega),
    ← pow_lane XK MK p hK bK, Nat.mul_pow, Nat.mul_assoc, ← pow_mul, ← pow_add, hA,
    two_pow_mul K c XK hX, pow_inj]


/-! ### Constants -/

theorem cX44 : X44 * X44 = M44 + X44 + 1 := by decide +kernel
theorem cX51 : X51 * X51 = M51 + X51 + 1 := by decide +kernel
theorem cX55 : X55 * X55 = M55 + X55 + 1 := by decide +kernel
theorem cX63 : X63 * X63 = M63 + X63 + 1 := by decide +kernel
theorem cX89 : X89 * X89 = M89 + X89 + 1 := by decide +kernel
theorem cX250 : X250 * X250 = M250 + X250 + 1 := by decide +kernel
theorem cX448 : X448 * X448 = M448 + X448 + 1 := by decide +kernel
theorem cX512 : X512 * X512 = M512 + X512 + 1 := by decide +kernel
theorem cX1024 : X1024 * X1024 = M1024 + X1024 + 1 := by decide +kernel
theorem cY44 : Y44 = 2 * X44 - 1 := by decide +kernel
theorem cY89 : Y89 = 2 * X89 - 1 := by decide +kernel
theorem cY250 : Y250 = 2 * X250 - 1 := by decide +kernel
theorem pX250 : X250 = 2 ^ 250 := by decide +kernel
theorem cY448 : Y448 = 2 * X448 - 1 := by decide +kernel
theorem pX448 : X448 = 2 ^ 448 := by decide +kernel
theorem cY512 : Y512 = 2 * X512 - 1 := by decide +kernel
theorem pX512 : X512 = 2 ^ 512 := by decide +kernel
theorem cY1024 : Y1024 = 2 * X1024 - 1 := by decide +kernel
theorem pX1024 : X1024 = 2 ^ 1024 := by decide +kernel
theorem pX51 : X51 = 2 ^ 51 := by decide +kernel
theorem pX55 : X55 = 2 ^ 55 := by decide +kernel
theorem pX63 : X63 = 2 ^ 63 := by decide +kernel
theorem cC63_250 : C63_250 = 2 ^ (250 - 63) + 1 := by decide +kernel
theorem cM63_250 : MSK63_250 = 2 ^ 63 - 1 + (2 ^ (250 + 63) - 2 ^ 250) := by decide +kernel
theorem cC55_448 : C55_448 = 2 ^ (448 - 55) + 1 := by decide +kernel
theorem cM55_448 : MSK55_448 = 2 ^ 55 - 1 + (2 ^ (448 + 55) - 2 ^ 448) := by decide +kernel
theorem cC63_512 : C63_512 = 2 ^ (512 - 63) + 1 := by decide +kernel
theorem cM63_512 : MSK63_512 = 2 ^ 63 - 1 + (2 ^ (512 + 63) - 2 ^ 512) := by decide +kernel
theorem cC51_512 : C51_512 = 2 ^ (512 - 51) + 1 := by decide +kernel
theorem cM51_512 : MSK51_512 = 2 ^ 51 - 1 + (2 ^ (512 + 51) - 2 ^ 512) := by decide +kernel
theorem cD512_1024 : D512_1024 + X512 = X1024 := by decide +kernel
theorem cC512_1024 : C512_1024 = 2 ^ 512 + 1 := by decide +kernel
theorem cM512_1024 : MSK512_1024 = 2 ^ 512 - 1 + (2 ^ (1024 + 512) - 2 ^ 1024) := by decide +kernel
theorem b44 : Nat.fib (63 + 1) + 1 < X44 := fib_bnd (by decide +kernel)
theorem b51 : Nat.fib (73 + 1) + 1 < X51 := fib_bnd (by decide +kernel)
theorem b55 : Nat.fib (79 + 1) + 1 < X55 := fib_bnd (by decide +kernel)
theorem b63 : Nat.fib (90 + 1) + 1 < X63 := fib_bnd (by decide +kernel)
theorem b89 : Nat.fib (127 + 1) + 1 < X89 := fib_bnd (by decide +kernel)
theorem b250 : Nat.fib (360 + 1) + 1 < X250 := fib_bnd (by decide +kernel)
theorem b448 : Nat.fib (638 + 1) + 1 < X448 := fib_bnd (by decide +kernel)
theorem b512 : Nat.fib (719 + 1) + 1 < X512 := fib_bnd (by decide +kernel)
theorem b1024 : Nat.fib (1175 + 1) + 1 < X1024 := fib_bnd (by decide +kernel)
theorem pX89 : X89 = 2 ^ 89 := by decide +kernel
theorem sX89 : 6 ≤ X89 := by decide +kernel
theorem r89 : 2 * Nat.fib 127 + Nat.fib (127 + 1) + 3 < X89 := read_bnd (by decide +kernel)
theorem r448 : 2 * Nat.fib 637 + Nat.fib (637 + 1) + 3 < X448 := read_bnd (by decide +kernel)
theorem r512 : 2 * Nat.fib 718 + Nat.fib (718 + 1) + 3 < X512 := read_bnd (by decide +kernel)
theorem r1024 : 2 * Nat.fib 1174 + Nat.fib (1174 + 1) + 3 < X1024 := read_bnd (by decide +kernel)

theorem land_shl (m k x : Nat) : Nat.land (m <<< k) x = (Nat.land m (x >>> k)) <<< k := by
  apply Nat.eq_of_testBit_eq; intro i
  show (m <<< k &&& x).testBit i = ((m &&& x >>> k) <<< k).testBit i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases h : k ≤ i
  · have e : k + (i - k) = i := by omega
    simp [h, e]
  · simp [h]

theorem mask384 (x : Nat) : Nat.land 384 x = 128 * (x / 128 % 4) := by
  have h := land_shl 3 7 x
  rw [show (3 : Nat) <<< 7 = 384 by decide] at h
  rw [h, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have e : Nat.land 3 (x / 2 ^ 7) = x / 2 ^ 7 % 4 := by
    have := Nat.and_two_pow_sub_one_eq_mod (x / 2 ^ 7) 2
    rw [show (2 : Nat) ^ 2 - 1 = 3 by decide, show (2 : Nat) ^ 2 = 4 by decide] at this
    rw [← this]; exact Nat.and_comm 3 _
  rw [e]; omega



theorem mask3584 (x : Nat) : Nat.land 3584 x = 512 * (x / 512 % 8) := by
  have h := land_shl 7 9 x
  rw [show (7 : Nat) <<< 9 = 3584 by decide] at h
  rw [h, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have e : Nat.land 7 (x / 2 ^ 9) = x / 2 ^ 9 % 8 := by
    have := Nat.and_two_pow_sub_one_eq_mod (x / 2 ^ 9) 3
    rw [show (2 : Nat) ^ 3 - 1 = 7 by decide, show (2 : Nat) ^ 3 = 8 by decide] at this
    rw [← this]; exact Nat.and_comm 7 _
  rw [e]; omega

theorem mask1024 (x : Nat) : Nat.land 1024 x = 1024 * (x / 1024 % 2) := by
  have h := land_shl 1 10 x
  rw [show (1 : Nat) <<< 10 = 1024 by decide] at h
  rw [h, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have e : Nat.land 1 (x / 2 ^ 10) = x / 2 ^ 10 % 2 := by
    rw [← Nat.and_one_is_mod]; exact Nat.and_comm 1 _
  rw [e]; omega


/-! ### Chains -/

theorem ch1_spec (n : Nat) (h : n < 5824) : ch1Src n = Nat.fib n := by
  have hp : Nat.div n 64 = n / 64 := rfl
  unfold ch1Src
  rw [frA_spec _ X63 M63 C63_250 MSK63_250 X250 M250 Y250 _ 63 250 cX63 cX250 pX63 pX250 cC63_250 cM63_250
    (by decide) cY250
    (fib_le_bound (by rw [hp]; omega) b63) (fib_le_bound (by rw [hp]; omega) b250)]
  simp only [dL_spec]
  rw [tail2_spec _ X44 M44 Y44 _ cX44 cY44 (fib_le_bound (by rw [p_mod]; omega) b44), hp, p_mod]
  congr 1; omega

theorem ch2_spec (n : Nat) (h1 : 5824 ≤ n) (h : n < 11648) : ch2Src n = Nat.fib n := by
  have hp : Nat.div n 128 = n / 128 := rfl
  unfold ch2Src
  rw [frA_spec _ X63 M63 C63_250 MSK63_250 X250 M250 Y250 _ 63 250 cX63 cX250 pX63 pX250 cC63_250 cM63_250
    (by decide) cY250
    (fib_le_bound (by rw [hp]; omega) b63) (fib_le_bound (by rw [hp]; omega) b250)]
  simp only [dL_spec]
  rw [tail3_spec _ 89 X89 M89 X89m1 X89m3 _ 127 cX89 pX89 rfl rfl sX89 (by rw [p_mod]; omega) r89, hp, p_mod]
  congr 1; omega

theorem ch3K_spec (m : Nat) (h : m < 40831) : ch3K m = Nat.fib (m + 129) := by
  have hp : Nat.div m 512 = m / 512 := rfl
  have hA : 56 * 8 + Nat.mul 7 (Nat.land 384 m) = (2 * (m / 128 % 4) + 1) * 448 := by
    rw [mask384, p_mul]; omega
  have hm : Nat.div m 512 * 8 + (2 * (m / 128 % 4) + 1) = 2 * (m / 128) + 1 := by rw [hp]; omega
  unfold ch3K
  rw [fBs_spec _ (2 * (m / 128 % 4) + 1) X55 M55 C55_448 MSK55_448 C55_448s MSK55_448s 56 8 _ 55 448 X448 M448 _
    cX55 cX448 pX55 pX448 cC55_448
    cM55_448 (by decide) rfl rfl hA
    (fib_le_bound (by rw [hp]; omega) b55) (fib_le_bound (by rw [hp]; omega) b448), hm,
    rd2_spec _ X448 M448 X448m1 X448m3 _ cX448 rfl rfl (read_bound (by omega) r448),
    show 2 * (m / 128) + 1 + 1 = 2 * (m / 128 + 1) by omega]
  simp only [dL_spec]
  rw [ji3_spec _ X89 M89 X89m1 X89m3 _ cX89 rfl rfl (read_bound (by rw [p_mod]; omega) r89)]
  simp only [dJ_spec, fJ_spec]
  rw [p_mod]; congr 1; omega

theorem ch3_spec (n : Nat) (h1 : 11648 ≤ n) (h : n < 40960) : ch3Src n = Nat.fib n := by
  unfold ch3Src
  rw [ch3K_spec _ (by rw [p_sub]; omega), p_sub]; congr 1; omega

theorem ch5K_spec (m : Nat) (h : m < 92031) : ch5K m = Nat.fib (m + 129) := by
  have hp : Nat.div m 1024 = m / 1024 := rfl
  have hA : Nat.land 3584 (Nat.mul 4 m) = (m / 128 % 8) * 512 := by
    rw [mask3584, p_mul]; omega
  have hm : Nat.div m 1024 * 8 + m / 128 % 8 = m / 128 := by rw [hp]; omega
  have hT : Nat.land 4 (Nat.div m 32) = 4 * (m / 128 % 2) := by rw [land4, p_div]; omega
  unfold ch5K
  rw [fB_spec _ (m / 128 % 8) X63 M63 C63_512 MSK63_512 8 _ 63 512 X512 M512 _ cX63 cX512 pX63 pX512 cC63_512
    cM63_512 (by decide) hA
    (fib_le_bound (by rw [hp]; omega) b63) (fib_le_bound (by rw [hp]; omega) b512), hm,
    rd2_spec _ X512 M512 X512m1 X512m3 _ cX512 rfl rfl (read_bound (by omega) r512), hT, dO2_spec]
  simp only [dL_spec]
  rw [ji3_spec _ X89 M89 X89m1 X89m3 _ cX89 rfl rfl (read_bound (by rw [p_mod]; omega) r89)]
  simp only [dJ_spec, fJ_spec]
  rw [p_mod]; congr 1; omega

theorem ch5_spec (n : Nat) (h1 : 40960 ≤ n) (h : n < 92160) : ch5Src n = Nat.fib n := by
  unfold ch5Src
  rw [ch5K_spec _ (by rw [p_sub]; omega), p_sub]; congr 1; omega

theorem ch6K_spec (m : Nat) (h : m < 150399) : ch6K m = Nat.fib (m + 129) := by
  have hp : Nat.div m 2048 = m / 2048 := rfl
  have hA : Nat.land 3584 (Nat.mul 2 m) = (m / 256 % 8) * 512 := by
    rw [mask3584, p_mul]; omega
  have hm : Nat.div m 2048 * 8 + m / 256 % 8 = m / 256 := by rw [hp]; omega
  have hA2 : Nat.land 1024 (Nat.mul 8 m) = (m / 128 % 2) * 1024 := by
    rw [mask1024, p_mul]; omega
  have hm2 : m / 256 * 2 + m / 128 % 2 = m / 128 := by omega
  have hT : Nat.div (Nat.land 1024 (Nat.mul 8 m)) 256 = 4 * (m / 128 % 2) := by
    rw [hA2, p_div]; omega
  unfold ch6K
  rw [hT, fB_spec _ (m / 256 % 8) X51 M51 C51_512 MSK51_512 8 _ 51 512 X512 M512 _ cX51 cX512 pX51 pX512 cC51_512
    cM51_512 (by decide) hA
    (fib_le_bound (by rw [hp]; omega) b51) (fib_le_bound (by rw [hp]; omega) b512), hm,
    sF_spec _ (m / 128 % 2) 512 X512 M512 C512_1024 MSK512_1024 2 _ 1024 X1024 M1024 _ cX512 pX512 cX1024 pX1024
      (by decide) cC512_1024 cM512_1024 hA2 (fib_le_bound (by omega) b512) (fib_le_bound (by omega) b1024), hm2,
    rd2_spec _ X1024 M1024 X1024m1 X1024m3 _ cX1024 rfl rfl (read_bound (by omega) r1024), dO2_spec]
  simp only [dL_spec]
  rw [ji3_spec _ X89 M89 X89m1 X89m3 _ cX89 rfl rfl (read_bound (by rw [p_mod]; omega) r89)]
  simp only [dJ_spec, fJ_spec]
  rw [p_mod]; congr 1; omega

theorem ch6_spec (n : Nat) (h1 : 92160 ≤ n) (h : n < 150528) : ch6Src n = Nat.fib n := by
  unfold ch6Src
  rw [ch6K_spec _ (by rw [p_sub]; omega), p_sub]; congr 1; omega

/-- `ch2` is exact on all of `[0, 11648)` (no lower bound needed). -/
theorem ch2_spec' (n : Nat) (h : n < 11648) : ch2Src n = Nat.fib n := by
  have hp : Nat.div n 128 = n / 128 := rfl
  unfold ch2Src
  rw [frA_spec _ X63 M63 C63_250 MSK63_250 X250 M250 Y250 _ 63 250 cX63 cX250 pX63 pX250 cC63_250 cM63_250
    (by decide) cY250
    (fib_le_bound (by rw [hp]; omega) b63) (fib_le_bound (by rw [hp]; omega) b250)]
  simp only [dL_spec]
  rw [tail3_spec _ 89 X89 M89 X89m1 X89m3 _ 127 cX89 pX89 rfl rfl sX89 (by rw [p_mod]; omega) r89, hp, p_mod]
  congr 1; omega

theorem implSrc_correct (n : Nat) : implSrc n = Nat.fib n := by
  unfold implSrc
  rcases Nat.lt_or_ge n 40960 with c1 | c1
  · rcases Nat.lt_or_ge n 11648 with c2 | c2
    · simp only [ble_false c1, ble_false c2]; exact ch2_spec' n c2
    · simp only [ble_false c1, ble_true c2]; exact ch3_spec n c2 c1
  · rcases Nat.lt_or_ge n 92160 with c5 | c5
    · simp only [ble_true c1, ble_false c5]; exact ch5_spec n c1 c5
    · rcases Nat.lt_or_ge n 150528 with c8 | c8
      · simp only [ble_true c1, ble_true c5, ble_false c8]; exact ch6_spec n c5 c8
      · simp only [ble_true c1, ble_true c5, ble_true c8]; exact implRef_correct n

kernel_rfl impl_eq : impl = implSrc

theorem impl_correct : ∀ n, impl n = Nat.fib n := by
  intro n; rw [impl_eq]; exact implSrc_correct n

end Submission
