module

public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section


/-- Mathlib's prime-counting function: the number of primes at most `n`. -/
def primeCountSpec : Nat → Nat := Nat.primeCounting
