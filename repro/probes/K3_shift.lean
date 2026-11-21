/-! K3: Nat.shiftRight against a division by the same power of two, on a 1,232-bit value.
`probe.sh probes/K3_shift.lean viaShift_case viaDiv_case`; inspect the callgrind profiles
(out/cg_*.out.1) for expr_eq calls under reduce_nat. -/
def big (n : Nat) : Nat := 65536 ^ (43 + n) % (2 ^ 1232 - 3)
def viaShift (n : Nat) : Nat := big n >>> 688
def viaDiv (n : Nat) : Nat := big n / 2 ^ 688
def viaShift_case : Nat := viaShift 30
def viaDiv_case : Nat := viaDiv 30
