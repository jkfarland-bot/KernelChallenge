/-! K1: Nat.blt is documented as kernel-accelerated; the kernel reduces it through Nat.ble.
`probe.sh probes/K1_blt.lean viaBlt_case viaBle_case`. -/
def viaBlt (n : Nat) : Nat := (Nat.blt 1000 n).toNat
def viaBle (n : Nat) : Nat := (Nat.ble 1001 n).toNat
def viaBlt_case : Nat := viaBlt 123456
def viaBle_case : Nat := viaBle 123456
