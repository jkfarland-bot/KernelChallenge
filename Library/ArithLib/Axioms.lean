module

public import ArithLib.Seed
public import ArithLib.Lambert
public import ArithLib.Instances
public import ArithLib.LambertNat

@[expose] public section

open ArithLib ArithLib.Instances
#print axioms seed_exact
#print axioms seed_mod
#print axioms seed_sigma
#print axioms sigma_eq
#print axioms seed_neumann
#print axioms seed_nat_odd
#print axioms seed_nat_even
#print axioms seed_nat_even_cex
#print axioms per_seq
#print axioms family
#print axioms ediv_eq_iff
#print axioms div_eq_iffN
#print axioms offset_div
#print axioms familyN
#print axioms digitN
#print axioms horN_mod
#print axioms horN_mod_exact
#print axioms tail_period
#print axioms one_division
#print axioms lambert_Q
#print axioms lambert_QN
#print axioms lambert
#print axioms lambert_exact
#print axioms seedP_spec
#print axioms seed8_spec
#print axioms enc_key
#print axioms testBit_topdiv
#print axioms fast_hA
#print axioms fast_identity
#print axioms fast_quot
#check @seed_mod
#check @one_division

-- Ported from GE-F (ArithLib/LambertNat.lean)
#print axioms ArithLib.NatForm.lambert_divisor
#print axioms ArithLib.NatForm.lambert_divisor_div
#print axioms ArithLib.NatForm.tail_lt
#print axioms ArithLib.NatForm.horner_le_bound
#print axioms ArithLib.NatForm.div_offset_eq_iff
#print axioms ArithLib.NatForm.eventually_periodic_main_D
#print axioms ArithLib.NatForm.lambert_divisor_summatory
#print axioms ArithLib.NatForm.horner_mod_pred
