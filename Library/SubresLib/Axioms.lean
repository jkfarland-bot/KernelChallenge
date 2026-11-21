module

public import SubresLib.Polydisc
public import SubresLib.Bareiss
public import SubresLib.Generic
public import SubresLib.Defect

@[expose] public section

open SubresLib
#print axioms det_swap
#print axioms det_row0
#print axioms det_transpose
#print axioms det_upper
#print axioms det_lower
#print axioms det_one
#print axioms det_cycP
#print axioms chio
#print axioms sylvester
#print axioms bareiss_eq
#print axioms bareiss_exact
#print axioms bareiss_det
#print axioms sres_top
#print axioms sres_one
#print axioms Cv_true_eq
#print axioms sres_prem'
#print axioms sres_rel
#print axioms sres_dvd
#print axioms chain_eq_sres
#print axioms chain_exact
#print axioms nchain_exact
#print axioms nchain_eq_sresL
#check @sres_rel
#check @nchain_exact
#print axioms det_swapRowsIJ
#print axioms det_swapColsIJ
#print axioms det_swap_col
#print axioms det_eq_cols
#print axioms det_linear_col
#print axioms det_col_add
#print axioms det_scale_col
#print axioms det_zero_col
#print axioms IsPoly_vanish
#print axioms IsPoly_det
#print axioms det_modeq
#print axioms sres_rel_free
#print axioms sres_dvd_free
#print axioms sylvester_free
#print axioms det_blockU
#print axioms det_blockL
#print axioms det_blockSwap
#print axioms det_mul
#print axioms premG_one
#print axioms sres_expand
#print axioms sres_swap
#print axioms sres_gap
#print axioms sres_expandF
#print axioms premG_scale
#print axioms defect_top
#print axioms defConcl_transfer
#print axioms defect_general
#print axioms sres_structure
#check @sres_structure
#check @det_mul
#check @sylvester_free
