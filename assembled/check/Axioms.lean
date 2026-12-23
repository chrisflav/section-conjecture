import assembled.S0.Embedded
import assembled.S1.Grid
import assembled.S1.Interpolation
import assembled.S1.Schwarz
import assembled.S2.Liouville
import assembled.S2.PolyHeight
import assembled.S2.Siegel
import assembled.S3.Cube
import assembled.S3.NeronTate
import assembled.S3.Projective
import assembled.S3.TateLimit
import assembled.S3.WeilMachine
import assembled.S4.Box
import assembled.S4.Uniformization
import assembled.S5.Coordinates
import assembled.S5.Products
import assembled.S6.Bezout
import assembled.S6.Hilbert
import assembled.S7.Philippon
import assembled.S7.Special
import assembled.S7.Subgroups
import assembled.S8.Core
import assembled.S8.General
import assembled.S8.Poincare
import assembled.S9.Bridge
import assembled.S9.Final
import assembled.S4.GEq

#print axioms Masser.PS
#print axioms Masser.PS.rep
#print axioms Masser.PS.mk
#print axioms Masser.PS.zeroLocus
#print axioms Masser.PS.CutOut
#print axioms Masser.PS.IsComponentOf
#print axioms Masser.PS.IsAlgPt
#print axioms Masser.PS.height
#print axioms Masser.PS.ratios
#print axioms Masser.PS.degree
#print axioms Masser.PS.lin
#print axioms Masser.IsLocalLaw
#print axioms Masser.IsLocalMap
#print axioms Masser.ProjGroup
#print axioms Masser.ProjGroup.IsAbelian
#print axioms Masser.ProjGroup.IsAlgSubgroup
#print axioms Masser.ProjGroup.DefinedIn
#print axioms Masser.ProjGroup.IsSimple
#print axioms Masser.ProjGroup.IsDefinedOverQbar
#print axioms Masser.ProjGroup.IsAlgHom
#print axioms Masser.ProjGroup.exists_ratios_nsmul_subset
#print axioms Masser.ProjGroup.exists_degree_nsmul_le
#print axioms Masser.norm_finCons_le
#print axioms Masser.differentiable_finCons_left
#print axioms Masser.differentiable_finCons_right
#print axioms Masser.gridK
#print axioms Masser.one_le_gridK
#print axioms Masser.norm_le_of_grid_small
#print axioms Masser.gridK_le
#print axioms Masser.norm_le_of_grid
#print axioms Masser.norm_natCast_sub_natCast
#print axioms Masser.prod_norm_sub_eq
#print axioms Masser.norm_lagrange_le
#print axioms Masser.norm_le_of_small_values
#print axioms Masser.count
#print axioms Masser.exists_eq_prod_mul
#print axioms Masser.norm_le_of_zeros
#print axioms Masser.norm_le_of_iteratedDeriv_eq_zero
#print axioms Masser.neg_mul_height_le_log_norm
#print axioms Masser.polyHeight
#print axioms Masser.length
#print axioms Masser.height_eval_le
#print axioms Masser.polyHeight_add_le
#print axioms Masser.exists_galois_list_of_jointDegree_le
#print axioms Masser.exists_int_solution
#print axioms Masser.pullback_two
#print axioms Masser.exists_abs_sym_parallelogram_le
#print axioms Masser.exists_abs_two_nsmul_le
#print axioms Masser.tendsto_neronTate
#print axioms Masser.neronTate_parallelogram
#print axioms Masser.exists_abs_two_mul_neronTate_sub_le
#print axioms Masser.AbVar.isProjective
#print axioms Masser.tate_limit
#print axioms Masser.exists_projectiveHeight_le
#print axioms Masser.exists_abs_weilHeight_sub_le
#print axioms Masser.weilHeight_mul
#print axioms Masser.Uniformization.exists_small_multiple
#print axioms Masser.Uniformization
#print axioms Masser.exists_uniformization_of_model
#print axioms Masser.ProjGroup.HasModel
#print axioms Masser.exists_uniformization
#print axioms Masser.Uniformization.g_eq
#print axioms Masser.exists_independent_coords
#print axioms Masser.exists_poly_of_cartesian
#print axioms Masser.PS.sum_deg_components_le
#print axioms Masser.PS.sum_deg_components_le_deg
#print axioms Masser.PS.card_le_deg
#print axioms Masser.PS.evalLin
#print axioms Masser.PS.vanishing
#print axioms Masser.PS.hilbertFn
#print axioms Masser.PS.dim
#print axioms Masser.PS.deg
#print axioms Masser.PS.exists_hilbertPoly
#print axioms Masser.PS.exists_deg_eq
#print axioms Masser.PS.hilbertFn_closure
#print axioms Masser.PS.hilbertFn_le
#print axioms Masser.PS.choose_le_hilbertFn
#print axioms Masser.PS.dim_inter_lt
#print axioms Masser.ProjGroup.zero_estimate
#print axioms Masser.special_zero_estimate
#print axioms Masser.ProjGroup.gaProdRep
#print axioms Masser.ProjGroup.gaProdRep_ne_zero
#print axioms Masser.ProjGroup.gaProdι
#print axioms Masser.ProjGroup.gaProdι_injective
#print axioms Masser.ProjGroup.gaProdι_isLocallyClosed
#print axioms Masser.ProjGroup.gaProdι_isIrreducible
#print axioms Masser.ProjGroup.gaProdι_addLaw
#print axioms Masser.ProjGroup.gaProdι_negLaw
#print axioms Masser.ProjGroup.gaProd
#print axioms Masser.ProjGroup.finite_fst_of_inter_eq_bot
#print axioms Masser.ProjGroup.eq_prod_of_infinite_fst
#print axioms Masser.ProjGroup.dim_gaProd_prod
#print axioms Masser.ProjGroup.card_le_deg_gaProd_prod
#print axioms Masser.masser_core
#print axioms Masser.masser_embedded
#print axioms Masser.ProjGroup.restrict
#print axioms Masser.poincare
#print axioms Masser.isAlgHom_projection
#print axioms Masser.exists_height_map_le
#print axioms Masser.exists_embedded
#print axioms Masser.masser
#print axioms Masser.Final.AbVar.isProjective
#print axioms Masser.Final.exists_projectiveHeight_le
#print axioms Masser.Final.masser
#print axioms Masser.Final.tendsto_neronTate
#print axioms Masser.Final.neronTate_parallelogram
#print axioms Masser.Final.exists_abs_two_mul_neronTate_sub_le
