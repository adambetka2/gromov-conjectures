import higher_order_pde

/-! Comprehensive axiom audit for all main theorems in `HigherOrderPDE`.
Every `#print axioms` line below must report only subsets of
`[propext, Classical.choice, Quot.sound]`, and every listed constant is
replayed from scratch through `leanexport` + `lake check --from-export ... --paranoid`. -/

-- Shared Engine
#print axioms HigherOrderPDE.Engine.chart_spencer_lower_bound
#print axioms HigherOrderPDE.Engine.uniformCompactOpen_of_machine
#print axioms HigherOrderPDE.Engine.gen_minor_power
#print axioms HigherOrderPDE.Engine.symb2_power_step
#print axioms HigherOrderPDE.Engine.right_inverseT
#print axioms HigherOrderPDE.Engine.strongGeneric_of_cover

-- Deliverable 1: Gromov 73–74 (l = 2 Higher Isometric Immersions)
#print axioms HigherOrderPDE.HigherIsometric.extrinsic4_eq_symTen
#print axioms HigherOrderPDE.HigherIsometric.linExtrinsic4_eq_symTen
#print axioms HigherOrderPDE.HigherIsometric.psi2_valid
#print axioms HigherOrderPDE.HigherIsometric.linPsi2_valid
#print axioms HigherOrderPDE.HigherIsometric.psi2_exact_quadratic
#print axioms HigherOrderPDE.HigherIsometric.gram2_reconstruct
#print axioms HigherOrderPDE.HigherIsometric.gram2_determined_by_psi2
#print axioms HigherOrderPDE.HigherIsometric.no_right_inverse_le_threshold
#print axioms HigherOrderPDE.HigherIsometric.higher_isometric_universal_seed
#print axioms HigherOrderPDE.HigherIsometric.higher_isometric_machine_of_multiplier
#print axioms HigherOrderPDE.HigherIsometric.higher_isometric_sharp_openness
#print axioms HigherOrderPDE.HigherIsometric.F_Psi2_eq_div2_add_div
#print axioms HigherOrderPDE.HigherIsometric.psi2_second_order_symbol_skip
#print axioms HigherOrderPDE.HigherIsometric.psi2_power_skip
#print axioms HigherOrderPDE.HigherIsometric.psi2_minor_power_skip
#print axioms HigherOrderPDE.HigherIsometric.higher_isometric_global_openness_of_cover

-- Deliverable 2: Differential Waring / Higher-Degree Symmetric p-Forms
#print axioms HigherOrderPDE.Waring.no_right_inverse_le_threshold
#print axioms HigherOrderPDE.Waring.veronese_span_top
#print axioms HigherOrderPDE.Waring.veronese_general_position
#print axioms HigherOrderPDE.Waring.waring_universal_seed
#print axioms HigherOrderPDE.Waring.waring_p3_universal_seed
#print axioms HigherOrderPDE.Waring.waring_machine_of_multiplier
#print axioms HigherOrderPDE.Waring.waring_general_openness
#print axioms HigherOrderPDE.Waring.waring_p3_openness
#print axioms HigherOrderPDE.Waring.waring_preserver_is_signed_perm
#print axioms HigherOrderPDE.Waring.waring_nonlinear_rigid_of_indep
#print axioms HigherOrderPDE.Waring.waring_infinitesimal_rigid_of_indep
#print axioms HigherOrderPDE.Waring.waring_rigid_generic
#print axioms HigherOrderPDE.Waring.waring_cartan_symbol_gap
#print axioms HigherOrderPDE.Waring.waring_cartan_match
#print axioms HigherOrderPDE.Waring.waring_cartan_constant

-- Deliverable 3: Monge–Ampère / Von Kármán Systems
#print axioms HigherOrderPDE.MongeAmpere.no_right_inverse_le_threshold
#print axioms HigherOrderPDE.MongeAmpere.c2_metric_eq_neg_two_detHess
#print axioms HigherOrderPDE.MongeAmpere.c2_symGrad_eq_zero
#print axioms HigherOrderPDE.MongeAmpere.c2_VK_eq_neg_detHess
#print axioms HigherOrderPDE.MongeAmpere.c2_curvatureCompat
#print axioms HigherOrderPDE.MongeAmpere.detHess_curvatureCompat
#print axioms HigherOrderPDE.MongeAmpere.vk_exact_quadratic
#print axioms HigherOrderPDE.MongeAmpere.detHess_diff_compact_compatible
#print axioms HigherOrderPDE.MongeAmpere.vk_universal_seed
#print axioms HigherOrderPDE.MongeAmpere.vk_machine_of_multiplier
#print axioms HigherOrderPDE.MongeAmpere.monge_ampere_sufficiency_of_machine
#print axioms HigherOrderPDE.MongeAmpere.monge_ampere_sharp_local_openness
