import Gromov.Physics.YangMills.WeakGauss

/-!
# Type & Axiom Audit for `Gromov.Physics.YangMills.WeakGauss`

Run with warnings as errors:
`lake env lean --root=physics-constraints -DwarningAsError=true physics-constraints/Gromov/Physics/YangMills/WeakGauss/Audit.lean`

Every `#print axioms` root below is checked for standard Lean axioms only
(`[propext, Classical.choice, Quot.sound]`) and exported via `leanexport` for
independent four-kernel paranoid replay (`lake check --from-export <file> --paranoid`).
-/

-- 1. Fiber space, flat negative divergence, sign check against `YangMills.ymGauss`,
--    distributional identity, constant color kernel, and biorthogonal charge projection
#check @Gromov.Physics.YangMills.WeakGauss.YM1Form.finrank_eq
#print axioms Gromov.Physics.YangMills.WeakGauss.YM1Form.finrank_eq
#check @Gromov.Physics.YangMills.WeakGauss.ymGauss_zero_eq
#print axioms Gromov.Physics.YangMills.WeakGauss.ymGauss_zero_eq
#check @Gromov.Physics.YangMills.WeakGauss.ymCovDeriv_zero_eq
#print axioms Gromov.Physics.YangMills.WeakGauss.ymCovDeriv_zero_eq
#check @Gromov.Physics.YangMills.WeakGauss.weakNegDiv_embedH01
#print axioms Gromov.Physics.YangMills.WeakGauss.weakNegDiv_embedH01
#check @Gromov.Physics.YangMills.WeakGauss.weakNegDiv_distributional
#print axioms Gromov.Physics.YangMills.WeakGauss.weakNegDiv_distributional
#check @Gromov.Physics.YangMills.WeakGauss.finrank_flatColorKernelL2
#print axioms Gromov.Physics.YangMills.WeakGauss.finrank_flatColorKernelL2
#check @Gromov.Physics.YangMills.WeakGauss.colorCharge_colorBumpL2
#print axioms Gromov.Physics.YangMills.WeakGauss.colorCharge_colorBumpL2
#check @Gromov.Physics.YangMills.WeakGauss.totalCharge_colorBumpMap
#print axioms Gromov.Physics.YangMills.WeakGauss.totalCharge_colorBumpMap
#check @Gromov.Physics.YangMills.WeakGauss.totalCharge_projCharge
#print axioms Gromov.Physics.YangMills.WeakGauss.totalCharge_projCharge
#check @Gromov.Physics.YangMills.WeakGauss.projCharge_idempotent
#print axioms Gromov.Physics.YangMills.WeakGauss.projCharge_idempotent
#check @Gromov.Physics.YangMills.WeakGauss.totalCharge_sub_projCharge
#print axioms Gromov.Physics.YangMills.WeakGauss.totalCharge_sub_projCharge
#check @Gromov.Physics.YangMills.WeakGauss.projCharge_eq_zero_iff
#print axioms Gromov.Physics.YangMills.WeakGauss.projCharge_eq_zero_iff
#check @Gromov.Physics.YangMills.WeakGauss.weakNegDivB_totalCharge_eq_zero
#print axioms Gromov.Physics.YangMills.WeakGauss.weakNegDivB_totalCharge_eq_zero
#check @Gromov.Physics.YangMills.WeakGauss.range_weakNegDivB_le_zeroCharge
#print axioms Gromov.Physics.YangMills.WeakGauss.range_weakNegDivB_le_zeroCharge
#check @Gromov.Physics.YangMills.WeakGauss.flatColorKernelL2_subset_isWeakFlatGaussKernel
#print axioms Gromov.Physics.YangMills.WeakGauss.flatColorKernelL2_subset_isWeakFlatGaussKernel

-- 2. Near-flat connection family `A(ε) = (0, ε x_0 e₁, ε x_0 e₂)` and weak Gauss operator
#check @Gromov.Physics.YangMills.WeakGauss.ymGauss_nearFlatConn_eq
#print axioms Gromov.Physics.YangMills.WeakGauss.ymGauss_nearFlatConn_eq
#check @Gromov.Physics.YangMills.WeakGauss.weakGaussR3_embedH01
#print axioms Gromov.Physics.YangMills.WeakGauss.weakGaussR3_embedH01
#check @Gromov.Physics.YangMills.WeakGauss.weakGauss_distributional
#print axioms Gromov.Physics.YangMills.WeakGauss.weakGauss_distributional

-- 3. Bounded zero-extension flat negative-divergence solver (via `FlatCorrection.S_H`),
--    weak adjoint kernel converse, both range inclusions, and `FlatGaussTarget`
#check @Gromov.Physics.YangMills.WeakGauss.weakDivScalar_h2ToDivVec
#print axioms Gromov.Physics.YangMills.WeakGauss.weakDivScalar_h2ToDivVec
#check @Gromov.Physics.YangMills.WeakGauss.weakDivScalar_scalarNegDivSolver
#print axioms Gromov.Physics.YangMills.WeakGauss.weakDivScalar_scalarNegDivSolver
#check @Gromov.Physics.YangMills.WeakGauss.weakNegDiv_flatDivSolver
#print axioms Gromov.Physics.YangMills.WeakGauss.weakNegDiv_flatDivSolver
#check @Gromov.Physics.YangMills.WeakGauss.weakNegDivB_flatDivSolver
#print axioms Gromov.Physics.YangMills.WeakGauss.weakNegDivB_flatDivSolver
#check @Gromov.Physics.YangMills.WeakGauss.isWeakFlatGaussKernel_iff
#print axioms Gromov.Physics.YangMills.WeakGauss.isWeakFlatGaussKernel_iff
#check @Gromov.Physics.YangMills.WeakGauss.zeroCharge_le_range_weakNegDivB
#print axioms Gromov.Physics.YangMills.WeakGauss.zeroCharge_le_range_weakNegDivB
#check @Gromov.Physics.YangMills.WeakGauss.range_weakNegDivB_eq_zeroCharge
#print axioms Gromov.Physics.YangMills.WeakGauss.range_weakNegDivB_eq_zeroCharge
#check @Gromov.Physics.YangMills.WeakGauss.weakNegDivB_completes
#print axioms Gromov.Physics.YangMills.WeakGauss.weakNegDivB_completes
#check @Gromov.Physics.YangMills.WeakGauss.flatDivSolver_norm_le
#print axioms Gromov.Physics.YangMills.WeakGauss.flatDivSolver_norm_le
#check @Gromov.Physics.YangMills.WeakGauss.flatDivSolver_homNorm_le
#print axioms Gromov.Physics.YangMills.WeakGauss.flatDivSolver_homNorm_le
#check @Gromov.Physics.YangMills.WeakGauss.flatGaussSolver
#print axioms Gromov.Physics.YangMills.WeakGauss.flatGaussSolver
#check @Gromov.Physics.YangMills.WeakGauss.flatGaussTarget
#print axioms Gromov.Physics.YangMills.WeakGauss.flatGaussTarget

-- 4. First charge map (full rank 3), exact right inverse, matching `O(1/|ε|)`/`Ω(1/|ε|)` costs,
--    uniform `O(1)` bound on zero-mean sources, and `Projected` classification at `k = 1`
#check @Gromov.Physics.YangMills.WeakGauss.weakNegDivB_curlField1
#print axioms Gromov.Physics.YangMills.WeakGauss.weakNegDivB_curlField1
#check @Gromov.Physics.YangMills.WeakGauss.weakNegDivB_curlField2
#print axioms Gromov.Physics.YangMills.WeakGauss.weakNegDivB_curlField2
#check @Gromov.Physics.YangMills.WeakGauss.totalCharge_weakBracketOp_curlField1
#print axioms Gromov.Physics.YangMills.WeakGauss.totalCharge_weakBracketOp_curlField1
#check @Gromov.Physics.YangMills.WeakGauss.totalCharge_weakBracketOp_curlField2
#print axioms Gromov.Physics.YangMills.WeakGauss.totalCharge_weakBracketOp_curlField2
#check @Gromov.Physics.YangMills.WeakGauss.weakNegDivB_chargeLift
#print axioms Gromov.Physics.YangMills.WeakGauss.weakNegDivB_chargeLift
#check @Gromov.Physics.YangMills.WeakGauss.totalCharge_weakBracketOp_chargeLift
#print axioms Gromov.Physics.YangMills.WeakGauss.totalCharge_weakBracketOp_chargeLift
#check @Gromov.Physics.YangMills.WeakGauss.firstChargeMap_rank_three
#print axioms Gromov.Physics.YangMills.WeakGauss.firstChargeMap_rank_three
#check @Gromov.Physics.YangMills.WeakGauss.weakGauss_gaussRightInv
#print axioms Gromov.Physics.YangMills.WeakGauss.weakGauss_gaussRightInv
#check @Gromov.Physics.YangMills.WeakGauss.norm_gaussRightInv_le
#print axioms Gromov.Physics.YangMills.WeakGauss.norm_gaussRightInv_le
#check @Gromov.Physics.YangMills.WeakGauss.weakGauss_universal_lower_bound
#print axioms Gromov.Physics.YangMills.WeakGauss.weakGauss_universal_lower_bound
#check @Gromov.Physics.YangMills.WeakGauss.nearFlatGaussCostTarget
#print axioms Gromov.Physics.YangMills.WeakGauss.nearFlatGaussCostTarget
#check @Gromov.Physics.YangMills.WeakGauss.nearFlatGaussCostTarget_std
#print axioms Gromov.Physics.YangMills.WeakGauss.nearFlatGaussCostTarget_std
#check @Gromov.Physics.YangMills.WeakGauss.nearFlatGaussCostTarget_e12
#print axioms Gromov.Physics.YangMills.WeakGauss.nearFlatGaussCostTarget_e12
