module

public import gromov.physics.yang_mills.prolonged.statement
public import gromov.physics.yang_mills.prolonged.diff_op3
public import gromov.physics.yang_mills.prolonged.recovery
public import gromov.physics.yang_mills.prolonged.covariance
public import gromov.physics.yang_mills.prolonged.witnesses

/-!
# Second Covariant Derivative Recovery for the Yang–Mills Gauss Law

Entry point `Gromov.Physics.YangMills.Prolonged` extending `Gromov.Physics.YangMills` beyond
vanishing first-order curvature Gram determinant `det (ymGram L A x) = 0` by adjoining the second
covariant curvature derivative `D_s D_r F_{mk}` (`ymCurvatureDeriv2`, `ymGram2`,
`YMProlongedIrreducible`).

## Module Architecture
- `Gromov.Physics.YangMills.Prolonged.Statement`: exact definitions (`DiffOp3`, `ymCurvatureDeriv2`,
  `ymGram2`, `YMProlongedIrreducible`, `ymCurvDeriv2Op`, `ymGram2Op`, `ymLeftInv2`, `ymRightInv2`,
  `YMGaugeTransform`, concrete 3D cubic witness `ymCubicConn`/`ymCubicWitness`, non-flat reducible
  counterexample `ymReducibleConn`/`ymReducibleWitness`) and the six target propositions
  (`TargetInhomogeneousIdentity`, `TargetCovariance`, `TargetLinearRightInverse`,
  `TargetCubicWitness`, `TargetReducibleObstruction`, `TargetNonlinearLocalized`).
- `Gromov.Physics.YangMills.Prolonged.DiffOp3`: self-contained variable-coefficient order-`≤ 3`
  differential operator algebra, exact formal `L²(dx)`-adjoint (`DiffOp3.adj_integral_on`,
  `DiffOp3.transpose_left_inverse_integral`), support preservation (`DiffOp3.apply_off_closed`), and
  3-jet congruence (`DiffOp3.apply_congr_jet3`).
- `Gromov.Physics.YangMills.Prolonged.Recovery`:
  - **Inhomogeneous Commutator Identities**: covariant Leibniz and commutator rules
    (`ymCovDeriv_bracket_leibniz`, `ymCovDeriv_comm`), exact recursive and expanded identities for
    `[D_s D_r F_{mk}, φ]` (`ym_curvDeriv2_bracket_identity`, `ym_curvDeriv2_expanded_identity`),
    operator evaluations (`ymCurvDeriv2Op_apply`, `ymGram2Op_apply`), and
    `targetInhomogeneousIdentity_proved`.
  - **Prolonged Gram & Transposed Order-`≤ 3` Right Inverse**: symmetry, positive semidefiniteness,
    kernel characterizations (`ymGram2_det_pos_of_ker`, `ymGram2_det_eq_zero_of_ker`), strict
    extension (`ymInfinitesimallyIrreducible_implies_prolonged`), openness
    (`isOpen_ymProlongedIrreducible`), left-inverse identity (`ymLeftInv2_apply`),
    `ymProlongedIrreducible_implies_irreducible`, support control (`ymRightInv2_off`), exact
    derivative order `≤ 3` in `ρ` (`ymRightInv2_congr_jet3`), Gauss-law right-inverse theorem
    (`ymRightInv2_solves`), and `targetLinearRightInverse_proved`.
- `Gromov.Physics.YangMills.Prolonged.Covariance`: exact adjoint-bundle gauge covariance under
  smooth orthogonal Lie-algebra-automorphism gauge transformations `YMGaugeTransform` for `D_A`,
  `ymGauss`, `F`, `D_A F`, `D_A^2 F`, `ymGram`, `ymGram2`, `det(ymGram2)` invariance,
  `YMProlongedIrreducible` invariance, all prolonged recovery operators (`ymCurvDeriv2Op`,
  `ymGram2Op`, `ymLeftInv2`), the transposed right inverse (`ymRightInv2_gauge_cov`),
  `targetCovariance_proved`, and the public spatially varying `SO(3)` rotation family `so3ZRot`.
- `Gromov.Physics.YangMills.Prolonged.Witnesses`:
  - **3D Cubic Connection Witness**: `A_0 = 0`, `A_1 = x_0 e_1`, `A_2 = x_0^3 e_2` in `su(2)` has
    `det(ymGram(0)) = 0` with 1D kernel `ℝ e_1` (`ymCubicConn_gram_zero`,
    `ymCubicConn_gram_zero_ker`, `ymCubicConn_gram_zero_det`), exact
    `det(ymGram2(0)) = 288 ‖e_1 × e_2‖² (‖e_1‖² + 36 ‖e_2‖²)` (`ymCubicConn_gram2_zero_det`),
    giving `10656` for orthonormal axes (`ymCubicWitness_gram2_zero_det`,
    `ymCubicConn_e1_e2_gram2_zero_det`), global `YMProlongedIrreducible` on all of `ℝ³`
    (`ymCubicConn_prolongedIrreducible`, `ymCubicWitness_prolongedIrreducible`),
    `ymCubicWitness_rightInv_solves`, and `targetCubicWitness_proved`.
  - **Non-Flat Reducible Counterexample**: `A_0 = 0`, `A_1 = x_0 e_0`, `A_2 = 0` has nonvanishing
    curvature `F_{01} = e_0 ≠ 0` everywhere, `det(ymGram2) = 0` everywhere
    (`ymReducibleConn_gram2_det_zero`), `¬ YMIrreducibleOn`, and admits no compactly supported smooth
    right inverse of `ymGauss` on any nonempty open set (`ymReducibleConn_obstruction`,
    `targetReducibleObstruction_proved`).
  - **Prolonged Nonlinear Localized Gauss-Law Correction**: jet-level prolongation on `Tower n 3`
    (`ymGram2Jet`, `isOpen_ymProlongedIrrJetDomain`), nonlinear localization and Gauss-law
    restoration (`ym_prolonged_nonlinear_localized_correction`,
    `ym_prolonged_nonlinear_gauss_restoration`), open `C³` neighborhood stability
    (`ym_prolonged_nonlinear_perturbation_exists`), compact parameter families
    (`ym_prolonged_nonlinear_localized_family`), `targetNonlinearLocalized_proved`, and concrete
    application to `ymCubicWitness` (`ymCubicWitness_nonlinear_perturbation_common`).
- Standalone audits (not imported by library): `prolonged/statement_audit.lean` and
  `prolonged/audit.lean`.
-/
