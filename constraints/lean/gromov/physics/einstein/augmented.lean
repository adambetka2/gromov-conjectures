module

public import gromov.physics.einstein.augmented.statement
public import gromov.physics.einstein.augmented.diff_op3
public import gromov.physics.einstein.augmented.recovery
public import gromov.physics.einstein.augmented.nonlinear
public import gromov.physics.einstein.augmented.vacuum_example
public import gromov.physics.einstein.augmented.vacuum_identities

/-!
# Augmented Einstein Constraint Recovery Beyond Vanishing Curvature Gram Determinant

Entry point `Gromov.Physics.Einstein.Augmented` extending `Gromov.Physics.Einstein` to 3D
Riemannian initial-data backgrounds `(g, K)` where the original KID tractor curvature Gram
determinant `det (kidGram g K x)` vanishes (`NoKIDJet` fails), by adjoining the
`x`-differentiated prolongation block `(∂_x F + F M_x) W = ∂_x B - F S_x`.

## Module Architecture
- `Gromov.Physics.Einstein.Augmented.Statement`: exact definitions (`DiffOp3`, `kidIdxEquiv3`,
  `origStack3`, `diffStack3`, `augStack3`, `augMinor3`, `AugNoKIDJet`, `augCurvOp`,
  `augDiffCurvOp`, `augStackOp`, `augMinorOp`, `augStateRecoverOp`, `augLeftInv`, `augLeftInvH`,
  `augRightInv`, concrete vacuum family `vacPatch3`/`vacK3`/`vacRows`/`vacDetPoly`/`vacK3Global`)
  and target propositions (`TargetSources`, `TargetLinearRecovery`, `TargetLinearRightInverse`,
  `TargetNonlinearLocalizedOn`, `TargetVacuumApplication`).
- `Gromov.Physics.Einstein.Augmented.DiffOp3`: full variable-coefficient order-`≤ 3` differential
  operator algebra and exact formal `L²(dx)`-adjoint (`DiffOp3.adj_integral_on`,
  `DiffOp3.transpose_left_inverse_integral`).
- `Gromov.Physics.Einstein.Augmented.Recovery`:
  - **Sources**: sign check (`kidCurvOp_sign_check`: `kidCurvOp_apply` computes `-F_{mk} W` while
    `augCurvOp_apply` computes `+F_{mk} W = B_{mk}`), `augDiffCurvOp_apply`, `augStackOp_apply`,
    `augStackOp_c3_inl_zero`, `augMinorOp_apply`, `targetSources_proved`.
  - **Linear Recovery**: `augStateRecoverOp_apply`, `augLeftInv_apply`, `augLeftInv_c3_inl_zero`,
    `augNoKIDJet_implies_noKIDOn`, `isOpen_augNoKIDJet`, `targetLinearRecovery_proved`.
  - **Transpose & Linear Right Inverse**: `augLeftInv_adj_c3_inl_zero`, `augRightInv_symm`,
    `augRightInv_off`, `augRightInvH_eq_diffOp2` (order `≤ 2` in `h`), `augRightInvH_congr_jet2`,
    `augRightInvK_congr_jet3` (order `≤ 3` in `k`), `augRightInv_solves`,
    `targetLinearRightInverse_proved`.
- `Gromov.Physics.Einstein.Augmented.Nonlinear`: jet-level right-inverse machine (`Order 7` in
  background `(g, K)`, `Order 3` in source `(ρ, J)`), patch-local nonlinear localization
  (`aug_einstein_localized_on`, `targetNonlinearLocalizedOn_proved`,
  `aug_einstein_localized_vacuum_restoration_on`, `aug_einstein_localized_family_on`), and global
  nonlinear localization (`aug_einstein_localized`, `aug_einstein_localized_vacuum_restoration`,
  `aug_einstein_localized_family`).
- `Gromov.Physics.Einstein.Augmented.VacuumExample`: concrete 3D vacuum family `(I, vacK3 t)` on
  `vacPatch3 = {x | -1 < x 0}`: vacuum constraints (`vacK3_vacuum`), exact symbolic minor &
  determinant `96 (3 t² + 11) (t⁴ + 9 t² + 12)` at `0` for rows `[1,2,3,9,11,19,32,33,39,41]`
  verified from the actual KID connection (`augMinor3_vacK3_zero_eq`, `vacK3_augMinor_at_zero_det`),
  exact rank `6` of the original 30×10 stack and vanishing `kidGram` determinant at `t = 0, x = 0`
  (`vacK3_origStack_rank_six_at_zero`, `vacK3_kidGram_det_zero_at_zero`,
  `vacK3_not_noKIDJet_at_zero`), common neighborhood for `|t| ≤ 1` (`vacK3_common_neighborhood`),
  `targetVacuumApplication_proved`, linear & nonlinear local-germ applications
  (`vacK3_linear_right_inverse_common`, `vacK3_nonlinear_family_germ`), and global cutoff
  extension (`vacK3Global_properties`, `vacK3_nonlinear_family_global`).
- Standalone audits (not imported by library): `augmented/statement_audit.lean` and
  `augmented/audit.lean`.
-/
