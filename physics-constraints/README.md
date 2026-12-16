# Physics Constraints (`Gromov.Physics`)

Lean 4 formalization of compactly supported local right-invertibility, exact nonlinear localized constraint perturbations, and quantitative symmetry blow-up bounds for underdetermined geometric PDEs, extending the repository's formal-adjoint inversion and Fourier-free Nash–Moser engine.

## Extensions

- [Augmented recovery](../tools/VACUUM.md) gives a vacuum example where the original rank test fails. [Flat correction](Gromov/Physics/Einstein/FlatCorrection/Statement.lean) handles the ten flat obstruction moments.
- We combine them to prove the [sharp cost on a shrinking ball](../tools/SHRINKING.md), classify [source-dependent costs](../tools/THREE.md), and solve the [nonlinear weak constraints](../tools/NONLINEAR.md) for small data.
- [Prescribing a curvature projection](../tools/FREEDOM.md) gives an infinite-dimensional family of solutions and an exact limitation on finite continuous observations.
- [Second covariant derivatives of curvature](Gromov/Physics/YangMills/Prolonged.lean) extend the Gauss-law rank criterion. The enlarged Gram matrix has determinant $10656$ at the origin of the cubic example where the earlier determinant vanishes. Nonzero curvature by itself still permits a reducible counterexample.
- [Weak Gauss law on the unit three-ball](Gromov/Physics/YangMills/WeakGauss/Statement.lean) has exactly three constant color obstructions at the flat $SU(2)$ connection. For $A=(0,\varepsilon x_0 e_1,\varepsilon x_0 e_2)$ with independent axes, the infimum of the $H^1_0$ norm for a fixed source with nonzero total charge is of order $1/\lvert\varepsilon\rvert$ as $\varepsilon\to0$. Zero-charge sources have a uniformly bounded solver.
- The [Yang–Mills library](../ym-mass-gap/README.md) separates classical Gauss-law results from quantum transfer estimates.

## Module Structure

- **`Gromov/Physics/Core/`**:
  - `Calculus.lean`, `Geometry.lean`, `Divergence.lean`, `Green.lean`, `Variation.lean`, `JetGeometry.lean`: Coordinate-patch Riemannian calculus, Christoffel symbols, curvature tensors, covariant divergence, Green's identities, exact first-variation identities, and jet-bundle smoothness.
  - `DiffOp.lean`: General 2nd-order matrix differential operators (`DiffOp2`) and exact formal $L^2$-adjoints with respect to $dx$ and $d\mu_g$.
  - `NashMoser.lean`: Generalized compactly supported Fourier-free Nash–Moser engine (`GenOp`, `GenMachine`, `GenBatch`) supporting arbitrary state/target spaces, arbitrary finite-order differential operators (`DiffOp2Jet`), and uniform estimates across compact parameter families.
- **`Gromov/Physics/YangMills/`** (cf. Oh–Tataru, `arXiv:1709.08604`):
  - `Defs.lean`: Metric Lie algebras, Gauss constraint $D_A^* E$, formal adjoint $D_A$, curvature $F_A$, irreducibility and infinitesimal irreducibility.
  - `Inverse.lean`: Necessary condition (`ym_compact_right_inverse_implies_irreducible`), algebraic left inverse via curvature/covariant-derivative Gram matrix (`ymLeftInv_apply`), compactly supported right inverse (`ymRightInv_solves`), openness, and density witness for $\mathfrak{su}(2)$.
  - `Nonlinear.lean`: Exact one-shot nonlinear localized Gauss-law correction (`ym_nonlinear_localized_correction`), vacuum restoration (`ym_nonlinear_gauss_restoration`), $C^2$-open stability, and uniform compact-family control (`ym_nonlinear_localized_family`).
- **`Gromov/Physics/ScalarCurvature/`** (cf. Corvino–Eichmair–Miao, `arXiv:1211.6168`):
  - `Defs.lean`: Scalar curvature $R(g)$, linearized operator $L_g$, formal adjoint $L_g^*$ (static potentials), non-staticity.
  - `Inverse.lean`: Necessary condition (`scalar_compact_right_inverse_implies_nonStatic`), prolongation connection and curvature Gram matrix (`scalar_prolongation_identity`, `scalarLeftInv_apply`), compactly supported right inverse (`scalarRightInv_solves`), openness, and explicit 3D non-static witness (`nonStaticWitness3_nonStaticJet`).
  - `Nonlinear.lean`: Exact nonlinear localized scalar-curvature perturbations (`scalar_localized`) and uniform control on compact families of non-static metrics (`scalar_localized_family`) via `GenMachine`.
- **`Gromov/Physics/Einstein/`** (cf. Beig–Chruściel–Schoen, `arXiv:gr-qc/0403042`):
  - `Defs.lean`: Einstein constraint map $\Phi(g, K) = (\mathcal{H}(g, K), \mathcal{J}(g, K))$, linearization $D\Phi_{(g,K)}$, formal adjoint $D\Phi_{(g,K)}^*$ (KIDs / Killing Initial Data).
  - `Inverse.lean`: Necessary condition (`einstein_compact_right_inverse_implies_noKID`), full Beig–Chruściel KID prolongation connection and curvature Gram matrix (`kid_prolongation_identity`, `einsteinLeftInv_apply`), compactly supported right inverse (`einsteinRightInv_solves`), openness, and explicit 3D no-KID witness (`kidWitnessK3_noKIDJet`).
  - `Nonlinear.lean`: Exact nonlinear localized Einstein constraint perturbations (`einstein_localized`), vacuum restoration (`einstein_localized_vacuum_restoration`), and uniform compact-family control (`einstein_localized_family`) via `GenMachine`.
  - `Blowup.lean`: Quantitative symmetry blow-up bounds: Gram determinant vanishing and Lipschitz decay at KIDs (`kidGram_det_eq_zero_of_isKID`, `kidGram_det_lipschitz_at_symmetry`), universal $L^2$-orthogonality (`kidPairing_linEinstein_eq_zero`), $\Omega(d^{-1})$ linear lower bound and divergence for a fixed source with nonzero KID pairing (`einstein_linear_blowup_inv_d`, `einstein_linear_cost_tendsto_top`), universal nonlinear lower bound $\min(\Omega(d^{-1}), \Omega(\sqrt{c}))$ and exact-symmetry barrier (`einstein_nonlinear_blowup_min_bound`, `einstein_nonlinear_symmetric_barrier`), and a separate $O((\det G_{\text{KID}})^{-3})$ pointwise constructive upper bound on compact jet sets (`einsteinRightInv_cost_upper_bound`, `einsteinRightInv_cost_upper_bound_delta`).
- **`StatementAudit.lean`** & **`Gromov/Physics/Audit.lean`**: Independent Mathlib-level definition audit and full `#print axioms` verification.

## Scope of the original Einstein result

The [local correction theorem](Gromov/Physics/Einstein/Nonlinear.lean#L1556) assumes a [positive Gram determinant](Gromov/Physics/Einstein/Defs.lean#L176) throughout the correction region. The [implication proved here](Gromov/Physics/Einstein/Inverse.lean#L1572) runs from that condition to the absence of nonzero Killing initial data on an open region. The [3D witness](Gromov/Physics/Einstein/Inverse.lean#L2349) tests the determinant on unconstrained data. At the origin its Hamiltonian constraint is $(1+2+4)^2-(1^2+2^2+4^2)=28$. [Vacuum restoration](Gromov/Physics/Einstein/Nonlinear.lean#L1648) requires a sufficiently small, supported residual.

## Verification

```sh
LEAN_NUM_THREADS=1 lake build Gromov.Physics
lake env lean --root=physics-constraints physics-constraints/StatementAudit.lean
lake env lean --root=physics-constraints physics-constraints/Gromov/Physics/Audit.lean
./verify-module.sh Physics
```
