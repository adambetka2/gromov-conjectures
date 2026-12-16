# Local openness and short lifting for curved targets

Lean 4 formalization (`Gromov.CurvedNonlinear`) extending `42-curved-targets` and `de-leo-openness` (`Machine.lean`, `Rounds.lean`, `Localized.lean`).

The [smooth extensions](Gromov/CurvedNonlinear/Next42/README.md) include $12\to80$ and $16\to139$. Our [compact analytic result](Gromov/CurvedNonlinear/Analytic.lean) covers every $n\ge1$ and $q>n(n+1)/2$ under the [atlas hypothesis](../42-curved-targets/Gromov/Curved/Analytic/README.md). For general smooth targets $11\to67$ remains open. Run `sh tools/verify-next42.sh` and `sh tools/verify-analytic.sh` from the repository root for these extensions.

## Modules

- [`Statement.lean`](Gromov/CurvedNonlinear/Statement.lean): Public definitions for arbitrary-signature smooth curved-target local openness (`CurvedLocallyOpen`), parametric short homotopy lifting (`CurvedLifts`), smooth second-order Taylor remainder (`curvedRemainder`), sharpened derivative loss (`sharpLoss k m`), and denominator-margin / pole-order predicates (`poleOrder`, `systemPole`, `DenomMargin`).
- [`StatementAudit.lean`](Gromov/CurvedNonlinear/StatementAudit.lean): Independent validation of all new public definitions against Mathlib (`ContMDiff`, `mfderiv`, `IsOpenMap`, strong Whitney topology, Euclidean recovery, Lorentzian Minkowski pseudo-metric).
- [`Taylor.lean`](Gromov/CurvedNonlinear/Taylor.lean): Smooth second-order curved Taylor remainder bound `‖Φ_h(X + Y) - Φ_h(X) - L_X Y‖_k ≤ C ‖Y‖_{k+1}²` for arbitrary-signature smooth target metrics `h`.
- [`SharpClock.lean`](Gromov/CurvedNonlinear/SharpClock.lean): The [proved estimates](Gromov/CurvedNonlinear/Quantitative.lean#L32) give `sharpLoss k m < 29m + 89` for `k + 1 ≤ m` and `3 * sharpLoss k m ≤ 7m + 24k + 105` for `3k + 8 ≤ m`. These are sufficient regularity bounds.
- [`CurvedMachine.lean`](Gromov/CurvedNonlinear/CurvedMachine.lean): Curved compact-support Nash-Moser solver (`curved_localized`) and sharpened flat localized inversion (`flat_localized_sharp`).
- [`Quantitative.lean`](Gromov/CurvedNonlinear/Quantitative.lean): Explicit pole-control estimates (`recipe_opNorm_bound`, `linearized_correction_cost`, `safe_jet_radius`, `quantitative_curved_inversion`, `quantitative_plan_inversion`) bounding inverse operator norm, correction cost, and attainable metric-neighborhood radius as explicit polynomials in `1 / |b(j^L X)|` near a singular configuration.
- [`CurvedOpen.lean`](Gromov/CurvedNonlinear/CurvedOpen.lean): Global curved smooth local openness (`curved_locally_open`) via `Rounds` chart-by-chart patching.
- [`CurvedLifting.lean`](Gromov/CurvedNonlinear/CurvedLifting.lean): Parametric curved Nash-Moser iteration and short homotopy lifting (`curved_lifts_localClass`, `curved_open_and_lifts_of_generic_inverts`, `curved_lifts_compact`).
- [`Cases.lean`](Gromov/CurvedNonlinear/Cases.lean): Upgrades all proved Gromov 42 cases to `CurvedLocallyOpen ∧ CurvedLifts` (`n ≤ 9` including `9 → 46`, all `Reorder.range42` ranges, `FreeMap`, and all `FiniteAlgebra` / `FiniteMetric` / periodic metrics in every dimension `q > slots n`, including `10 → 56`).
- [`SyzygyFlat.lean`](Gromov/CurvedNonlinear/SyzygyFlat.lean): Flattening-surviving universal adjoint syzygies (`Syzygy.SymbolAt (Dilation.zeroPrime n q)`):
  - General Cramer rank-preservation theorem (`symbolAt_zeroPrime_of_minor`);
  - Symbolic universal flat-surviving syzygy for all `n ≥ 1, q ≥ slots n + n` (`symbolAt_zeroPrime_of_ge_slots_add_n`);
  - Kernel-verified first non-free `q = slots n + 1` surviving syzygy at `2 → 4` (`symbolAt_zeroPrime_two_four`, `flat_lift_two_four`, `no_persistent_two_four`);
  - Explicit homogeneous cubic flat-adjoint injectivity `ker(K_m) = 0` for all `n ≥ 1, m : ℕ` (`cubic_flat_adjoint_injective`).
- [`TenFiftySix.lean`](Gromov/CurvedNonlinear/TenFiftySix.lean): Loss-4 foundation for `10 → 56` (`prescribe4`, `Five`, `Free5`, `Five.joint`, kernel-verified `ℙ¹` `Layer` annihilation `layer_killed_loss4`, and `no_symplectic_isotropic_residual4`).
- [`SymbolPairEquiv.lean`](Gromov/CurvedNonlinear/SymbolPairEquiv.lean), [`SymbolPairClass.lean`](Gromov/CurvedNonlinear/SymbolPairClass.lean), [`BranchPCert.lean`](Gromov/CurvedNonlinear/BranchPCert.lean), & [`PersistentTenFiftySix.lean`](Gromov/CurvedNonlinear/PersistentTenFiftySix.lean): Unconditional persistent-component exclusion (`no_persistent_ten_fifty_six : ¬Coisotropic.Persistent 10 56`) and flat-multiplier lift (`dilation_lift_ten_fifty_six : Dilation.Lift 10 56`).
- [`MovingM1.lean`](Gromov/CurvedNonlinear/MovingM1.lean): Unconditional varying-ratio exclusion (`no_moving_ten_fifty_six`) at `loss = 4, 10 ≤ n`.
- [`MovingM2Cert.lean`](Gromov/CurvedNonlinear/MovingM2Cert.lean), [`MovingM2R3.lean`](Gromov/CurvedNonlinear/MovingM2R3.lean), & [`MovingM2.lean`](Gromov/CurvedNonlinear/MovingM2.lean): Kernel-verified normal-form certificates (`B1b`, `B2b`, `Brk2`, coprime `Blam λ` pair), `GL₃`-covariant `R3Ex` witness symmetry (`B4c`), square-root-only `GL₃` classification, and complete stationary-ratio exclusion (`no_stationary_ten_fifty_six`) at `loss = 4, 10 ≤ n`.
- [`MovingTenFiftySix.lean`](Gromov/CurvedNonlinear/MovingTenFiftySix.lean) & [`TenFiftySixFull.lean`](Gromov/CurvedNonlinear/TenFiftySixFull.lean): Complete moving-prime exclusion (`no_displacement_loss4`, `ten_fifty_six_persistent_only`) and the full unconditional proof of Gromov Item 42 at `10 → 56` (`ten_fifty_six : Gromov.Curved.Case42 10 56`, `curved_nonlinear_ten_fifty_six : NonlinearCase42 10 56`, `curved_nonlinear_ten_fifty_six_compact`, `dilation_lift_ten_fifty_six`).
- [`Audit.lean`](Gromov/CurvedNonlinear/Audit.lean): Axiom audit across all main theorems.

## Verification

From the repository root:

```sh
LEAN_NUM_THREADS=2 lake build CurvedNonlinear
LEAN_NUM_THREADS=2 lake env lean --root=42-curved-nonlinear 42-curved-nonlinear/Gromov/CurvedNonlinear/StatementAudit.lean
LEAN_NUM_THREADS=2 lake env lean --root=42-curved-nonlinear 42-curved-nonlinear/Gromov/CurvedNonlinear/Audit.lean
./verify-module.sh CurvedNonlinear
```
