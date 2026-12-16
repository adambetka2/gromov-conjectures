# Shared tools and proof methods

We use the same local operator throughout. For $\Phi_h(f)=f^*h$ we write $L_f=d\Phi_h(f)$. An inverse $L_fR_f=1$ lets us correct metric errors. The complementary operator $1-R_fL_f$ creates infinitesimal motions that keep the metric fixed.

[Research checkpoint](CHECKPOINT.md) · [Verification](VERIFICATION.md) · [Extension audits](EXTENSIONS.md#checking-the-results) · [Open problems and prior work](FRONTIERS.md) · [Other nonlinear PDEs](PDE.md)

| Problem | Method | Where we use it |
| --- | --- | --- |
| Count independent derivatives | [Dimension bounds](Gromov/Dimensions.lean), [Spencer calculation](Gromov/Spencer.lean), [filtered symbol comparison](Gromov/Theory/README.md) | [Rigidity](../76-rigidity/README.md) and [the sharp lower bound](../77-microflexibility/Gromov/Lower.lean) |
| Convert formal identities into a local inverse | [Rank variation](Gromov/Pencil.lean), [selection of minors](Gromov/Selection.lean), [multipliers](Gromov/Multiplier.lean) | [Euclidean construction](../77-microflexibility/PROOF.md) and [curved adjoint](../42-curved-targets/Gromov/Curved/CONORMAL.md) |
| Exclude exceptional derivatives | [Prime separation](Gromov/Prime.lean), [field extensions](Gromov/Extension.lean), [conormal estimates](Gromov/Conormal.lean), [avoidance](Gromov/Avoid.lean) | [Density on a manifold](../77-microflexibility/Gromov/Density.lean) |
| Pass from infinitesimal motions to actual families | [Bending and repair](Gromov/Bendings/README.md), [short lifting](../77-microflexibility/Gromov/Lifting/README.md) | [Families of inequivalent realizations](../77-multiplicity/Gromov/Freedom/Multiplicity.lean) |
| Relate 76, 77 and 42 | [Fix one patch and move another](Gromov/Unification/README.md), [count local bending derivatives](../77-multiplicity/Gromov/Freedom/Density.lean) | [Comparison through the dimension threshold](../77-multiplicity/Gromov/Freedom/Threshold.lean) |

## Working with Lean

From the repository root we run `./bootstrap.sh` on a fresh checkout. We use `lake build` for the base theorem and the command below for the main [entry points](../lakefile.toml).

```sh
lake build Gromov Gromov.Curved Gromov.Rigidity Gromov.Lifting \
  Gromov.Freedom Gromov.Theory Gromov.Bendings Gromov.Unification \
  Gromov.CurvedNonlinear Gromov.Lorentz Gromov.EqualMetrics \
  Gromov.Physics Gromov.LocalDecomp HigherOrderPDE YMMassGap
```

We keep the regional draft separate from the curved entry point. We check it with `lake build Gromov.Curved.Region.Program`.

For exported proof checks we use [`./verify.sh`](../verify.sh) for the base and [`./verify-module.sh`](../verify-module.sh) with one of `Curved`, `Rigidity`, `Lifting`, `Freedom`, `Theory`, `Bendings`, `Unification`, `CurvedNonlinear`, `Lorentz`, `EqualMetrics`, `Physics`, `LocalDecomp`, `HigherOrderPDE` or `YMMassGap`.

### Additional results

Run `sh tools/check-integration.sh` to build and import the [extension modules together](Integration.lean). The check asks Lean to identify the two all-points predicates by definitional equality and use each proof with the other's statement. Each replay command below runs the statement audit, checks the listed roots for extra axioms and replays the export. Run them one at a time on memory-constrained machines.

| Topic | Run with `sh tools/` followed by the script name |
| --- | --- |
| [Curved metrics](../42-curved-targets/README.md) | `verify-next42.sh`, `verify-analytic.sh`, `verify-convergence.sh`, `verify-extension.sh`, `verify-eleven.sh` |
| [Lorentzian embedding](../local-and-decomp/Gromov/LocalDecomp/SpacetimeGerm.lean) | `verify-spacetime-germ.sh` |
| [Second-order metric data](../higher-order-pde/AXIS.md) | `verify-allpoints.sh`, `verify-alldimensions.sh`, `verify-axis.sh` |
| [Differential Waring formulas](../higher-order-pde/BOUNDS.md) | `verify-exact-waring.sh`, `verify-cone-waring.sh`, `verify-bounds-waring.sh` |
| [Einstein corrections](SHRINKING.md) | `verify-augmented.sh`, `verify-flat-correction.sh`, `verify-transition.sh`, `verify-weakconstraint.sh` |
| [Costs and observations](FREEDOM.md) | `verify-projected.sh`, `verify-costlaw.sh`, `verify-nonlinearcost.sh`, `verify-prescribe.sh`, `verify-antipodal.sh`, `verify-observation.sh` |
| [Yang–Mills constraints](../physics-constraints/README.md) | `verify-weak-gauss.sh`, `verify-prolonged.sh` |
| [Transfer and survival](ym-crossover/README.md) | `verify-crossover.sh`, `verify-survival.sh`, `verify-excitation.sh` |
