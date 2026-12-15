# Extensions of the Euclidean theorem

[Gromov's survey, item 42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42) · [Short lifting, pp. 51–52](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=51) · [Original theorem](../77-microflexibility/README.md) · [PDE directions](PDE.md) · [Conjectures and prior work](FRONTIERS.md)

Write $s_n=n(n+1)/2$ and assume $n>0$. The inversion and lifting results use $q>s_n$. The rigidity results use $q<s_n$.

| Question | Lean result | Precise scope |
| --- | --- | --- |
| Can a local isometric homotopy be extended for a common short time? | [`Lifting.parametric`](../77-microflexibility/Gromov/Lifting/Conclusion.lean) | Yes for compact parameter spaces, regular Euclidean sections and common open representatives. The change is supported in a fixed compact set. |
| Can an infinitesimal isometric bending be integrated? | [`Formal.bending`](../77-microflexibility/Gromov/Lifting/Formal.lean) and [`Bending.generic`](../77-microflexibility/Gromov/Lifting/Velocity.lean) | Formal series to every order on the allowed manifolds. [Actual short paths on those manifolds](Gromov/Bendings/Manifold.lean) for compact families of velocities at regular maps with a common compact support bound. |
| Which velocities are possible? | [Bendings.strong76](Gromov/Bendings/Below.lean) and [Paths.iff_path](Gromov/Bendings/Necessary.lean) | Below the threshold the kernel consists locally of ambient Killing fields. Above it the compactly supported kernel gives exactly the smooth compactly supported initial velocities. [Local velocities](Gromov/Bendings/README.md) can be realized near any prescribed compact set. |
| Is the metric operator generically infinitesimally invertible in a curved ambient space? | [Conormal.Reorder.range42](../42-curved-targets/Gromov/Curved/Reorder/Range.lean), [ten_fifty_six](../42-curved-nonlinear/Gromov/CurvedNonlinear/TenFiftySixFull.lean#L33) and [proof guide](../42-curved-targets/Gromov/Curved/Reorder/README.md) | For all allowed $M,N$ and every smooth nondegenerate target metric of any signature, yes when $r=q-s_n>0$ and $n\le10$, $n\le3r+5$ or $n\le\min(4r+3,3r+8)$. Examples include $9\to46$, $15\to123$ and $19\to194$. |
| Which curved targets work in all dimensions above threshold? | [Background.manifold](../42-curved-targets/Gromov/Curved/Background/Manifold.lean) and [sharp_background](Gromov/Unification/Background.lean) | A [common algebra of connection functions](../42-curved-targets/Gromov/Curved/Background/README.md) suffices. For example, $h=(2+\sin y_1)I$ on $\mathbb R^q$ works even at $10\to56$. |
| Can coordinate inverses be combined on arbitrary manifolds? | [Atlas.local_to_global](../42-curved-targets/Gromov/Curved/AtlasReduction.lean) | Yes given the uniform finite order and local density and inversion hypotheses of `Atlas.Coordinate`. |
| Can the Euclidean inverse be transferred in higher dimensions? | [`projective`](../42-curved-targets/Gromov/Curved/Projective.lean) and [`Round.hemisphere`](../42-curved-targets/Gromov/Curved/Hemisphere.lean) | Yes for a class of metrics on $\mathbb R^q$ admitting a specified projective cancellation. This includes the open round hemisphere in central projection coordinates. |
| Can the connection enter directly, beyond that cancellation? | [`Poly.manifold`](../42-curved-targets/Gromov/Curved/Manifold.lean) | Yes for every allowed source $M^n$ and target $\mathbb R^q$ with polynomial Christoffel symbols in the chosen coordinates. [`Exponential.four`](../42-curved-targets/Gromov/Curved/Exponential.lean) verifies $h=e^{y_1}I$ for $n=2, q=4$, including the failure of the scalar cancellation. [`Poly.generic_rule`](../42-curved-targets/Gromov/Curved/Generic.lean) also treats arbitrary polynomial zeroth-order corrections depending on the value and first derivatives. |
| Does the proof settle all of item 42? | [Unification.remaining42](Gromov/Unification/Background.lean) | After the [proof at $10\to56$](../42-curved-nonlinear/Gromov/CurvedNonlinear/TenFiftySixFull.lean#L33), the **open cases here** require metrics outside the chart criterion and $n\ge11$, $1\le r\le\lfloor(n-6)/3\rfloor$, $n>\min(4r+3,3r+8)$. |
| What happens below the threshold? | [Rigidity.cartan](../76-rigidity/Gromov/Rigidity/Manifold.lean) and [Unification.dichotomy](Gromov/Unification/Threshold.lean) | For $q<s_n$, generic Euclidean immersions are locally rigid up to ambient motions. The [connected version](Gromov/Unification/README.md) compares rigidity below with motion above. |
| How much freedom does an inverse give? | [Freedom.density](../77-multiplicity/Gromov/Freedom/Density.lean) and [Freedom.unified_background](../77-multiplicity/Gromov/Freedom/Threshold.lean) | In curved or flat targets the localized bending derivatives have asymptotic dimension $q-s_n$ per derivative index wherever the inverse exists. For regular Euclidean maps above the threshold [actual velocities give the same spans](../77-multiplicity/README.md). |
| How many realizations of one metric? | [Freedom.multiplicity](../77-multiplicity/Gromov/Freedom/Multiplicity.lean) | On a nontrivial connected source admitting an immersion, generic Euclidean immersions have uniqueness up to ambient motion below the threshold and arbitrarily large finite parameter cubes of pairwise noncongruent realizations above it, localized in any nonempty proper open region. |
| Is the strict inequality necessary in the universal curved problem? | [Unification.necessary42](Gromov/Unification/Ambient.lean) | Yes. It follows by restricting the assertion to the Euclidean target. |

The [specialization theorem](../42-curved-targets/Gromov/Curved/Degeneration/README.md) shows that a failure of item 42 would require infinitely many new, independent target equations on specializing every minimal component under an exceptional prime. The [dilation test](../42-curved-targets/Gromov/Curved/Dilation/README.md) reduces the persistent alternative to survival of one universal multiplier at the flat connection. The [sufficient criterion](../42-curved-targets/Gromov/Curved/Degeneration/Consequence.lean) for arbitrary targets remains open.

The [curved nonlinear extension](../42-curved-nonlinear/Gromov/CurvedNonlinear/TenFiftySixFull.lean#L33) closes $10\to56$. The [remaining range](../42-curved-targets/README.md#what-remains) starts at $11\to67$. [Necessary conditions for failure](../42-curved-targets/Gromov/Curved/Coisotropic/README.md) force a two-dimensional symbol kernel in both cases. At $9\to46$ the [coupled bracket calculation](../42-curved-targets/Gromov/Curved/Coupled/README.md) shows that a failure requires a persistent component. The [nilpotence bound](../42-curved-targets/Gromov/Curved/Torsion/README.md) forces an invertible bracket matrix and a local nilpotence index of at least three. A [unique common root](../42-curved-targets/Gromov/Curved/Orbit/README.md) then allows the [opposite square bound](../42-curved-targets/Gromov/Curved/Layer/README.md), excluding that failure. The [projective ratio argument](../42-curved-targets/Gromov/Curved/Mixed/README.md) closes $8\to37$ by following the kernel through a rank jump. The [four-row proof](../42-curved-targets/Gromov/Curved/Overlap/README.md) uses interactions shared by pairs of normal rows to reach $11\to68$ and a wider range. The [two-parameter limit](../42-curved-targets/Gromov/Curved/Pencil/README.md#why-a-third-parameter-fails) is sharp for the three-by-two bracket test. The [first differentiated determinant test](../42-curved-targets/Gromov/Curved/MinorLimits.lean) fails identically for both $3\to7$ and $3\to8$. The [conormal argument](../42-curved-targets/Gromov/Curved/CONORMAL.md) covers both, using a second lift in the former case. Its order is proved finite, with no numerical estimate. [Minor.sharp_manifold](../42-curved-targets/Gromov/Curved/MinorSharp.lean) supplies a low-order alternative for $q\ge s_n+n+\lfloor(n-2)/2\rfloor$. The [surface proof](../42-curved-targets/Gromov/Curved/SURFACES.md) gives another route to $2\to4$.

[Parametric proof guide](../77-microflexibility/Gromov/Lifting/README.md) · [Curved metrics, derived equations and obstructions](../42-curved-targets/README.md)

## Checking the results

The first seven modules include a [guide to the common techniques](Gromov/Theory/README.md). Their imports leave the original Euclidean theorem unchanged. The [base verification](VERIFICATION.md) records the original layout. We retained the Lean module names when we moved the files.

Use the pinned Lean nightly in the bootstrapped project. From the repository root run

```sh
./verify-module.sh Lifting
./verify-module.sh Curved
./verify-module.sh Theory
./verify-module.sh Rigidity
./verify-module.sh Unification
./verify-module.sh Bendings
./verify-module.sh Freedom
```

The audits print the definitions and the logical dependencies of the selected theorems. Only theorem roots are exported. The script rechecks the export with the paranoid Lean kernel, con-leche, con-ron and the default Lean kernel. Declaration counts include dependencies and overlap between exports.

The table records completed replays before the folder move. The curved row covers the background metric theorem. The current [curved audit](../42-curved-targets/Gromov/Curved/Audit.lean) includes 36 additional roots for the scalar relation. We paused that larger replay. See the [checkpoint](CHECKPOINT.md).

| Module | Audited roots | Replayed declarations | Result |
| --- | ---: | ---: | --- |
| [Lifting](../77-microflexibility/Gromov/Lifting/Audit.lean) | 11 | 60,073 | All four accepted |
| [Curved](../42-curved-targets/Gromov/Curved/Audit.lean) | 776 | 69,848 | All four accepted |
| [Theory](Gromov/Theory/Audit.lean) | 11 | 32,563 | All four accepted |
| [Rigidity](../76-rigidity/Gromov/Rigidity/Audit.lean) | 18 | 57,734 | All four accepted |
| [Unification](Gromov/Unification/Audit.lean) | 29 | 70,051 | All four accepted |
| [Bendings](Gromov/Bendings/Audit.lean) | 43 | 65,570 | All four accepted |
| [Freedom](../77-multiplicity/Gromov/Freedom/Audit.lean) | 36 | 70,376 | All four accepted |

The runs used Lean 4.38.0-nightly-2026-12-13. The exports report only `propext`, `Classical.choice` and `Quot.sound`. A kernel accepts a derivation relative to the written definitions. Review of scope, fidelity to the intended questions and novelty is independent of that check.

## Integration check · 15 December 2026

We built all [fourteen entry points](README.md#working-with-lean) together and ran the twelve audits below with warnings treated as errors.

| Module | Statement checks | Theorem roots |
| --- | ---: | ---: |
| `CurvedNonlinear` | [20](../42-curved-nonlinear/Gromov/CurvedNonlinear/StatementAudit.lean) | [122](../42-curved-nonlinear/Gromov/CurvedNonlinear/Audit.lean) |
| `Lorentz` | [18](../lorentzian-lifting/StatementAudit.lean) | [8](../lorentzian-lifting/Gromov/Lorentz/Audit.lean) |
| `EqualMetrics` | [14](../78-equal-metrics/StatementAudit.lean) | [10](../78-equal-metrics/Gromov/EqualMetrics/Audit.lean) |
| `Physics` | [25](../physics-constraints/StatementAudit.lean) | [46](../physics-constraints/Gromov/Physics/Audit.lean) |
| `LocalDecomp` | [28](../local-and-decomp/StatementAudit.lean) | [58](../local-and-decomp/Audit.lean) |
| `HigherOrderPDE` | [40](../higher-order-pde/StatementAudit.lean) | [49](../higher-order-pde/Audit.lean) |
| **Total** | **145** | **293** |

We replayed two exports with their dependencies. The statement checks covered 49,405 declarations and the theorem roots covered 81,344. These counts overlap. Lean’s paranoid kernel, con-leche, con-ron and the default Lean kernel accepted both exports. Each used only `propext`, `Classical.choice` and `Quot.sound`.
