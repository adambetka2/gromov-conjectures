# Gromov’s conjectures and geometric PDEs in Lean 4

How far can we bend a surface without changing distances measured along it? If we change those distances a little, can we realize the new metric by moving the surface?

We study both questions for smooth maps $f\colon M^n\to N^q$ and the induced metric $\Phi_h(f)=f^*h$. A metric in dimension $n$ has $s=n(n+1)/2$ independent components. For generic Euclidean immersions we prove local rigidity below $s$ and construct a differential right inverse above $s$. At $q=s$ that inverse is impossible. The number of realizations at equality remains a separate question.

[Proof methods](#how-we-construct-local-inverses) · [From bending to Yang–Mills](tools/PROGRAM.md) · [Next questions](#next-questions) · [Build and verification](#verification) · [Gromov’s questions](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69)

## Rigidity and flexibility

We use Gromov’s numbering, including both questions numbered 77. 🟢 marks a proved statement with the scope given in its row. 🟡 marks a partial answer to a broader question.

| Question | Status | What we prove in Lean |
| --- | --- | --- |
| [76 · Cartan rigidity](76-rigidity/README.md) | 🟢 Proved | For $q<s$, a generic Euclidean immersion is [locally unique up to rigid motion](76-rigidity/Gromov/Rigidity/Manifold.lean#L83) among smooth maps inducing its metric. |
| [77 · Infinitesimal inversion](77-microflexibility/README.md) | 🟢 Proved | A [finite-order differential right inverse](77-microflexibility/Gromov/Micro.lean#L100) exists generically for $q>s$. The [lower bound](77-microflexibility/Gromov/Lower.lean#L59) excludes $q\le s$. |
| [77 · Parametric microflexibility](77-microflexibility/Gromov/Lifting/README.md) | 🟢 Proved | Compact families of regular Euclidean solutions with common open representatives admit [lifts for a common short time](77-microflexibility/Gromov/Lifting/Conclusion.lean#L124). |
| [De Leo · Smooth local openness](de-leo-openness/README.md) | 🟢 Proved | For $q>s$, the same generic family realizes [every sufficiently small smooth metric perturbation](de-leo-openness/Gromov/Joint.lean#L40). |
| [77 · Global uniqueness and multiplicity](77-multiplicity/README.md) | 🟡 Partial | On connected sources admitting an immersion, our [multiplicity theorem](77-multiplicity/Gromov/Freedom/Multiplicity.lean#L83) gives generic uniqueness for $q<s$ and arbitrarily large finite-dimensional families for $q>s$, up to Euclidean motions. |
| [42 · Curved targets with a chart criterion](42-curved-targets/Gromov/Curved/Background/README.md) | 🟢 Proved | [Generic infinitesimal inversion](tools/Gromov/Unification/Background.lean#L38) holds for $q>s$ in every source dimension $n\ge1$ and any signature under the chart criterion. |
| [42 · Compact targets with locally analytic metrics](42-curved-targets/Gromov/Curved/Analytic/README.md) | 🟢 Proved | For all $n\ge1$ and $q>s$, we obtain [one finite rule](42-curved-targets/Gromov/Curved/Analytic/Manifold.lean#L48) in any signature if at each target point the metric is analytic in some chart of the given atlas. The maps can be smooth. |
| [42 · Arbitrary smooth nondegenerate target metrics](42-curved-targets/README.md) | 🟡 Partial | We cover all $q>s$ through $n=10$ and [further ranges](42-curved-nonlinear/Gromov/CurvedNonlinear/Next42/README.md), including $12\to80$ and $16\to139$. At $11\to67$, [any failure must be persistent](42-curved-nonlinear/Gromov/CurvedNonlinear/Eleven.lean). |
| [Nonlinear lifting in curved targets](42-curved-nonlinear/README.md) | 🟢 Proved | Each proof of [`Case42 n q`](42-curved-nonlinear/Gromov/CurvedNonlinear/Cases.lean#L45) gives smooth local openness and short parametric lifting on a generic family. |

## Embeddings and geometric PDEs

| Question | Status | What we prove in Lean |
| --- | --- | --- |
| [Local isometric embeddings](local-and-decomp/README.md) | 🟢 Proved | Smooth Riemannian metric germs [embed locally](local-and-decomp/Gromov/LocalDecomp/LocalEmbed.lean#L719-L725) in $\mathbb R^{s+n}$. For surfaces $\mathbb R^4$ suffices. For generic immersions the [joint conformal inversion and openness threshold](local-and-decomp/Gromov/LocalDecomp/ConfOpen.lean#L2109) is $q\ge s$. |
| [Local spacetime embedding](local-and-decomp/Gromov/LocalDecomp/SpacetimeGerm.lean) | 🟢 Proved | Every smooth Lorentzian four-metric of signature $(3,1)$ embeds locally and isometrically in $\mathbb R^{10,1}$. [Seven successive bends](local-and-decomp/Gromov/LocalDecomp/SpacetimeGerm/Statement.lean) give the regular flat germ used in the proof. |
| [Lorentzian lifting and embeddings](lorentzian-lifting/README.md) | 🟢 Proved | Regular 4D Lorentzian immersions in $\mathbb R^{10,1}$ admit [short lifts](lorentzian-lifting/Gromov/Lorentz/LorentzianLifting.lean#L273). The [global embedding](lorentzian-lifting/Gromov/Lorentz/Algebraic.lean#L860) in $\mathbb R^{11,11}$ assumes a proper embedding into $\mathbb R^{11}$. |
| [78 · Equal metrics](78-equal-metrics/README.md) | 🟡 Partial | For $q>s$, [pairs inducing a common metric](78-equal-metrics/Gromov/EqualMetrics/Gromov78.lean#L2011) give smooth $C^0$ approximation on compact subsets of $\mathbb R^n$ and on $T^n$. |
| [75 · Weighted metrics](local-and-decomp/Gromov/LocalDecomp/Decomp75.lean) | 🟡 Partial | A regular flat germ gives a [global decomposition](local-and-decomp/Gromov/LocalDecomp/Decomp75.lean#L417) into $n+1$ weighted pullbacks. We also give [explicit rank-one decompositions](local-and-decomp/Gromov/LocalDecomp/Decomp75.lean#L1026). |
| [73–74 · Second-order openness on Euclidean space](higher-order-pde/AXIS.md) | 🟢 Proved | For $n\ge1$ and $q>s+\binom{n+3}{4}$, [two proofs](tools/Integration.lean) give one generic family on which we can correct the metric and symmetrized Hessian Gram tensor at all points, for every compact support pair. Universal existence for prescribed forms remains separate. |
| [Odd-degree differential Waring forms](higher-order-pde/EXACT.md) | 🟢 Proved | For odd $p\ge3$ we realize every smooth symmetric field on $\mathbb R^n$ using a single formula depending on position and field value. Our [dimension bounds](higher-order-pde/BOUNDS.md) give $64\le m(4,3)\le84$ for such formulas. |
| [Higher-order PDEs](higher-order-pde/README.md) | 🟢 Proved | Above the respective thresholds we correct [differential Waring forms](higher-order-pde/HigherOrderPDE/Waring/Openness.lean#L399) and [von Kármán strains](higher-order-pde/HigherOrderPDE/MongeAmpere/Openness.lean#L518) near a prescribed point. A small supported strain $e$ induces the curvature change $-C_2 e$. |
| [Geometric constraints](physics-constraints/README.md) | 🟢 Proved | Under explicit finite-jet conditions we construct localized corrections for [Yang–Mills Gauss law](physics-constraints/Gromov/Physics/YangMills/Nonlinear.lean#L78), [scalar curvature](physics-constraints/Gromov/Physics/ScalarCurvature/Nonlinear.lean#L732) and [Einstein initial data](physics-constraints/Gromov/Physics/Einstein/Nonlinear.lean#L1556). |

## Constraints and quantum fields

| Question | Status | What we prove in Lean |
| --- | --- | --- |
| [Einstein constraints at a loss of rank](tools/VACUUM.md) | 🟢 Proved | One additional curvature derivative [recovers all ten directions](physics-constraints/Gromov/Physics/Einstein/Augmented/VacuumExample.lean#L2108) on a vacuum example. At the flat background a [bounded weak solver](physics-constraints/Gromov/Physics/Einstein/FlatCorrection/Solver.lean#L154) corrects precisely the sources with ten vanishing moments. |
| [Cost of a localized repair](tools/NONLINEAR.md) | 🟢 Proved | On our rescaled vacuum family we find the [sharp linear cost](tools/SHRINKING.md) and a matching small-data weak nonlinear estimate. [Three backgrounds](tools/THREE.md) control the worst linear cost for each source. |
| [Finite observations of vacuum data](tools/FREEDOM.md) | 🟢 Proved | Any finite continuous measurement can give [identical readings](physics-constraints/Gromov/Physics/Observation/Vacuum.lean#L24) on two weak solutions with separated spatial curvature components. We compute the exact worst-case error for a projected component. |
| [Yang–Mills Gauss law](physics-constraints/Gromov/Physics/YangMills/Prolonged.lean) | 🟢 Proved | Adding $D_A^2 F_A$ to the rank test gives a gauge-covariant right inverse of order at most three and exact local corrections preserving support. An explicit cubic connection passes this test where the first test fails. |
| [Weak Gauss law on the unit ball](physics-constraints/Gromov/Physics/YangMills/WeakGauss.lean) | 🟢 Proved | At the flat $SU(2)$ connection, zero total color charge is necessary and sufficient. Along one near-flat family the correction norm stays bounded for each neutral source and grows like $1/\lvert\varepsilon\rvert$ for each fixed charged source. |
| [Yang–Mills on a cylinder](ym-mass-gap/YMMassGap/Quantum/YM2D.lean#L525) | 🟢 Proved | The two-dimensional $SU(2)$ character system has sharp decay rate $3g^2 L/8$. |
| [Four-dimensional Wilson lattice](ym-mass-gap/README.md) | 🟢 Proved | For $SU(2)$ and $0<\beta<1/72$ we obtain the infinite-volume limit on local observables and a [transfer bound](ym-mass-gap/YMMassGap/Lattice/Wilson4D.lean#L6638) with one-step rate at least $-\log(72\beta)$. |
| [Wilson plaquette excitation](ym-mass-gap/YMMassGap/Lattice/Excitation.lean) | 🟢 Proved | A centered spatial plaquette gives a nonzero state orthogonal to the vacuum for $0<\beta<1/72$. Its one-step correlation is at least $\beta^4/4096$ on a smaller explicit interval. |
| [Four-dimensional continuum Yang–Mills](tools/ym-crossover/README.md) | 🟡 Partial | The abstract crossover hypothesis is equivalent to the requested decay inequality. Our [scaling test](ym-mass-gap/YMMassGap/Lattice/Survival.lean) rules out surviving excitations at fixed coupling inside the proved interval under correlation convergence. Constructing the theory and proving its physical mass gap remain open. |

## How we construct local inverses

Write $L_f=D\Phi_h(f)$. We ask which derivatives of the formal adjoint equation $L_f^*u=v$ determine the **value** of $u$ at a point. If a finite-order differential operator $B_f$ recovers that value with smoothly varying coefficients, taking formal adjoints gives

$$
B_f L_f^* = I \quad\Longrightarrow\quad L_f B_f^* = I.
$$

This gives a correction that preserves support. We use [rank variation](higher-order-pde/HigherOrderPDE/Engine/PolyPencil.lean#L32) to find such rules, [jet avoidance](tools/Gromov/Avoid.lean) to control where they apply and [localized Nash–Moser iteration](higher-order-pde/HigherOrderPDE/Engine/GeneralizedNash.lean#L620) to solve nonlinear equations under the required estimates.

For a right inverse $R$, the complementary projection $I-RL$ isolates motions that preserve the data to first order. [Our research plan](tools/PROGRAM.md) explains how to distinguish these motions from symmetries, how to measure the cost of a correction and where the analogy to a quantum transfer operator stops.

## Next questions

- Can we exclude the [persistent obstruction](42-curved-nonlinear/Gromov/CurvedNonlinear/Eleven/README.md) at $11\to67$ for arbitrary smooth targets?
- Can a centered Wilson loop retain a nonzero correlation at a fixed physical time while the [transfer operator](ym-mass-gap/YMMassGap/Lattice/MassGapTransfer.lean) contracts uniformly over physical time intervals?

## Verification

Run `./bootstrap.sh` on a fresh checkout with the [pinned Lean toolchain](lean-toolchain), then `sh tools/check-integration.sh` to check that the new results work together. The [build guide](tools/README.md#working-with-lean) lists module and proof replay commands.
