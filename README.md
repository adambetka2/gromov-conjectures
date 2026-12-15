# Gromov’s conjectures and geometric PDEs in Lean 4

How far can we bend a surface without changing distances measured along it? If we change those distances a little, can we realize the new metric by moving the surface?

We study both questions for smooth maps $f\colon M^n\to N^q$ and the induced metric $\Phi_h(f)=f^*h$. A metric in dimension $n$ has $s=n(n+1)/2$ independent components. For generic Euclidean immersions we prove local rigidity below $s$ and construct a differential right inverse above $s$. At $q=s$ that inverse is impossible. The number of realizations at equality remains a separate question.

[Proof methods](#how-we-construct-local-inverses) · [Next questions](#next-questions) · [Build and verification](#verification) · [Gromov’s questions](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69)

## Rigidity and flexibility

We use Gromov’s numbering, including both questions numbered 77. 🟢 marks a proved statement with the scope given in its row. 🟡 marks a partial answer to a broader question.

| Question | Status | What we prove in Lean |
| --- | --- | --- |
| [76 · Cartan rigidity](76-rigidity/README.md) | 🟢 Proved | For $q<s$, a generic Euclidean immersion is [locally unique up to rigid motion](76-rigidity/Gromov/Rigidity/Manifold.lean#L83) among smooth maps inducing its metric. |
| [77 · Infinitesimal inversion](77-microflexibility/README.md) | 🟢 Proved | A [finite-order differential right inverse](77-microflexibility/Gromov/Micro.lean#L100) exists generically for $q>s$. The [lower bound](77-microflexibility/Gromov/Lower.lean#L59) excludes $q\le s$. |
| [77 · Parametric microflexibility](77-microflexibility/Gromov/Lifting/README.md) | 🟢 Proved | Compact families of regular Euclidean solutions with common open representatives admit [lifts for a common short time](77-microflexibility/Gromov/Lifting/Conclusion.lean#L124). |
| [De Leo · Smooth local openness](de-leo-openness/README.md) | 🟢 Proved | For $q>s$, the same generic family realizes [every sufficiently small smooth metric perturbation](de-leo-openness/Gromov/Joint.lean#L40). |
| [77 · Global uniqueness and multiplicity](77-multiplicity/README.md) | 🟡 Partial | On connected sources admitting an immersion, we prove [generic uniqueness below $s$ and arbitrarily large finite-dimensional families above $s$](77-multiplicity/Gromov/Freedom/Multiplicity.lean#L83), up to Euclidean motions. |
| [42 · Curved targets with a chart criterion](42-curved-targets/Gromov/Curved/Background/README.md) | 🟢 Proved | [Generic infinitesimal inversion](tools/Gromov/Unification/Background.lean#L38) holds for $q>s$ in every source dimension $n\ge1$ and any signature under the chart criterion. |
| [42 · Arbitrary smooth nondegenerate target metrics](42-curved-targets/README.md) | 🟡 Partial | We cover **all $q>s$ through $n=10$** in any signature, including [$10\to56$](42-curved-nonlinear/Gromov/CurvedNonlinear/TenFiftySixFull.lean#L33), and [further ranges](42-curved-targets/Gromov/Curved/Reorder/Range.lean#L17). Our [first remaining case](42-curved-targets/README.md#what-remains) is $11\to67$. |
| [Nonlinear lifting in curved targets](42-curved-nonlinear/README.md) | 🟢 Proved | Each proof of [`Case42 n q`](42-curved-nonlinear/Gromov/CurvedNonlinear/Cases.lean#L45) gives smooth local openness and short parametric lifting on a generic family. |

## Embeddings and geometric PDEs

| Question | Status | What we prove in Lean |
| --- | --- | --- |
| [Local isometric embeddings](local-and-decomp/README.md) | 🟢 Proved | Smooth Riemannian metric germs embed locally in [$\mathbb R^{s+n}$, and surfaces in $\mathbb R^4$](local-and-decomp/Gromov/LocalDecomp/LocalEmbed.lean#L719-L725). For generic immersions the [joint conformal inversion and openness threshold](local-and-decomp/Gromov/LocalDecomp/ConfOpen.lean#L2109) is $q\ge s$. |
| [Lorentzian lifting and embeddings](lorentzian-lifting/README.md) | 🟢 Proved | Regular 4D Lorentzian immersions in $\mathbb R^{10,1}$ admit [short lifts](lorentzian-lifting/Gromov/Lorentz/LorentzianLifting.lean#L273). The [global embedding in $\mathbb R^{11,11}$](lorentzian-lifting/Gromov/Lorentz/Algebraic.lean#L860) assumes a proper embedding into $\mathbb R^{11}$. |
| [78 · Equal metrics](78-equal-metrics/README.md) | 🟡 Partial | For $q>s$, [pairs inducing a common metric](78-equal-metrics/Gromov/EqualMetrics/Gromov78.lean#L2011) give smooth $C^0$ approximation on compact subsets of $\mathbb R^n$ and on $T^n$. |
| [75 · Weighted metrics](local-and-decomp/Gromov/LocalDecomp/Decomp75.lean) | 🟡 Partial | A regular flat germ gives a [global decomposition into $n+1$ weighted pullbacks](local-and-decomp/Gromov/LocalDecomp/Decomp75.lean#L417). We also give [explicit rank-one decompositions](local-and-decomp/Gromov/LocalDecomp/Decomp75.lean#L1026). |
| [73–74 · Higher isometric immersions](higher-order-pde/README.md) | 🟡 Partial | For $q>s+\binom{n+3}{4}$ we prove [local openness near a prescribed point](higher-order-pde/HigherOrderPDE/HigherIsometric/Openness.lean#L523) for the metric and symmetrized Hessian Gram tensor. The generic family may depend on the point. |
| [Higher-order PDEs](higher-order-pde/README.md) | 🟢 Proved | Above the respective thresholds we correct [differential Waring forms](higher-order-pde/HigherOrderPDE/Waring/Openness.lean#L399) and [von Kármán strains](higher-order-pde/HigherOrderPDE/MongeAmpere/Openness.lean#L518) near a prescribed point. A small supported strain $e$ induces the curvature change $-C_2 e$. |
| [Geometric constraints](physics-constraints/README.md) | 🟢 Proved | Under explicit finite-jet conditions we construct localized corrections for [Yang–Mills Gauss law](physics-constraints/Gromov/Physics/YangMills/Nonlinear.lean#L78), [scalar curvature](physics-constraints/Gromov/Physics/ScalarCurvature/Nonlinear.lean#L732) and [Einstein initial data](physics-constraints/Gromov/Physics/Einstein/Nonlinear.lean#L1556). |

## How we construct local inverses

Write $L_f=D\Phi_h(f)$. We ask which derivatives of the formal adjoint equation $L_f^*u=v$ determine the **value** of $u$ at a point. If a finite-order differential operator $B_f$ recovers that value with smoothly varying coefficients, taking formal adjoints gives

$$
B_f L_f^* = I \quad\Longrightarrow\quad L_f B_f^* = I.
$$

This gives a correction that preserves support. We use [rank variation](higher-order-pde/HigherOrderPDE/Engine/PolyPencil.lean#L32) to find such rules, [jet avoidance](tools/Gromov/Avoid.lean) to control where they apply and [localized Nash–Moser iteration](higher-order-pde/HigherOrderPDE/Engine/GeneralizedNash.lean#L620) to solve nonlinear equations under the required estimates.

## Next questions

- **Curved targets.** At $12\to80$, [any failure of item 42 must be persistent](42-curved-nonlinear/Gromov/CurvedNonlinear/MovingTenFiftySix.lean#L116). Can we exclude that last possibility?
- **Spacetime embeddings.** Can we construct a [regular flat germ](local-and-decomp/Gromov/LocalDecomp/Statement.lean#L127) of signature $(3,1)$ in $\mathbb R^{10,1}$? [One such example would suffice](local-and-decomp/Gromov/LocalDecomp/PseudoEmbed.lean#L322) for local embeddings of arbitrary smooth Lorentzian four-metrics.
- **Einstein constraints.** Can derivatives of curvature recover the missing directions where the [current rank test](physics-constraints/Gromov/Physics/Einstein/Defs.lean#L176) fails?

## Verification

Run `./bootstrap.sh` on a fresh checkout with the [pinned Lean toolchain](lean-toolchain). The [build guide](tools/README.md#working-with-lean) covers all fourteen entry points. Run `./verify-module.sh CurvedNonlinear` to replay the module containing $10\to56$.

The [15 December 2026 audit](tools/EXTENSIONS.md#integration-check--15-december-2026) covered 145 statement checks and 293 theorem roots across six modules. Four kernels accepted both exports with only `propext`, `Classical.choice` and `Quot.sound`. See the [base verification](tools/VERIFICATION.md) and [earlier module audits](tools/EXTENSIONS.md#checking-the-results) for coverage.
