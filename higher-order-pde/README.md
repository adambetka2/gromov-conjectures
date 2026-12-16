# Higher-order PDEs: higher isometric immersions, differential Waring forms, and Monge–Ampère systems

[Definitions](HigherOrderPDE/Defs.lean) · [Statement audit](StatementAudit.lean) · [Audited roots](Audit.lean) · [Shared engine](HigherOrderPDE/Engine/Bridge.lean)

This folder extends the formal-adjoint multiplier, algebraic skip, Kähler-chain rigidity, and compactly supported Nash–Moser machinery from [`77-microflexibility`](../77-microflexibility/README.md), [`76-rigidity`](../76-rigidity/README.md), [`42-curved-targets`](../42-curved-targets/README.md), [`de-leo-openness`](../de-leo-openness/README.md), and [`tools`](../tools/README.md) to three higher-order / higher-degree nonlinear differential operators on $\mathbb{R}^n$.

Write $s_{n,p} = \binom{n+p-1}{p}$ for the dimension of symmetric $p$-tensors on $\mathbb{R}^n$.

## Scope of the local results

For the second-order metric operator we now prove [simultaneous openness at all points](AXIS.md). The [moving-frame argument](HigherOrderPDE/HigherIsometric/AllDimensions/Theorem.lean) and [coordinate-axis argument](HigherOrderPDE/HigherIsometric/Axis/Conclusion.lean) give the same quantifiers. The original [low-dimensional proof](HigherOrderPDE/HigherIsometric/AllPoints.lean) supplies ingredients for the latter. The lower bounds concern differential right inverses.

The local Waring and von Kármán openness results below fix a point first. For odd-degree Waring forms we also have two universal constructions, [affine](EXACT.md) and [nonlinear](CONE.md), with [bounds on the number of components](BOUNDS.md).

## Summary of proved results

| System | Threshold | Proved in Lean |
| --- | --- | --- |
| **Gromov 73–74** ($l = 2$) $\Psi_2(f) = (g(f), K^+(f)) \in \mathrm{Sym}^2 \times \mathrm{Sym}^4$ | $q_{\mathrm{thresh}}(n) = s_{n,2} + s_{n,4}$ | Exact quadratic structure & $j^2$-Gram reconstruction ([`Decomposition.lean`](HigherOrderPDE/HigherIsometric/Decomposition.lean)), no differential right inverse at $q \le q_{\mathrm{thresh}}(n)$ ([`Lower.lean`](HigherOrderPDE/HigherIsometric/Lower.lean)), universal multiplier seed and generic smooth local compactly supported openness for all $n \ge 1, q > q_{\mathrm{thresh}}(n)$ ([`Seed.lean`](HigherOrderPDE/HigherIsometric/Seed.lean), [`Openness.lean`](HigherOrderPDE/HigherIsometric/Openness.lean)), with a [finite regular cover](HigherOrderPDE/HigherIsometric/AllDimensions/Theorem.lean) for the simultaneous statement. |
| **Differential Waring** $\Phi_p(f) = \sum_{a=1}^q (df^a)^{\otimes p}$ (Gromov 13–15 & 53) | $s_{n,p} = \binom{n+p-1}{p}$ | No differential right inverse at $q \le s_{n,p}$ ([`Lower.lean`](HigherOrderPDE/Waring/Lower.lean)), generic infinitesimal invertibility and smooth local openness for $p = 3$ and general $p \ge 2$ whenever $q > s_{n,p}$ ([`Algebra.lean`](HigherOrderPDE/Waring/Algebra.lean), [`Seed.lean`](HigherOrderPDE/Waring/Seed.lean), [`Openness.lean`](HigherOrderPDE/Waring/Openness.lean)), generic smooth local nonlinear & infinitesimal rigidity for $p \ge 3, q \le n$ and differential-field matching and constancy under the [independence hypotheses](HigherOrderPDE/Waring/Rigidity.lean#L1228) of the [two comparisons](HigherOrderPDE/Waring/Rigidity.lean#L1613) ([`Rigidity.lean`](HigherOrderPDE/Waring/Rigidity.lean)). |
| **Monge–Ampère / Von Kármán** $\mathrm{VK}(v,w) = \frac{1}{2}(\nabla v)^\top\nabla v + \operatorname{sym}(\nabla w)$, $\mathrm{DetHess}(v) = -C_2(\mathrm{VK}(v,w))$ (cf. arXiv:2210.04363) | $k_{\mathrm{thresh}}(n) = \frac{n(n-1)}{2}$ | Exact Gauss/Bianchi compatibility identities & necessity of compactly supported compatibility ([`Identities.lean`](HigherOrderPDE/MongeAmpere/Identities.lean)), no differential right inverse for the von Kármán system at $k \le k_{\mathrm{thresh}}(n)$ ([`Lower.lean`](HigherOrderPDE/MongeAmpere/Lower.lean)), divergence-free universal seed ([`Seed.lean`](HigherOrderPDE/MongeAmpere/Seed.lean)), abstract sufficiency from local right inverses, and generic sharp local openness realizing curvature perturbations $\delta R = -C_2(e)$ given a small compactly supported symmetric potential $e$ for all $n \ge 1, k > k_{\mathrm{thresh}}(n)$ ([`Openness.lean`](HigherOrderPDE/MongeAmpere/Openness.lean)). |

## Shared engine (`HigherOrderPDE/Engine/`)

* [`SpencerBound.lean`](HigherOrderPDE/Engine/SpencerBound.lean) — arbitrary-order Spencer jet-dimension obstruction for finite-order linear differential right inverses.
* [`GeneralizedNash.lean`](HigherOrderPDE/Engine/GeneralizedNash.lean) — compactly supported Nash–Moser engine for smooth nonlinear operators `NonlinearOp n q r₀ W` of order $r_0 \ge 0$ with quadratic Taylor remainder on small increments.
* [`PolyPencil.lean`](HigherOrderPDE/Engine/PolyPencil.lean) — codimension-relaxed linear pencil seed (`seed_of_codim`) and smooth/polynomial family tangent-rank seed (`family_maximal`, `family_tangent`, `family_cramer_identity`).
* [`HigherMultiplier.lean`](HigherOrderPDE/Engine/HigherMultiplier.lean) — generalized first-order and second-order divergence / Hessian principal-symbol skip (`symb2_power_step`).
* [`JetEstimates.lean`](HigherOrderPDE/Engine/JetEstimates.lean) & [`Bridge.lean`](HigherOrderPDE/Engine/Bridge.lean) — derivative/product estimates, multi-slot formal adjoints (`RowT`, `equationsT`, `idealT`), smooth right-inverse compilation, and strong Whitney openness.

## Verification

```sh
LEAN_NUM_THREADS=1 lake build HigherOrderPDE
lake env lean -DwarningAsError=true higher-order-pde/StatementAudit.lean
lake env lean -DwarningAsError=true higher-order-pde/Audit.lean
./verify-module.sh HigherOrderPDE
```

All 40 statement audits in [`StatementAudit.lean`](StatementAudit.lean) and all 49 main theorems in [`Audit.lean`](Audit.lean) use only `[propext, Classical.choice, Quot.sound]` and pass paranoid kernel replay (`leanchecker-paranoid`, `con-leche`, `con-ron`, and Lean's default kernel).
