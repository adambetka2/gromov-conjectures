# Global Algebraic Embeddings, Pseudo-Euclidean Extensions, and Lorentzian Lifting

[Statements](Gromov/Lorentz/Statement.lean) · [Statement Audit](StatementAudit.lean) · [Root Module](Gromov/Lorentz.lean) · [Axiom Audit](Gromov/Lorentz/Audit.lean)

This module (`Gromov.Lorentz`) formalizes and proves Objectives 1 and 2 in Lean 4 using the existing verified modules (`77-microflexibility`, `de-leo-openness`, `76-rigidity`, `77-multiplicity`, `tools`).

## Checked results

| Result | Lean entry point | Scope |
| --- | --- | --- |
| Global algebraic embeddings into $\mathbb{R}^{q, q}$ ($q > s_n$) | [`global_algebraic_embedding`](Gromov/Lorentz/Algebraic.lean) | Gromov p. 38 Remark (b): $F(g) = (f + R_f(g - \Phi(f)),\, R_f(g - \Phi(f)))$ is a global smooth isometric immersion (and proper embedding whenever $f$ is a proper embedding) for every smooth manifold $M$ and symmetric 2-tensor $g$. |
| 4D Lorentzian spacetimes into $\mathbb{R}^{11, 11}$ | [`spacetime_4d_algebraic_embedding`](Gromov/Lorentz/Algebraic.lean) | The [4D statement](Gromov/Lorentz/Statement.lean#L209) assumes a proper embedding into $\mathbb R^{11}$. It realizes each smooth spacetime metric by a proper embedding into the 22-dimensional split target. |
| Sharp infinitesimal threshold in $\mathbb{R}^{q_+, q_-}$ | [`sharp_obstruction_pseudo_euclidean`](Gromov/Lorentz/Pseudo77.lean) | Extends Gromov 77 infinitesimal inversion and sharp obstruction to constant indefinite signature targets $\mathbb{R}^{q_+, q_-}$ at $q_+ + q_- \lessgtr s_n$. |
| Smooth openness & parametric lifting in $\mathbb{R}^{q_+, q_-}$ | [`parametric_pseudo_euclidean`](Gromov/Lorentz/LiftingSig.lean) | Extends De Leo smooth openness and compact-parameter short lifting (`LiftingSig`, `OpennessSig`, `NashSig`) to arbitrary indefinite targets $\mathbb{R}^{q_+, q_-}$ with $q_+ + q_- > s_n$. |
| Cartan rigidity (76) in $\mathbb{R}^{q_+, q_-}$ | [`cartan76_pseudo_euclidean`](Gromov/Lorentz/RigiditySig.lean) | Extends local and global Cartan rigidity to $\mathbb{R}^{q_+, q_-}$ for $q_+ + q_- < s_n$ (`RigiditySig`). |
| Stable parametric Lorentzian lifting | [`lorentzian_lifting`](Gromov/Lorentz/LorentzianLifting.lean) | Stable compact-parameter short lifting for regular Lorentzian/pseudo-Riemannian metric families into $\mathbb{R}^{q_+, q_-}$ ($q_+ + q_- > s_n$, cf. arXiv:1311.6203). |
| 11D Lorentzian lifting ($n = 4, \mathbb{R}^{10, 1}$) | [`lorentzian_lifting_11d`](Gromov/Lorentz/LorentzianLifting.lean) | [Short lifting](Gromov/Lorentz/Statement.lean#L318) of compactly supported metric changes from regular 4D Lorentzian immersions in $\mathbb R^{10,1}$, uniformly over compact parameter families. |
| Tangent variation splitting & integration | [`lorentzian_splitting_and_integration`](Gromov/Lorentz/Splitting.lean) | Clean direct-sum decomposition $V = R_X (L_X V) + (V - R_X (L_X V))$ into metric-evolving lifts and metric-preserving isometric bendings with support preservation and two-sided nonlinear short-time integration (`HasDerivAt`). |

## Verification

- **Statement audit**: `lake env lean --root=lorentzian-lifting lorentzian-lifting/StatementAudit.lean`
- **Axiom audit**: `lake env lean --root=lorentzian-lifting lorentzian-lifting/Gromov/Lorentz/Audit.lean` (reports only `[propext, Classical.choice, Quot.sound]`)
- **Paranoid kernel replay**: `./verify-module.sh Lorentz` (plus `con-leche` and `con-ron` external kernel checks)
