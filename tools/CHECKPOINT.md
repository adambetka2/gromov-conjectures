# Lean research checkpoint · 14 December 2026

**Update, 15 December 2026.** The [proof at $10\to56$](../42-curved-nonlinear/Gromov/CurvedNonlinear/TenFiftySixFull.lean#L33) supersedes the plan below. The [first remaining pair](../42-curved-targets/README.md#what-remains) is $11\to67$.

**By 14 December** we had proved the local rigidity statement in 76, the infinitesimal assertion in the first 77 and smooth Euclidean openness. We also proved short lifting for regular families. The first unresolved case of 42 in our work was a ten-dimensional source and a 56-dimensional target with an unrestricted smooth nondegenerate metric.

[Results table](../README.md) · [Definitions](../77-microflexibility/STATEMENT.md) · [Prior work](FRONTIERS.md)

## One experiment that explains the results

We fix one patch of a connected Euclidean immersion and ask whether we can move a second patch without changing the metric. Write $\Phi_h(f)=f^*h$, $L_f=d\Phi_h(f)$ and $s=n(n+1)/2$. We work with smooth manifolds without boundary and strong Whitney genericity. The comparison assumes the source admits an immersion.

* **Below $s$** we proved [Cartan rigidity, 76](../76-rigidity/Gromov/Rigidity/Manifold.lean#L83). For a generic immersion, any smooth competitor inducing the same metric agrees locally up to a Euclidean motion. [On a connected domain](Gromov/Unification/Continuation.lean) the motions agree. Fixing an open patch fixes the entire map. [Infinitesimal bendings](Gromov/Bendings/Below.lean) are also restrictions of ambient infinitesimal motions.
* **Above $s$** we constructed [one finite-order differential rule](../77-microflexibility/Gromov/Micro.lean#L100) giving $L_fR_f=1$ throughout an open dense Euclidean family. This is the infinitesimal assertion of [77](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69). We separately proved [De Leo’s smooth openness statement](../de-leo-openness/README.md), so every sufficiently small metric change is attained exactly nearby. [Parametric lifting](../77-microflexibility/Gromov/Lifting/Conclusion.lean#L124) extends local isometric paths for one common short time over compact parameter spaces, assuming regular solutions and common open representatives.
* **At $s$** a [finite differential right inverse is impossible](../77-microflexibility/Gromov/Lower.lean#L59), even for one Euclidean map on a nonempty open patch. This leaves nonlinear openness and generic uniqueness at equality undecided in our work.

We can [move the second patch](Gromov/Unification/Threshold.lean#L64) above the threshold. In fact, for every finite $k$ we can fit a continuous $[0,1]^k$ family of pairwise noncongruent realizations into any nonempty proper open region. The [second question numbered 77](../77-multiplicity/README.md) is broader. We proved this for the metric of a generic smooth immersion, with the source parametrization fixed. Arbitrary prescribed metrics and analytic realizations remain separate questions.

## What connects the three problems

Wherever we have the inverse, $P_f=1-R_fL_f$ projects variations onto infinitesimal bendings. Locality keeps the correction within the original support. Around any point, let $m_k$ count the dimension of the span of derivative arrays of such localized bendings, using $0\le\alpha_i<k$ in every direction. We proved

$$
\lim_{k\to\infty}\frac{m_k}{k^n}=q-s.
$$

[This count](../77-multiplicity/Gromov/Freedom/Density.lean#L60) works in curved targets wherever we have inversion. For regular Euclidean maps [actual initial velocities have the same finite derivative spans](../77-multiplicity/Gromov/Freedom/Paths.lean). Thus $4\to11$ gives one independent degree of freedom per derivative index asymptotically. The [equivalences](../77-multiplicity/Gromov/Freedom/Multiplicity.lean#L102) use the common dimension bound. No implication yet transfers all flat deformations to arbitrary curved targets.

## Exactly how much of 42 we have

[Gromov 42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42) asks for generic **infinitesimal** inversion. Our [Lean definition](../42-curved-targets/Gromov/Curved/Statement.lean#L94) allows any target signature. Put $r=q-s>0$.

1. For **every** smooth nondegenerate target metric we proved [the union of ranges](../42-curved-targets/Gromov/Curved/Reorder/Range.lean#L17)
   $$
   n\le9\quad\text{or}\quad n\le3r+5\quad\text{or}\quad n\le\min(4r+3,3r+8).
   $$
2. In **every** dimension we proved [a sufficient condition on a common family of chart metrics](../42-curved-targets/Gromov/Curved/Background/README.md). For example, on $\mathbb R^q$ it suffices that the metric coefficients belong to a finitely generated real algebra of smooth functions closed under coordinate derivatives. This covers [$(2+\sin y_1)I$ even at $10\to56$](../42-curved-targets/Gromov/Curved/Background/Periodic.lean#L105).
3. [`remaining42`](Gromov/Unification/Background.lean#L63) isolates exactly the cases still required by our proof. The metric must lie outside that chart criterion and
   $$
   n\ge10,\quad 1\le r\le\lfloor(n-6)/3\rfloor,\quad
   (n\ge4r+4\ \text{or}\ n\ge3r+9).
   $$

## How we would attack $10\to56$

**First look for a single scalar bending that survives flattening.** Write $F^a(E)$ for the universal adjoint equations on a symmetric density $E$. We proved by [counting differentiated rows](../42-curved-targets/Gromov/Curved/Syzygy/Box.lean) that $q>s$ gives a nonzero polynomial relation
$$
\sum_{a,\alpha}c_{a\alpha}D^\alpha F^a(E)=0.
$$
[Transposing](../42-curved-targets/Gromov/Curved/Syzygy/Bending.lean#L63) produces an infinitesimal bending from a scalar input. If a highest-order coefficient survives at a jet, [some input moves the map there](../42-curved-targets/Gromov/Curved/Syzygy/Witness.lean#L78). More surprisingly, [a power of that same coefficient](../42-curved-targets/Gromov/Curved/Syzygy/Principal.lean#L144) lets us recover **every** density component from the selected rows. This supplies a local inverse wherever the coefficient is nonzero.

Our next test would compare ranks before and after setting the connection and all its derivatives to zero. We would seek a small family of rows with a maximal-rank minor still nonzero after flattening and a spare row of highest order. If the minor retains the full universal rank of this family, cofactors give a relation whose coefficient on the spare row survives. We would test small examples first, then seek a symbolic construction. A relation obtained only after flattening does not suffice.

**Then attack the possible kernel jump.** [The dilation theorem](../42-curved-targets/Gromov/Curved/Dilation/Criterion.lean#L84) gives two necessary alternatives for failure. One surviving coefficient would [eliminate persistence](../42-curved-targets/Gromov/Curved/Syzygy/Criterion.lean#L66), leaving a symbol kernel whose dimension jumps from one to two. At $10\to56$ the two-dimensional kernel already costs six of ten available conditions. We would combine [permutations of the same three rows](../42-curved-targets/Gromov/Curved/Reorder/README.md) with [coupled third and fourth derivatives](../42-curved-targets/Gromov/Curved/Coupled/README.md) and try to force a fifth independent condition beyond those six. We have no proof of that fifth condition. A failed rank test alone would provide no geometric counterexample.

For the full conjecture the stronger [`all_targets` criterion](../42-curved-targets/Gromov/Curved/Syzygy/Criterion.lean#L58) asks for a surviving highest-order coefficient at each exceptional prime lacking sufficient independent map tests. The [regional approach](../42-curved-targets/Gromov/Curved/Region/Laws.lean#L88) finds a smaller open region with finite tests inside any nonempty open chart region. The [regional program](../42-curved-targets/Gromov/Curved/Region/Program.lean#L71) supplies one correction rule there on jets passing its tests. Even if good regions are dense, maps can still be forced to cross the exceptional set.

## Verification at the pause

We recorded [142 base proof roots](VERIFICATION.md) and [seven extension replays](EXTENSIONS.md#checking-the-results) accepted by the default Lean kernel, paranoid Lean kernel, con-leche and con-ron. The last completed curved replay had 776 roots. The scalar relation compiled in Lean. We stopped the expanded 812-root replay during the audit. The regional work is separate from the [curved entry point](../42-curved-targets/Gromov/Curved.lean).

All eight main entry points and the separate [regional draft](../42-curved-targets/Gromov/Curved/Region/Program.lean) built after the move. We corrected two missing parameter inclusions and a logical rewrite in that draft. The other 739 Lean files remain byte-identical. We repeated the [statement checks and shared theory replay](VERIFICATION.md#source-layout--14-december-2026). The [atlas patch](checkpoints/2026-12-14-atlas.patch) records the nine working changes from the earlier scalar-relation build, relative to `42-curved-targets`. We tested the patch in both directions on disposable copies. The changes are already present.

Our results concern induced metrics. They supply no gravitational field equation or evidence for the original gravity hypothesis. Kernel checking establishes the stated formal results. Historical priority and interpretation of the original conjectures require independent review.
