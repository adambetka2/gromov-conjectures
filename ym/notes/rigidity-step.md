# Sustained rigidity at equal time steps

[Lean entry point](../lean/ym_mass_gap/rigidity_step.lean) · [Theorem statements](../lean/ym_mass_gap/rigidity_step/statement_audit.lean) · [Axiom check](../lean/ym_mass_gap/rigidity_step/audit.lean)

**Proved for the finite Wilson integrals.** Fix the 4D SU(2) slab from [ThermalScale](../../quantum/notes/thermal-scale.md), with half-slab kernel $H$, block $K=H^*H$ and length $t=2(r+1)$ links. Write $Kw=Lw$ with $w>0$ and $\int w=1$. For every continuous real boundary amplitude $u$ orthogonal to $w$ in product Haar measure, set $s_j=\|(K/L)^j u\|_2^2$. The inverse squared response is $1/s_j$ when positive. This definition concerns transfer response. It gives no lower bound for the regularized gradient gain.

[sustained.lean](../lean/ym_mass_gap/rigidity_step/sustained.lean) proves that $Z(2t)/Z(t)^2\ge999/1000$ implies
$$
999^{2k}s_{j+k}\le s_j \qquad(j,k\ge0).
$$
The inequality also covers zero response. On spatial side $3t$, at every resolution there exists one positive coupling with log defect $10^{-3}$, hence this estimate holds simultaneously at every step. The numerical factor depends on calibration. The positive vacuum is [constructed](../lean/ym_mass_gap/rigidity_step/vacuum.lean) by normalized iteration. The bound comes from [the quadratic form](../lean/ym_mass_gap/rigidity_step/operator.lean) and [the invariant orthogonal complement](../lean/ym_mass_gap/rigidity_step/decay.lean).

**Extension at the same coupling.** [WilsonData](../lean/ym_mass_gap/rigidity_step/wilson.lean) lists the outstanding finite identities. One must instantiate reversal and composition for the concrete Haar slabs, and supply rectangular log partition functions with axis permutation symmetry, slab realizations and agreement on cubes. The expected change of variables splits the independent links at a shared slice, reverses temporal links by inversion and relabels the four axes. This reindexing is not formalized here.

Given those identities, [Excess](../lean/ym_mass_gap/rigidity_step/excess.lean) proves the normalized excess at twice the time is at most its square. [Boxes](../lean/ym_mass_gap/rigidity_step/boxes.lean) applies the team's thermal comparison. [Uniform](../lean/ym_mass_gap/rigidity_step/uniform.lean) descends to the original step by Cauchy–Schwarz. On every even side at least $3t$ the resulting bound is $(125/98)^{2k}s_{j+k}\le s_j$, assuming defect at most $10^{-3}$ in the starting box. No excited eigenbasis is required.

**Physical interpretation.** [Continuum](../lean/ym_mass_gap/rigidity_step/continuum.lean) derives the team's spectral target with $\Delta=\log(125/98)/\tau$ assuming a supplied continuum theory and a sequence of the indicated cutoffs with $a\to0$, spatial size tending to infinity, $at\to\tau>0$ and matching centered field-word correlations at each fixed $2\tau,4\tau,\ldots$. The estimate uses the first positive separation as its prefactor. The construction of this physical sequence and matching is outstanding. The proof does not identify a general gauge group with SU(2). Group identification belongs to that construction.

For the next proof step, verify the finite Haar reindexing in WilsonData and test the single thermal defect along the independently normalized sequence used to construct the field words. Repeated time decay then follows without an additional dynamical assumption.
