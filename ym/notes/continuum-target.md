# A continuum target for four-dimensional pure Yang–Mills

[Lean entry point](../lean/ym_mass_gap/continuum_target/target.lean) · [Independent statement checks](../lean/ym_mass_gap/continuum_target/statement_audit.lean) · [Verification targets](../../checks/targets.tsv)

**Status.** We have a candidate Wightman formulation, with a precise infrared theorem and an externally specified short-distance comparison. We have no construction of the continuum fields, no certified all-orders perturbative table, and no positive lower bound for Yang–Mills. A theorem about a supplied `Sector` applies even to systems that fail the Yang–Mills identification tests.

[Jaffe and Witten, sections 3–5](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=5) give the guiding requirements. Their statement leaves choices of axioms and renormalization scheme open. We take one explicit route. Its equivalence to every acceptable Clay formulation is unproved.

## What must be constructed

The order of the quantifiers matters. Supply a family `tables` of independently justified perturbative data. Then `AllGroups tables` asks for a presentation witness and, for **every** gauge presentation $G$, one `Theory (tables G)` with a positive, finite mass threshold. The theory and the mass may depend on $G$. A proof for one $G$ gives `YangMills4D (tables G)`.

| Lean object | Required content |
|---|---|
| [`Gauge` and `Gauge.Label`](../lean/ym_mass_gap/continuum_target/labels.lean) | A compact connected Hausdorff Lie group with nonabelian simple metric Lie algebra. The exponential has invertible derivative at zero. Its conjugation action differentiates to the supplied bracket. Finite central quotients are allowed. A label is a real adjoint-invariant polynomial in $D_{i_1}\cdots D_{i_n} F_{jk}$ of filtered dimension at most $d$. |
| [`Sector`](../lean/ym_mass_gap/continuum_target/sector.lean) | A complete complex Hilbert space, a unit vacuum, strongly continuous unitary translations, finite joint energy-momentum laws supported in the forward cone, and a strongly continuous Euclidean semigroup with the same spectral laws. The zero-energy atom has weight $\lvert\langle\Omega,x\rangle\rvert^2$. |
| [`Fields`](../lean/ym_mass_gap/continuum_target/fields.lean) | Separability, a strongly continuous proper orthochronous Lorentz action, Poincaré covariance, a common dense invariant complex domain, adjoints, and commuting observables at spacelike separation. All word matrix elements extend to tempered distributions on the full product spacetime. The vacuum is cyclic. A smeared curvature-pair field creates a nonzero centered vector. |
| [`Stress`](../lean/ym_mass_gap/continuum_target/fields.lean) | A symmetric local tensor in the dimension-four filtration. Distributional conservation and the weak commutator Ward identity fix the translation charges. The trace is allowed to be nonzero. |
| [`TraceLaw`](../lean/ym_mass_gap/continuum_target/trace_result.lean), [`UVMatch` and `OPE`](../lean/ym_mass_gap/continuum_target/short_distance.lean) | A numerical trace test, short-distance expansions for every field word and an operator product expansion with coefficients independent of both external states, the smearing at the center, and the truncation dimension. |

We use coordinates $(t,\mathbf x)$, signature $(+---)$ and $U(a)=e^{iP\cdot a}$. The complex Hilbert product is linear in its second slot. Positivity of Wightman Gram matrices follows from representing each word on this Hilbert space. Fields act on a dense domain. We never require an unbounded local field to act on all of $H$. This is the bosonic observable sector of the [Wightman axioms](https://encyclopediaofmath.org/wiki/Wightman_axioms).

We use the existing `MetricLieAlg`, `HasAdjointCasimir`, `ymCurvature` and `ymCovDeriv`, with the dimension of spacetime fixed at four. Relations between polynomials are tested on actual smooth connections. A field assignment is linear on these labels. Multiplication of labels imposes no coincident operator product. We do not prove a classification of renormalized fields modulo equations of motion, completeness of the field filtration beyond the designated observable algebra, or a theorem constructing such a presentation for each abstract compact simple Lie group. We take “compact simple” in the usual connected Lie group sense. The theory includes local observables in the vacuum sector. It makes no claim about line operators or charged sectors.

## The infrared theorem

For a fixed sector let $\mu_x$ be the joint law of translations. We require

$$
\langle x,U(a)x\rangle=\int e^{ip\cdot a}\,d\mu_x(p),
\qquad C_x(t)=\operatorname{Re}\langle x,T(t)x\rangle
=\int e^{-p^0t}\,d\mu_x(p),\quad t\ge 0.
$$

[`Sector.unique_law` and `Sector.law_split`](../lean/ym_mass_gap/continuum_target/spectrum.lean) use uniqueness of characteristic functions to show that the real-time representation fixes the law and that centering removes exactly the vacuum atom. With $x^\circ=x-\langle\Omega,x\rangle\Omega$,

$$
\mu_x=\mu_{x^\circ}+|\langle\Omega,x\rangle|^2\,\delta_0.
$$

For each $\Delta>0$, the following are equivalent in Lean.

1. $\mu_x\{0<p^0<\Delta\}=0$ for every vector $x$.
2. $p^0\ge\Delta$ almost surely for every $x\perp\Omega$.
3. $C_x(t)\le e^{-\Delta t}\|x\|^2$ for all such $x$ and all nonnegative $t$.
4. For each member $x$ of any fixed family with dense complex span, $C_{x^\circ}(t)\le C(x)e^{-\Delta t}$ along arbitrarily late times. Both the times and $C(x)$ may depend on $x$.

The crucial estimate is

$$
t\int(\Delta-p^0)_+\,d\mu_{x^\circ}(p)
\le e^{\Delta t}C_{x^\circ}(t).
$$

A bounded right side along any unbounded sequence forces the integral to vanish. Positivity, linear span and closure finish the argument. [`Fields.gap_iff_words`](../lean/ym_mass_gap/continuum_target/fields.lean) specializes it to words of smeared observables on the vacuum. A single nonzero excitation bounds the supremum of gap thresholds from above since $C_x(1)>0$. `Theory.Massive` explicitly requires a finite positive least upper bound. An atom at the threshold is allowed. No isolated one-particle state or confinement assumption enters.

This is a spectral-measure definition of the gap. Identifying it with the usual self-adjoint-generator statement uses the spectral theorem for strongly continuous unitary representations. The unbounded generators and that representation theorem are outside this module.

## When even the rate may vary

[`Sector.gap_iff_nonmeagre`](../lean/ym_mass_gap/continuum_target/category.lean) gives an alternative. Let $A:E\to H$ be continuous on a nonempty Baire parameter space, with the image of **each nonempty open patch** spanning densely. A continuous linear map with dense range works. A positive gap exists exactly when the parameters admitting some positive sparse decay rate form a nonmeagre set.

For rate $1/(n+1)$ the good set is closed, because sparse decay at that fixed rate implies the all-time bound. If their union is nonmeagre, one such set contains an open patch. The previous theorem then yields a common rate. This can separate individual probe estimates from the uniformity argument. It cannot turn a countable dense list of individually decaying probes into a gap. For example, on $\ell^2$ with excitation energies $1/n$, finite sequences decay individually and span densely, yet the gap is zero.

## The short-distance obligation

We fix one renormalization scheme and use the leading running variable

$$
u(r)=\frac{1}{2b_0\log(1/r)},\qquad
b_0=\frac{11 C_A}{48\pi^2}.
$$

Lengths are expressed in fixed reference units. For $f_{y,r}(z)=r^{-4}f((z-y)/r)$ and total input dimension $D$, `UVMatch` compares $r^D W(f_{1;0,r},\ldots,f_{n;0,r})$ to an independently prescribed expansion in powers of $u$ and polynomials in $\log u$. The powers may be real and form a strictly increasing sequence tending to infinity. After truncation at power $a$, the error is $o(u^a)$. This allows logarithmic mixing without assuming convergence of perturbation theory.

For the OPE, shrink the word around $y$ and smear $y$ against a compactly supported test $h$. Require the same output coefficients $C_{dj}(r)$ for all matrix elements on the domain. After keeping every output up to dimension $N$, the weak remainder must be $o(r^{N-D-\varepsilon})$ for each $\varepsilon>0$. Each $r^{D-d} C_{dj}(r)$ must also match its prescribed series. [Fröb and Holland](https://arxiv.org/abs/1603.08012) treat perturbative Euclidean Yang–Mills OPEs. The nonperturbative Lorentzian version specified here still requires justification.

A separate numerical test uses $\Theta=T^\mu{}_\mu$ on spacelike separated compact tests,

$$
\lim_{r\downarrow0}r^8\log^2(1/r)
\langle \Theta(f_{0,r})\Theta(h_{0,r})\rangle_c
=\frac{3\dim\mathfrak g}{\pi^4}
\int\!\!\int \frac{f(x)h(y)}{((x-y)^2)^4}\,d^4x\,d^4y.
$$

In canonical normalization the leading free contraction of $F^a_{\mu\nu}F^{a\mu\nu}$ against itself has coefficient $48\dim\mathfrak g/\pi^4$. Combining the leading trace factor $\beta(g)/(2g)\sim-1/(4\log(1/r))$ twice gives the displayed $3$. See the [trace normalization and one-loop conventions](https://mgubi.org/yang-mills-informalization/outline/notes/VII-2.html). We impose this smeared limit as an additional identification test and require a nonzero test pair. Lean proves it precludes an identically vanishing connected trace correlator. It gives no infrared mass estimate by itself.

**Unfilled physical input.** `Reference` specifies finite lists spanning each classical filtration and numerical perturbative series for all insertions and tests. The type checks dimensions and the form of the comparison. It cannot certify that arbitrary numbers are the right Yang–Mills coefficients. One must derive the tables independently, fix field normalization, mixing and contact terms, and justify the choice of Lorentzian asymptotics. Choosing a table after inspecting a candidate theory would not settle identification. Likewise the stress and trace requirements are assumptions on what must be constructed. They are separate from existence and from a gap estimate.

The [released construction specification](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/main/ChallengeSpec.lean) and [assessment of its coverage](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf#page=3) illustrate why these comparisons must be explicit. This module imports no results from that formalization. Any use of an external construction would require a map of observables, equality of translation laws and verification of our chosen short-distance hypotheses on the same continuum theory.

## Verification

Run `./verify.sh continuum-target` from the mathematics project root. The script builds the entry point, checks the statements and axiom lists and replays the exported dependencies with Lean's paranoid kernel. The scope of these checks is the stated definitions and implications. A conditional theorem remains conditional after kernel replay.
