# Gromov’s conjectures and geometric PDEs in Lean 4

How far can we bend a surface without changing distances measured along it? If we change those distances a little, can we realize the new metric by moving the surface?

We study both questions for smooth maps $f\colon M^n\to N^q$ and the induced metric $\Phi_h(f)=f^*h$. A metric in dimension $n$ has $s=n(n+1)/2$ independent components. For generic Euclidean immersions we prove local rigidity below $s$ and construct a differential right inverse above $s$. At $q=s$ that inverse is impossible. The number of realizations at equality remains a separate question.

[Geometry](#rigidity-and-flexibility) · [Constraints](constraints/readme.md) · [Quantum](quantum/readme.md) · [Yang–Mills](ym/readme.md) · [Research directions](plan/readme.md) · [Build and verification](#verification)

[Gromov’s questions](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) provide the numbering used below.

## Rigidity and flexibility

We keep the two questions numbered 77 separate. 🟢 marks a proved statement with the scope given in its row. 🟡 marks a partial answer to a broader question.

| Question | Status | What we prove in Lean |
| --- | --- | --- |
| [76 · Cartan rigidity](76-rigidity/readme.md) | 🟢 Proved | For $q<s$, a generic Euclidean immersion is [locally unique up to rigid motion](76-rigidity/lean/gromov/rigidity/manifold.lean#L83) among smooth maps inducing its metric. |
| [77 · Infinitesimal inversion](77-micro/readme.md) | 🟢 Proved | A [finite-order differential right inverse](77-micro/lean/gromov/micro.lean#L100) exists generically for $q>s$. The [lower bound](77-micro/lean/gromov/lower.lean#L59) excludes $q\le s$. |
| [77 · Parametric microflexibility](77-micro/notes/lifting.md) | 🟢 Proved | Compact families of regular Euclidean solutions with common open representatives admit [lifts for a common short time](77-micro/lean/gromov/lifting/conclusion.lean#L124). |
| [De Leo · Smooth local openness](openness/readme.md) | 🟢 Proved | For $q>s$, the same generic family realizes [every sufficiently small smooth metric perturbation](openness/lean/gromov/joint.lean#L40). |
| [77 · Global uniqueness and multiplicity](77-multiplicity/readme.md) | 🟡 Partial | On connected sources admitting an immersion, our [multiplicity theorem](77-multiplicity/lean/gromov/freedom/multiplicity.lean#L83) gives generic uniqueness for $q<s$ and arbitrarily large finite-dimensional families for $q>s$, up to Euclidean motions. |
| [42 · Curved targets with a chart criterion](42-curved/notes/background.md) | 🟢 Proved | [Generic infinitesimal inversion](methods/lean/gromov/unification/background.lean#L38) holds for $q>s$ in every source dimension $n\ge1$ and any signature under the chart criterion. |
| [42 · Compact targets with locally analytic metrics](42-curved/notes/analytic.md) | 🟢 Proved | For all $n\ge1$ and $q>s$, we obtain [one finite rule](42-curved/lean/gromov/curved/analytic/manifold.lean#L48) in any signature if at each target point the metric is analytic in some chart of the given atlas. The maps can be smooth. |
| [42 · Arbitrary smooth nondegenerate target metrics](42-curved/readme.md) | 🟡 Partial | We cover all $q>s$ through $n=10$ and [further ranges](42-nonlinear/notes/next42.md), including $12\to80$ and $16\to139$. At $11\to67$, [any failure must be persistent](42-nonlinear/lean/gromov/curved_nonlinear/eleven.lean). |
| [Nonlinear lifting in curved targets](42-nonlinear/readme.md) | 🟢 Proved | Each proof of [`Case42 n q`](42-nonlinear/lean/gromov/curved_nonlinear/cases_result.lean#L45) gives smooth local openness and short parametric lifting on a generic family. |

## Embeddings and geometric PDEs

| Question | Status | What we prove in Lean |
| --- | --- | --- |
| [Local isometric embeddings](local/readme.md) | 🟢 Proved | Smooth Riemannian metric germs [embed locally](local/lean/gromov/local_decomp/local_embed.lean#L719-L725) in $\mathbb R^{s+n}$. For surfaces $\mathbb R^4$ suffices. For generic immersions the [joint conformal inversion and openness threshold](local/lean/gromov/local_decomp/conf_open.lean#L2109) is $q\ge s$. |
| [Local spacetime embedding](local/lean/gromov/local_decomp/spacetime_germ.lean) | 🟢 Proved | Every smooth Lorentzian four-metric of signature $(3,1)$ embeds locally and isometrically in $\mathbb R^{10,1}$. [Seven successive bends](local/lean/gromov/local_decomp/spacetime_germ/statement.lean) give the regular flat germ used in the proof. |
| [Lorentzian lifting and embeddings](lorentz/readme.md) | 🟢 Proved | Regular 4D Lorentzian immersions in $\mathbb R^{10,1}$ admit [short lifts](lorentz/lean/gromov/lorentz/lorentzian_lifting.lean#L273). The [global embedding](lorentz/lean/gromov/lorentz/algebraic.lean#L860) in $\mathbb R^{11,11}$ assumes a proper embedding into $\mathbb R^{11}$. |
| [78 · Equal metrics](78-metrics/readme.md) | 🟡 Partial | For $q>s$, [pairs inducing a common metric](78-metrics/lean/gromov/equal_metrics/gromov78.lean#L2011) give smooth $C^0$ approximation on compact subsets of $\mathbb R^n$ and on $T^n$. |
| [75 · Weighted metrics](local/lean/gromov/local_decomp/decomp75.lean) | 🟡 Partial | A regular flat germ gives a [global decomposition](local/lean/gromov/local_decomp/decomp75.lean#L417) into $n+1$ weighted pullbacks. We also give [explicit rank-one decompositions](local/lean/gromov/local_decomp/decomp75.lean#L1026). |
| [73–74 · Second-order openness on Euclidean space](higher-pde/notes/axis.md) | 🟢 Proved | For $n\ge1$ and $q>s+\binom{n+3}{4}$, [two proofs](checks/integration.lean) give one generic family on which we can correct the metric and symmetrized Hessian Gram tensor at all points, for every compact support pair. Universal existence for prescribed forms remains separate. |
| [Odd-degree differential Waring forms](higher-pde/notes/exact.md) | 🟢 Proved | For odd $p\ge3$ we realize every smooth symmetric field on $\mathbb R^n$ using a single formula depending on position and field value. Our [dimension bounds](higher-pde/notes/bounds.md) give $64\le m(4,3)\le84$ for such formulas. |
| [Higher-order PDEs](higher-pde/readme.md) | 🟢 Proved | Above the respective thresholds we correct [differential Waring forms](higher-pde/lean/higher_order_pde/waring/openness.lean#L399) and [von Kármán strains](higher-pde/lean/higher_order_pde/monge_ampere/openness.lean#L518) near a prescribed point. A small supported strain $e$ induces the curvature change $-C_2 e$. |
| [Geometric constraints](constraints/readme.md) | 🟢 Proved | Under explicit finite-jet conditions we construct localized corrections for [Yang–Mills Gauss law](constraints/lean/gromov/physics/yang_mills/nonlinear.lean#L78), [scalar curvature](constraints/lean/gromov/physics/scalar_curvature/nonlinear.lean#L732) and [Einstein initial data](constraints/lean/gromov/physics/einstein/nonlinear.lean#L1556). |

## Quantum rigidity and flexibility

[The quantum framework](quantum/readme.md) asks what a chosen experiment can recover and what can still move at fixed readings. The allowed motions matter. For instance, two qubit states can agree on the measured expectations even when every unitary preserving the measured operators fixes both states.

| Experiment | Lean result |
| --- | --- |
| [Quantize a fixed metric and one anchored germ](quantum/lean/gromov/quantum/fibres.lean) | In the counting-measure representation the generic sector is one-dimensional below the classical threshold and contains arbitrarily large localized codes above it. [Internal pulses](quantum/lean/gromov/quantum/intrinsic.lean) cannot expose a code through intrinsic readings. |
| [Control a finite quantum system](quantum/lean/gromov/quantum/experiment.lean) | If the original readings miss $k$ real directions, at most $k$ additional pulse sequences of length at most $k$ detect everything detectable with any finite sequence. A [cyclic unitary](quantum/lean/gromov/quantum/cycle.lean) attains both bounds. |
| [Measure with bounded error](quantum/lean/gromov/quantum/minimax.lean) | We compute the optimal worst-case error for a scalar expectation on an operator-norm ball of states. At a [pure qubit](quantum/lean/gromov/quantum/boundary.lean) the sharp transverse uncertainty for population at most $\delta\le 1/2$ is $2\sqrt{\delta(1-\delta)}$. |
| [Preserve measured operators](quantum/lean/gromov/quantum/commutant.lean) | A state moves under some preserving unitary exactly when a commutator detects an infinitesimal motion. Exponentiation gives an exact path. |
| [Invert a physical time block](quantum/lean/gromov/quantum/transfer.lean) | For a given OS semigroup, bounded approximate repairs of $I-T_\tau$ on the vacuum complement characterize a positive decay rate with sharp constants. The four-dimensional continuum estimate remains open. |
| [Correct a source under refinement](quantum/notes/refinement.md) | An odd local measurement bounds physical norm loss. A separate paper argument controls bare spatial plaquette sums at selected isotropic weak couplings. It does not control states normalized after propagation. |
| [Change the vacuum with static sources](quantum/notes/interactions.md) | [A sharp variational equivalence](quantum/lean/gromov/quantum/interactions/static.lean) reads the excitation threshold from changes in ground energy for dense source vectors. The [interaction between separated loops](quantum/notes/vacuum-strip.md) is a fixed-spacing paper calculation with formal algebra and operator bounds. |

## Constraints and quantum fields

| Question | Status | What we prove in Lean |
| --- | --- | --- |
| [Einstein constraints at a loss of rank](constraints/notes/vacuum.md) | 🟢 Proved | One additional curvature derivative [recovers all ten directions](constraints/lean/gromov/physics/einstein/augmented/vacuum_example.lean#L2108) on a vacuum example. At the flat background a [bounded weak solver](constraints/lean/gromov/physics/einstein/flat_correction/solver.lean#L154) corrects precisely the sources with ten vanishing moments. |
| [Cost of a localized repair](constraints/notes/nonlinear.md) | 🟢 Proved | On our rescaled vacuum family we find the [sharp linear cost](constraints/notes/shrinking.md) and a matching small-data weak nonlinear estimate. [Three backgrounds](constraints/notes/cost-law.md) control the worst linear cost for each source. |
| [Finite observations of vacuum data](constraints/notes/observation.md) | 🟢 Proved | Any finite continuous measurement can give [identical readings](constraints/lean/gromov/physics/observation/vacuum.lean#L24) on two weak solutions with separated spatial curvature components. We compute the exact worst-case error for a projected component. |
| [Yang–Mills Gauss law](constraints/lean/gromov/physics/yang_mills/prolonged.lean) | 🟢 Proved | Adding $D_A^2 F_A$ to the rank test gives a gauge-covariant right inverse of order at most three and exact local corrections preserving support. An explicit cubic connection passes this test where the first test fails. |
| [Weak Gauss law on the unit ball](constraints/lean/gromov/physics/yang_mills/weak_gauss.lean) | 🟢 Proved | At the flat $SU(2)$ connection, zero total color charge is necessary and sufficient. Along one near-flat family the correction norm stays bounded for each neutral source and grows like $1/\lvert\varepsilon\rvert$ for each fixed charged source. |
| [Yang–Mills on a cylinder](ym/lean/ym_mass_gap/quantum/ym2_d.lean#L525) | 🟢 Proved | The two-dimensional $SU(2)$ character system has sharp decay rate $3g^2 L/8$. |
| [Four-dimensional Wilson lattice](ym/readme.md) | 🟢 Proved | For $SU(2)$ and $0<\beta<1/72$ we obtain the infinite-volume limit on local observables and a [transfer bound](ym/lean/ym_mass_gap/lattice/wilson4_d.lean#L6638) with one-step rate at least $-\log(72\beta)$. |
| [Wilson plaquette excitation](ym/lean/ym_mass_gap/lattice/excitation.lean) | 🟢 Proved | A centered spatial plaquette gives a nonzero state orthogonal to the vacuum for $0<\beta<1/72$. Its one-step correlation is at least $\beta^4/4096$ on a smaller explicit interval. |
| [Wilson transfer operator](ym/lean/ym_mass_gap/volume_gap.lean) | 🟢 Proved | On every periodic spatial box and for $\beta\ge0$, the gauge-projected $SU(2)$ transfer operator is compact and positive with a [simple top eigenvalue](ym/lean/ym_mass_gap/volume_gap/transfer_operator.lean#L1045). Its [iterated kernel](ym/lean/ym_mass_gap/volume_gap/transfer_kernel.lean#L1250) gives the Wilson partition function. For $0\le\beta<1/72$ the [gap in lattice units](ym/lean/ym_mass_gap/volume_gap/strong_coupling.lean#L564) is uniform over all large cubic boxes. |
| [Plaquette correlations at every coupling](ym/lean/ym_mass_gap/plaquette_decay.lean) | 🟢 Proved | For every $\beta>0$ and every weak limit of our periodic boxes, the covariance $f(k)$ of a spatial plaquette with its $k$th time translate is [positive and log-convex](ym/lean/ym_mass_gap/plaquette_decay/all_beta_positivity.lean#L3253). We find $\log f(k)/k\to\log r$ with $\beta^4e^{-28\beta}/(16(64+\beta^4))\le r\le1$. Below an explicit coupling near $10^{-105}$, decay along a plane diagonal is strictly faster than along an axis. The limit over all directions in [Chatterjee’s Problem 5.1](https://arxiv.org/pdf/1803.01950#page=9) then [does not exist](ym/lean/ym_mass_gap/plaquette_decay/anisotropy.lean#L1848) as written. |
| [Wilson loops and center vortices](ym/lean/ym_mass_gap/strings.lean) | 🟢 Proved | On the periodic torus $(2m)^3\times2M$ and for every real $\beta$, an $SU(2)$ Wilson loop with sides $R\le m$ and $T\le2M$ obeys the [vortex-ratio bound](ym/lean/ym_mass_gap/strings/confinement.lean#L4106) $\lvert\langle W_{R\times T}\rangle\rvert\le8^{T/2M}r^{RT/4mM}$. The ratio $r=(Z-Z_{03})/(Z+Z_{03})$ compares the partition function with its center-twisted version. Exponential decay of $r$ in the cross-section $4mM$ [would give the area law](ym/lean/ym_mass_gap/strings/confinement.lean#L4290). Bounding $r$ remains open. |
| [Infrared proposals for the vacuum](ym/notes/neon-vacuum.md) | 🟡 Partial | One smooth compactly supported $SU(2)$ connection keeps $\tfrac12\int\lvert A^g\rvert^2\ge1/432$ under [every admissible gauge transformation](ym/lean/ym_mass_gap/infrared/discriminating.lean#L1339). This infimum scales as $\lambda^{-1}$ under $A_\lambda(x)=\lambda A(\lambda x)$. Our comparison of the Greensite and Cornwall proposals and the virial bound for the lattice ground state are paper arguments with formal algebra. |
| [Continuum target for $SU(2)$](ym/lean/ym_mass_gap/assembly.lean) | 🟢 Proved | The unit quaternions give the [first concrete gauge group](ym/lean/ym_mass_gap/continuum_target/assembly/su2_gauge.lean#L530) for our target, with $C_A=2$. Every gauge group has [finite spanning lists](ym/lean/ym_mass_gap/continuum_target/assembly/labels_and_stress.lean#L220) of invariant labels at each dimension. A classically traceless stress tensor [contradicts the trace law](ym/lean/ym_mass_gap/continuum_target/assembly/labels_and_stress.lean#L331). In any field theory meeting the target axioms, boosts give centered states with [arbitrarily high energy edge](ym/lean/ym_mass_gap/continuum_target/assembly/unbounded_edge.lean#L484). No theory is constructed. |
| [Four-dimensional continuum Yang–Mills](ym/readme.md) | 🟡 Partial | We test whether the [signed vacuum response](ym/notes/vacuum.md) leaves a positive cost per unit of flexibility. A separate [thermal estimate](ym/notes/thermal.md) targets the same [mass threshold](ym/lean/ym_mass_gap/final.lean). The dynamical bounds and continuum construction remain open. |

## How we construct local inverses

Write $L_f=D\Phi_h(f)$. We ask which derivatives of the formal adjoint equation $L_f^*u=v$ determine the **value** of $u$ at a point. If a finite-order differential operator $B_f$ recovers that value with smoothly varying coefficients, taking formal adjoints gives

$$
B_f L_f^* = I \quad\Longrightarrow\quad L_f B_f^* = I.
$$

This gives a correction that preserves support. We use [rank variation](higher-pde/lean/higher_order_pde/engine/poly_pencil.lean#L32) to find such rules, [jet avoidance](methods/lean/gromov/avoid.lean) to control where they apply and [localized Nash–Moser iteration](higher-pde/lean/higher_order_pde/engine/generalized_nash.lean#L620) to solve nonlinear equations under the required estimates.

For a right inverse $R$, the complementary projection $I-RL$ isolates motions that preserve the data to first order. [Our research plan](plan/notes/program.md) explains how to distinguish these motions from symmetries, how to measure the cost of a correction and where the analogy to a quantum transfer operator stops. The [Yang–Mills research map](ym/notes/bending/results.md) follows this method through stress measurements and fixed-spacing estimates. The [crossover audit](ym/notes/crossover.md) and [scaling test](ym/lean/ym_mass_gap/lattice/survival.lean) explain why a fixed-lattice gap alone cannot settle the continuum question.

## Next questions

- Can we exclude the [persistent obstruction](42-nonlinear/notes/eleven.md) at $11\to67$ for arbitrary smooth targets?
- Can the [signed vacuum response](ym/notes/vacuum.md) cancel the entire cost of a physical deformation as the cutoff is removed? Our [prediction test](ym/lean/ym_mass_gap/vacuum/prediction.lean) asks for one lower bound across a total family of states.
- Can a centered Wilson loop retain a nonzero correlation at a fixed physical time while the [transfer operator](ym/lean/ym_mass_gap/lattice/mass_gap_transfer.lean) contracts uniformly over physical time intervals?
- Can we bound the [center-vortex ratio](ym/lean/ym_mass_gap/strings/confinement.lean#L1916) at any $\beta\ne0$? Exponential decay in the torus cross-section would give the area law for limits of even tori.
- Can the [two-volume defect](ym/lean/ym_mass_gap/volume_gap/transfer_operator.lean#L1895) stay below $1/1000$ at weak coupling, at a scale $t$ proportional to the physical length? It would give a transfer gap of order $1/t$ on all larger boxes.

## Verification

Run the following commands from `math/` with the [pinned toolchain](lean-toolchain). The first command prepares the dependencies and builds the base library. The second builds all registered proof modules and the regional draft. The integration check imports results across libraries in one Lean file.

```sh
./bootstrap.sh
./verify.sh build
./verify.sh integration
./verify.sh list
./verify.sh bending
```

Run `./verify.sh` without arguments for the base proof replay or `./verify.sh rigidity` for a whole module. A named result check builds its module, checks theorem axioms and any corresponding statement file, then replays the export with Lean’s paranoid checker. For Yang–Mills use `./verify.sh ym-vacuum`, `./verify.sh ym-thermal` or `./verify.sh ym-final`. The Wilson lattice modules have the checks `volume-gap`, `plaquette-decay`, `strings`, `infrared` and `assembly`. The [project map](ym/readme.md) lists the supporting modules.

The [shared methods](methods/readme.md) and [research plan](plan/notes/roadmap.md) explain connections between projects. Each subject keeps its arguments in `notes/`, proofs in `lean/` and numerical work in `experiments/`. Lean module paths are lowercase. Mathematical namespaces keep their original spelling.
