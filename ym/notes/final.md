# One continuum target for four-dimensional quantum Yang–Mills

[final.lean](../lean/ym_mass_gap/final.lean) · [Shared definitions](../lean/ym_mass_gap/shared/target.lean) · [Definition audit](continuum-target.md) · [Spectral comparison](wightman.md) · [Verification targets](../../checks/targets.tsv)

**Open problem.** `Final.Problem tables` asks for a nonempty class of gauge presentations and, for each presentation, a continuum theory with a positive finite gap. Both the theory and the mass may depend on the group. The perturbative prescription `tables` is fixed first. The same theory must pass the field, short-distance and spectral tests. No result here constructs that family.

We work first on [vacuum flexibility and rigidity](vacuum.md). The [thermal route](thermal.md) can certify the same mass independently. Neither result is an assumption of the other.

## What we checked

For the joint energy-momentum law $\mu_x$ of a state $x$, `AtMass Q m` means

$$
m>0,\qquad
\forall x,\quad\mu_x(0<p^0<m)=0,\qquad
\forall\varepsilon>0\ \exists x,\quad\mu_x(m\le p^0<m+\varepsilon)>0.
$$

This is the positive finite supremum of excluded intervals in [Jaffe and Witten, pp. 5–6](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6). The vacuum at zero is allowed. A continuous threshold and an atom at the edge both work. Uniqueness concerns the mass of a fixed theory. It says nothing about uniqueness of the theory.

- `sharp_iff`, `unique_mass` and `exact_target` prove agreement with the existing [continuum formulation](../lean/ym_mass_gap/continuum_target/target.lean).
- `word_test` and `word_near` let us use finite products of smeared fields on the vacuum. Their span is dense. Some word detects every neighborhood from the right, and the word can depend on the neighborhood.
- `problem_iff_correlations` requires a common decay rate on all centered words, with prefactors and arbitrarily late observation times allowed to vary by word.
- The independent [Wightman comparison](../lean/wightman/wightman_gap.lean) checks `AtMass` against the November joint spectral projections. It assumes W0 and matching real-time autocorrelations on two families with dense spans. The proof uses uniqueness of characteristic functions. The comparison neither identifies the two field algebras nor supplies those matches.

## What would finish a proof

1. **Identify the theory.** Justify the [compact connected gauge presentations](../lean/ym_mass_gap/continuum_target/labels.lean) for the intended groups. Establish the correspondence of filtered observables after renormalization and null relations. `Fields.linear` preserves classical identities in one direction. `detected` rules out loss of a field whenever a prescribed short-distance test separates it from zero. It does not by itself separate every field.
2. **Construct it.** Derive the [correlation and Wilson coefficient tables](../lean/ym_mass_gap/continuum_target/short_distance.lean) independently and realize all requirements of `Theory`, including the stress Ward identity, trace normalization and operator product expansion. `impossible_tables` shows that changing only the empty-word prediction to zero defeats existence, since the unit vacuum predicts one. Arbitrary coefficients cannot settle the problem.
3. **Prove an infrared estimate for those same fields.** Each implication below needs its own physical input. One successful route would suffice for the given theory.

## The vacuum approach

[`vacuum_iff`](../lean/ym_mass_gap/final.lean#L42) identifies what the net bending, curvature and signed vacuum response must retain per unit of filtered energy. It is an equivalence after supplying a matched [family](../lean/ym_mass_gap/vacuum/sector.lean). Our task is to bound the terms from the dynamics. The tests below ask for information about the same centered states.

| Lean result | Missing input | Conclusion |
|---|---|---|
| `from_flexibility` | [Prediction error](../lean/ym_mass_gap/vacuum/prediction.lean) at a prescribed spacing and the signed bound for a total family, with one common positive rate | $m\ge\delta$ |
| `from_gauss` | [Gauge derivative estimates](../lean/ym_mass_gap/vacuum/gauss.lean) and a bound on the signed response after retaining only the guaranteed bending | $m\ge\delta$ |
| `from_vacuum` | Full signed remainder test on every nonzero centered probe | $m\ge\delta$ |
| `from_returns` | [Matched centered responses](self-rotor/force.md) with a late fractional drop on a nonmeagre set of probes in a continuous family whose every open patch spans densely | A unique positive finite mass |
| `from_shear` | [Ward and spectral data](../lean/ym_mass_gap/axis_continuum.lean) for the measured shear, matched signed responses and the specified small mean over scales | $m\ge s_0/2^{j+1}$ at unboundedly many indices |

`problem_of_vacuum` assembles these obligations for the full target when a continuum construction and the full remainder test are provided for each group. The cubic $SU(2)$ constants in `from_gauss` have to be justified anew for other geometries.

## The thermal approach

### A test at three fixed times

[Derivation and counterexample](final/three-times.md) · [Continuum proof](../lean/ym_mass_gap/thermal/periods.lean) · [Wilson kernel](../lean/ym_mass_gap/thermal/slab.lean)

Set $D_x(s)=\operatorname{Re}\langle x,T(s)x\rangle$ and $L_x(s)=D_x(s)-D_x(s+h)$. At fixed $s\ge0$ and $h>0$, a positive lower bound $\delta$ is equivalent to

$$
L_x(s+h)\le e^{-\delta h}L_x(s)
$$

on a dense set of states. `sharp_three_times` also characterizes the sharp mass by failure at every larger rate. Only three time arguments occur. We test every finite complex linear combination of compactly smeared field words, which requires their cross terms. No finite data set is claimed to decide the problem.

| Lean result | Missing input | Conclusion |
|---|---|---|
| `from_thermal` | [Calibrated Wilson response](../lean/ym_mass_gap/thermal_bridge/trajectory.lean) and the phase identification at successful durations | $m\ge\log(125/98)/A$ |
| `from_three_times` | One refining [Wilson sequence](../lean/ym_mass_gap/thermal/slab.lean) and agreement of two successive differences on the dense set, at step $2\tau$ | $m\ge\log(125/98)/\tau$ |
| `from_periods` | [Periodic traces](../lean/ym_mass_gap/thermal/periods.lean) reproducing the two differences at step $h$. [An alternative](../lean/ym_mass_gap/periodic_square.lean) uses one symmetric torus per cutoff | $m\ge\log(125/98)/h$ |
| `from_periodic` | [Periodic second and fourth moments](../lean/ym_mass_gap/periodic.lean) with matched individual words at the given sequence of times | $m\ge\log(125/98)/\tau$ |
| `from_mixture` | [Phase losses](../lean/ym_mass_gap/periodic_phase.lean) continuous on a full-support mixture, with convex rescaled sequences and late tests on their mean | $m\ge\log(125/98)/h$ |
| `from_refinement` | [Wilson cutoffs](../lean/ym_mass_gap/rigidity_step/continuum.lean) passing the defect test and matching all centered word correlations at the requisite positive times under refinement | $m\ge\log(125/98)/\tau$ |
| `from_boxes` | One [passed box](boxes.md) per cutoff, for any compact simple group and any action, and two matched correlation differences per state | $m\ge\log(125/98)/\tau$ |
| `from_strip`, `from_scaling`, `from_paths`, `from_one_box` | [Bounds that yield these boxes](boxes.md#what-would-finish-the-infrared-part), with the same matching | as above, with $\tau$ fixed by the stated constants |
| `from_calibration` | Only the matching, at [calibrated couplings](boxes.md) which exist for every gauge group | $m\ge\log(125/98)/\tau$ |
| `from_cubes` | The passed boxes and [normalized correlations on symmetric tori](../lean/ym_mass_gap/torus/cubes.lean) with one bound on their fourfold reflections | $m\ge\log(125/98)/h$ |

The slab and calibrated Wilson calculations use $SU(2)$. Their implications are stated for any `Q` satisfying the matching premise. They give no automatic identification even for $SU(2)$. The lattice results in [boxes](boxes.md) hold for every compact group. All the abstract matching predicates require an actual realization by Yang–Mills observables. The [periodic estimates](../../quantum/notes/periodic-limit.md) also require positive transfer data with a small partition defect.

### The remaining scale question

The other [positive-time argument](wightman/positive-time.md) proposes a match for the November formulation. The analytic continuation, physical insertions and passage through its continuum hierarchy remain paper arguments. A translation into the local `Reference` and `Theory` would be a further result.

`thermalSteps D Z` fixes the period sequence and the log partition tables before the auxiliary block length is selected. `thermal_floor` proves that, if this set is nonempty and every successful duration matches the **same** selected phase on a total family, then its infimum $\theta$ is positive and $m\ge\log(125/98)/\theta$. Neither nonemptiness at the physical couplings nor the matching is proved. The input type allows numerical tables and does not by itself authenticate their Wilson origin.

## Replay

From the math directory, `./verify.sh ym-final` runs the [statement checks](../lean/ym_mass_gap/final/statement_audit.lean) and [declaration audit](../lean/ym_mass_gap/final/audit.lean), then replays the export. For the individual routes use `./verify.sh ym-vacuum`, `./verify.sh ym-thermal` and `./verify.sh ym-torus`. The [Wightman comparison](wightman.md) runs separately with `./verify.sh wightman` and checks the pinned source hashes. The local target does not import the comparison.
