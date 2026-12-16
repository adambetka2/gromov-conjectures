# Checking the mass definition against the November Wightman interface

The single target is [YMMassGap.Final.Problem](../lean/ym_mass_gap/final.lean).
[wightman_gap.lean](../lean/wightman/wightman_gap.lean) imports that file. Its second import is the
[November Wightman interface](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Wightman.lean).
Only this comparison requires the external files.

The [positive-time argument](wightman/positive-time.md) describes a way on paper
to produce a total family in the external theory using separated
Wilson measurements. It isolates the remaining uniform scale estimate.

## The checked statement

Suppose two descriptions supply families $x_i$ and $y_i$, each spanning a dense
complex subspace in its own Hilbert space, and
$$
\langle x_i,U(t,0,0,0)x_i\rangle =
\langle y_i,U'(0,0,0,t)y_i\rangle\qquad(i\in I,\ t\in\mathbb R).
$$
The second description satisfies its W0 axioms. The first is a local
`ContinuumTarget.Theory`. Then `atMass_iff_projection` proves

$$
\texttt{Final.AtMass}(Q,m)
\iff
0<m\ \land\ m=\sup\{d>0 : E'(\{p:0<p^0<d\})=0\},
$$

where equality to a supremum means **least upper bound in the reals**.
This excludes the unbounded case. There is no assumption of a particle pole.

* `energy_law` proves equality of the one-dimensional energy laws from
  uniqueness of characteristic functions. The local time coordinate is first.
  The comparator places time last and uses a Euclidean pairing in its
  characteristic function. On the time axis the signs agree.
* `zero_on_total` uses self-adjointness and idempotence to turn zero diagonal
  measure into vanishing of the projection. Its kernel is closed.
* `openGap_iff_projection` uses these facts and the local
  [closed energy bands](../lean/ym_mass_gap/continuum_target/word_bands.lean)
  to identify every excluded open interval.
* `projection_zero` also proves the comparator test directly from W1 cyclicity.
  The same threshold must apply to all words. Small intervals
  $[1/(k+1),m-1/(k+1)]$ cover the open strip as $k$ varies.

## What this checks for Clay

[Jaffe and Witten, pp. 5–6](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6)
specify spectral exclusion and a finite positive supremum on the same
nontrivial theory. `Final.sharp_iff` and the comparison above give that
spectral meaning. They establish no positive excluded interval by themselves.

The local formulation already has a common dense invariant domain, locality,
covariance, tempered products, vacuum cyclicity, the forward spectrum, a
stress Ward identity, a nonzero curvature excitation and a trace test. Several
substantive identification tasks remain.

1. [Gauge](../lean/ym_mass_gap/continuum_target/labels.lean) uses
   connected compact Lie presentations with simple Lie algebra. The [external
   presentation](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Geometry.lean)
   uses closed unitary matrix groups, with simplicity separately imposed on
   their Lie algebras. A theorem transporting all presentations and observable
   labels has not been supplied.
2. [Fields.linear](../lean/ym_mass_gap/continuum_target/fields.lean)
   imposes identities of classical polynomials on smooth jets. Its converse
   is absent. Justify the physical filtered observable space after null
   relations and operator mixing. The external reconstruction has its own
   projected labels and faithfulness requirement.
3. [Reference](../lean/ym_mass_gap/continuum_target/short_distance.lean)
   supplies coefficient tables. Their perturbative origin needs independent
   justification. [ReferenceCheck](../lean/ym_mass_gap/continuum_target/reference_check.lean)
   proves that even replacing only the empty-word prediction by zero can
   rule out every theory. Nor is the local smeared, all-spectator OPE
   automatically an instance of the external separated correlation data.
4. Instantiate the continuum theory, identify the autocorrelations if
   using this comparison, and prove a positive common gap. Importing two
   interface files does not perform the
   [continuum construction](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean)
   or verify its full proof.

## Replay

From the math directory run

```sh
./verify.sh ym-final
sh checks/wightman.sh
```

For an offline comparison supply the source tree as
`sh checks/wightman.sh /path/to/OpenAI-YM-20261104/lean`.
The script verifies the two Git blob hashes against commit
`c1bb5a5566b2bad9d593980d470439f815895317`, compiles the original files in
a temporary directory with this project's toolchain, checks the axiom lists,
and runs the paranoid export check. The original `geometry.lean` uses a
deprecated spelling of `Set.mem_ofPred_eq` under this toolchain.
