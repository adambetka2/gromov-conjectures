# Yang–Mills geometry and the mass gap

**Our main question is why the vacuum cannot cancel the entire energy cost of a physical deformation.** We measure flexibility and rigidity on the same state, then ask what survives as we remove the cutoff. The four-dimensional continuum problem is open.

[Start in final.lean](lean/ym_mass_gap/final.lean) · [Vacuum argument](notes/vacuum.md) · [Thermal argument](notes/thermal.md) · [Finite boxes](notes/boxes.md) · [Exact target and assumptions](notes/final.md)

| Where to work | Lean modules | What remains |
|---|---|---|
| **Primary · vacuum flexibility and rigidity** | [Detector](lean/ym_mass_gap/vacuum/detector.lean) → [balance](lean/ym_mass_gap/vacuum/balance.lean) → [prediction](lean/ym_mass_gap/vacuum/prediction.lean) → [sector](lean/ym_mass_gap/vacuum/sector.lean) | Derive a bound on the signed response for the same filtered deformation, uniformly in physical units. [Gauss](lean/ym_mass_gap/vacuum/gauss.lean) and [magnetic force](lean/ym_mass_gap/vacuum/force.lean) give additional tests. |
| **Independent · thermal transfer** | [Two Wilson volumes](lean/ym_mass_gap/thermal_bridge/wilson.lean) → [physical scale](lean/ym_mass_gap/thermal_bridge/trajectory.lean) → [periodic transfer](lean/ym_mass_gap/thermal/transfer.lean) | Establish the finite-volume estimate on the physical trajectory and identify the correlations with one continuum phase. |
| **Independent · finite boxes** | [Haar integrals](lean/ym_mass_gap/torus/grid.lean) → [one box](lean/ym_mass_gap/torus/box.lean) → [rigid or flexible](lean/ym_mass_gap/torus/bulk.lean) → [strip of couplings](lean/ym_mass_gap/torus/strip.lean) | Bound partition functions at complex coupling, or one number on one box. [What is known and what fails](notes/boxes.md) |
| **Shared · continuum** | [Fields and theory](lean/ym_mass_gap/continuum_target/target.lean) → [spectral statements](lean/ym_mass_gap/shared/target.lean) → [one endpoint](lean/ym_mass_gap/final.lean) | Construct the specified nontrivial theory for each gauge group and justify its short-distance prescription independently. |

Both approaches use `Final.AtMass`. We can [combine force and periodic readings](lean/ym_mass_gap/final/windows.lean) when they measure the same correlations. Neither approach requires the other to succeed.

## Research library

- **Origins and tools** · [From Gromov to vacuum geometry](notes/bending/results.md) · [Bending](notes/bending.md) · [Rigidity](notes/rigidity.md) · [Recovery](notes/recovery.md) · [Descent](notes/descent.md) · [Prior art](notes/bending/prior-art.md)
- **Vacuum** · [Feedback](notes/feedback.md) · [Response](notes/response.md) · [Cancellations](notes/crossing.md) · [Turning](notes/turning.md) · [Self rotor](notes/self-rotor.md) · [Axis](notes/axis.md) · [Shear](notes/shear.md) · [Rotation](notes/rotation.md)
- **Wilson lattice** · [Finite boxes](notes/boxes.md) · [Lattice](notes/lattice.md) · [Rigidity step](notes/rigidity-step.md) · [Three times](notes/final/three-times.md) · [Weak box](notes/bending/weak-box.md) · [Three colors](notes/bending/three.md) · [Row](notes/row.md) · [Walls](notes/walls.md)
- **Scope and construction** · [Results by dimension](notes/overview.md) · [Continuum target](notes/continuum-target.md) · [Construction](notes/construction.md) · [Wightman comparison](notes/wightman.md) · [Crossover](notes/crossover.md)
- [Proofs](lean/) · [Notes](notes/) · [Experiments](experiments/) · [Data](data/)

## Checking the proofs

From the math directory, run `./verify.sh ym-vacuum`, `./verify.sh ym-thermal` or `./verify.sh ym-torus` for a single route and `./verify.sh ym-final` for the combined endpoint. The [registry](../checks/targets.tsv) also lists checks for the underlying modules, including `ym-thermal-bridge`.

For the optional joint checks, run `python3 ym/experiments/bending/joint/verify.py PATH --replay` from math. Supply a directory containing QuantitativeRFLean and YMSpin. The [input hashes](pins/bending/joint/pins.json) identify the two independent source trees. The [Wightman comparison](notes/wightman.md) uses separate external inputs.
