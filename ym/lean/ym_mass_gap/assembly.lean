module

public import ym_mass_gap.vacuum.assembly.spacing
public import ym_mass_gap.vacuum.assembly.bochner_gauss
public import ym_mass_gap.self_rotor.assembly.equivalences_and_controls
public import ym_mass_gap.continuum_target.assembly.labels_and_stress
public import ym_mass_gap.continuum_target.assembly.unbounded_edge
public import ym_mass_gap.continuum_target.assembly.crossing_obstruction
public import ym_mass_gap.continuum_target.assembly.su2_gauge
public import ym_mass_gap.assembly.synthesis

/-! # Public assembly module for NEON 5 (4D Yang–Mills proof search)

Re-exports all verified Lean modules across the three mathematical interfaces
(`vacuum`, `self_rotor`, `continuum_target`) and their cross-directory `synthesis`:

* `ym_mass_gap.vacuum.assembly.spacing`: exact spacing analysis and regime taxonomy
  for `Final.from_flexibility` / `PredictionTest` (quadratic obstruction, unbounded-edge
  impossibility, divergent-schedule impossibility, fast-spacing collapse to `Survives`,
  and adversarial 2-moment `Prediction` counterexample).
* `ym_mass_gap.vacuum.assembly.bochner_gauss`: general-$G$ adjoint Casimir Bochner
  coefficients, 3-layer Gauss outer bounds (`47/8` for `N ≥ 5`, `41/7` for `N ≥ 6`),
  unconditional obstruction of `Final.from_gauss` and integrated Bakry–Émery, `Split`
  shift invariance, and orbit-space submersion sign analysis.
* `ym_mass_gap.self_rotor.assembly.equivalences_and_controls`: exact equivalences
  `Matches ↔ Tendsto`, `Seen ↔ Tendsto`, `odd_test ↔ opNorm`, `Drops ↔ Sparse`,
  adjoint-action Gram identity (`V_adj` control), `ℓ¹` Baire `LocallyTotal` construction,
  gap-0 `ℓ²` counterexamples (dense meagre sparse set, non-`LocallyTotal` obstruction,
  dense span `Periods.loss` counterexample), diagonal `CutoffMean` counterexample, and
  trivial `β ≡ 0` witness of `ThermalBridge.Wilson.Calibrated`.
* `ym_mass_gap.continuum_target.assembly.labels_and_stress`: finite-dimensionality
  and constructive finite spanning bases (`Reference.span`) for every `g : Gauge`,
  impossibility of traceless `Stress` under `Fields.linear` + `TraceLaw`, and explicit
  covariant trace-anomaly stress label `belinfantePlusTrace`.
* `ym_mass_gap.continuum_target.assembly.unbounded_edge`: Lorentz-boost law identity
  and unconditional unboundedness of detector edges in every Poincaré-covariant
  Wightman field theory `Fields g S`.
* `ym_mass_gap.continuum_target.assembly.crossing_obstruction`: crossing-slope
  obstruction `limsup b_t* / log t ≤ σ` and two-loop asymptotic-freedom obstruction for
  finite-crossing `ThermalBridge.Wilson.Control` schedules.
* `ym_mass_gap.continuum_target.assembly.su2_gauge`: concrete `SU(2) ≃ S³ ⊂ ℍ`
  presentation `su2Gauge : ContinuumTarget.Gauge`, `nonempty_gauge : Nonempty Gauge`,
  and simplicity of `su(2)` and `YMMassGap.su3`.
* `ym_mass_gap.assembly.synthesis`: cross-directory obstructions combining `Fields`
  with `PredictionTest` and `GaussTest`, and `problem_of_vacuum_discharged_nonempty`.
-/
