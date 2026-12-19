module

public import ym_mass_gap.rotation_shear.geometry
public import ym_mass_gap.rotation_shear.contraction
public import ym_mass_gap.rotation_shear.spectral_sum_rule
public import ym_mass_gap.rotation_shear.critical_window
public import ym_mass_gap.rotation_shear.two_mode_witness
public import ym_mass_gap.rotation_shear.falsification

/-!
# Quantum rigidity, flexibility, and rotation-shear contraction (`ym_mass_gap.rotation_shear`)

Public entry point for Independent Attack Route 2 on continuum 4D Yang–Mills
`YMMassGap.ContinuumTarget.Theory R`:

- `rotation_shear.geometry`: exact `SO(4)` rotation-shear constants `K_rot`,
  `lam_rot`, `contractionConst`, Hopf `S³` angular integrals, the 4D
  polarization Frobenius identity & `√(13/2)` bound, and 1D cell-bracketing
  clearance (`3/28` beyond the `1/7` subtree radius).
- `rotation_shear.contraction`: complete dyadic tree contraction, inter-scale
  heat-padding interpolation, Cesàro `Axis.SmallMean` transfer, and
  `mass_gap_of_rotation_shear_contraction` wired directly to `Final.from_shear`.
- `rotation_shear.spectral_sum_rule`: 4D conserved Källén–Lehmann stress-tensor
  decomposition into spin-2 (`ρ₂`) and spin-0 trace (`ρ₀`), exact channel sum
  rule `9 s² Π_{01,01} = 12 s p² Π_{12,12} + E² p² Π_trace`, and connection to
  `ContinuumTarget.Assembly.Stress.traceless_impossible`.
- `rotation_shear.critical_window`: sharp analysis of the critical spacing
  window (`h_n ~ κ_n⁻¹` to `κ_n^(-1/2)`), separating the 2-moment `κ_n h_n`
  wall from the physical semigroup `κ_n h_n²` wall (`δ < Γ − (α/6) Γ²`), plus
  non-circular dynamical discharges of `Final.from_flexibility` and
  `Final.from_returns`.
- `rotation_shear.falsification`: falsification-first Lean proofs showing why
  free massless Maxwell (`U(1)`) and free massless scalar (`φ`) fail trace
  anomaly, rotation-shear contraction, and non-abelian bending and escape all
  three mass-gap triggers.
-/
