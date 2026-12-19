module

public import ym_mass_gap.rotation_shear.geometry
public import ym_mass_gap.rotation_shear.shear_engine
public import ym_mass_gap.rotation_shear.contraction
public import ym_mass_gap.rotation_shear.spectral_sum_rule
public import ym_mass_gap.rotation_shear.critical_window
public import ym_mass_gap.rotation_shear.two_mode_witness
public import ym_mass_gap.rotation_shear.noncircular_bridge
public import ym_mass_gap.rotation_shear.falsification

/-!
# Quantum rigidity, flexibility, and rotation-shear contraction (`ym_mass_gap.rotation_shear`)

Public entry point for Independent Attack Route 2 on continuum 4D Yang–Mills
`YMMassGap.ContinuumTarget.Theory R`:

- `rotation_shear.geometry`: exact `SO(4)` rotation-shear constants `K_rot`,
  `lam_rot`, `contractionConst`, exact 4D diagonal-transport & coordinate-plane
  rotation-flux identities in any real vector space `V`, explicit 3-variable Hopf
  `S³` surface integrals (`Vol(S³) = 2π²`, `∫ ‖ω₁₂ n‖ = 4π²/3`,
  `∫ z(T(n, ω₁₂ n)) ≤ 2π(3 O + D)`), the 4D polarization Frobenius identity &
  `√(13/2)` bound, and 1D cell-bracketing clearance (`3/28` beyond `1/7`).
- `rotation_shear.shear_engine`: first-principles analytic mechanisms derived
  without external axioms — `‖S.T t‖ ≤ 1` and derived scale-4 heat-padding
  monotonicity `sector_paddedOp_opNorm_mono`, depth-`j` Option 1 & Option 2 tree
  evaluations, full-support `IsOpenPosMeasure` character extraction
  (`character_pointwise_of_full_support`), transverse-reflection spectral-radius
  bound (`opNorm_le_of_even_powers_dense`), `15/16` torus extension, opposite-slab
  rank-one cut inequality, and gapped converse decay `L⁴ e^{-m L} ‖S₀‖ → 0`.
- `rotation_shear.contraction`: complete dyadic tree contraction, inter-scale
  heat-padding interpolation, Cesàro `Axis.SmallMean` transfer,
  `mass_gap_of_rotation_shear_contraction`, the first-principles end-to-end
  theorem `mass_gap_of_semigroup_character_tree` wired directly to `Final.from_shear`,
  and the exact gapped converse dichotomy `gapped_theory_padded_shear_smallMean`.
- `rotation_shear.spectral_sum_rule`: 4D conserved Källén–Lehmann stress-tensor
  decomposition into spin-2 (`ρ₂`) and spin-0 trace (`ρ₀`), exact channel sum
  rule `9 s² Π_{01,01} = 12 s p² Π_{12,12} + E² p² Π_trace`, direct `Theory R`
  trace-anomaly state construction (`theory_exists_nonzero_trace_state`,
  `theory_trace_detector_edge_bound`, `theory_stress_conserved_inner`), and
  massive exponential decay vs. exact massless `10080 / L⁸` Laplace scaling.
- `rotation_shear.critical_window` & `two_mode_witness`: sharp analysis of the
  critical spacing window (`h_n ~ κ_n⁻¹` to `κ_n^(-1/2)`), separating the
  2-moment `κ_n h_n` wall from the physical semigroup `κ_n h_n²` wall
  (`δ < Γ − (α/6) Γ²`), with an explicit 2-mode witness comparing both slopes.
- `rotation_shear.noncircular_bridge`: non-circular equal-time discharges of
  `Final.from_flexibility`, `Final.from_returns`, and volume-independent
  `from_local_magnetic_floor` via cubic `SU(2)` Gauss/Bochner geometry
  (`vacuum/gauss.lean`) and localized magnetic floors (`Core.localFloor`),
  non-abelian vs. Abelian `MatrixValley` & `Infrared.Discriminating` contrasts,
  `Coherent → SemigroupPredictions` inclusion, and the unified 4-regime phase diagram.
- `rotation_shear.falsification`: falsification-first Lean proofs deriving
  exact 4D Euclidean massless propagator derivatives (`laplacian_freeProp4_zero`),
  exact Wick contractions (`S_Maxwell = −2 d_A / (π⁴ L⁸)`,
  `S_scalar_improved = −1 / (6 π⁴ L⁸)`, exact CFT central-charge ratio `12`),
  propagator-derived shear floors escaping `Final.from_shear`, plus trace-anomaly,
  non-abelian bending, and gapless-spectrum escapes from `Final.from_flexibility`
  and `Final.from_returns`.
-/
