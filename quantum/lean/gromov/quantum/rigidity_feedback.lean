module

public import gromov.quantum.rigidity_feedback.flux_pair_sharp
public import gromov.quantum.rigidity_feedback.trace_feedback_ode
public import gromov.quantum.rigidity_feedback.softening_bounds
public import gromov.quantum.rigidity_feedback.infrared_upgrades

/-!
# Quantum Rigidity, Trace-Feedback Dynamics, Softening Bounds & Infrared Upgrades (`gromov.quantum.rigidity_feedback`)

Public entry point for the Quantum Rigidity & Flexibility analytic engine supporting
`rotation_shear` and `master_assembly`:

- `flux_pair_sharp`: sharp convex-hull `FluxPair` engine (`ConvexBox`, `ConvexLaw`, `log(125/32)`
  5.6× boost, automatic spectral-trace log-convexity), full `S₄` symmetry reduction & all-64-entry
  phase bounds + both sharpness witnesses, 8-sector sharp spectral assembly, connected-component
  branch continuation, and explicit bridge to `YMMassGap.Vacuum.Experiment` and `YMMassGap.Final`.
- `trace_feedback_ode`: Hilbert-space projection characterization (`Eq. (2)`), energy-variance
  drop integral (`Eq. (3)`), exact conservation-law trace-feedback ODE `t A' = A B - Q`
  (`Eqs. (4), (5), (8)`), total-stress ODE `t x' = x + 6 - V`, trapping & linear escape
  (`Eqs. (9)–(10)`), superlinear Riccati blow-up threshold, Maxwell & unimproved free-scalar exact
  controls, 4-time overlap rigidity, and direct bridges into `YMMassGap.Final.from_vacuum`,
  `YMMassGap.Infrared.from_infrared_decomposition`, and
  `YMMassGap.Infrared.positive_model_forces_diverging_negative_remainder` (`infrared/flexibility_bridge.lean`).
- `softening_bounds`: quantitative `softening.md` majorant & rational strong-coupling bounds
  (`majorantU`, `majorantH`, `slope_bound_1_800`, `graph_stiffness_ratio`, `eq2_numerical_bound`,
  `eq3_grid_instantiation`), 3D momentum bound, continuous reserve integral, `cube.md` §7
  nonlinear spectral depletion (`cube_spectral_depletion`), and all 3 explicit counterexamples
  (`oscillatory_infinite_log_variation`, `acoustic_chain_counterexample`,
  `saturated_two_level_counterexample`).
- `infrared_upgrades`: first-principles Lean proofs (and counterexamples/corrections) upgrading
  the paper arguments in `ym_mass_gap.infrared.{regulated_vacuum,greensite,cornwall}`:
  - exact `SU(2)` Wilson virial bound `(3/2) b` on `Vacuum.Magnetic.Core` + sharpened `linkGradSq ≤ 3 b`
    + `L = 1` counterexample (`su2_virial_fails_L1`);
  - genuine 3D periodic cubic `(ZMod L)³` (`3 ≤ L`) lattice strong-coupling PDE proof of
    `μ(b) = (2/3) b + (73/702) b²` & `-(16/351)(1 - cos k) b²` (`su2_lattice_strong_coupling_pde`,
    `su2_lattice_nonabelian_const_b2_limit`, `su2_lattice_plane_wave_b2_limit`) + `L = 2`
    coplanar-staple collision counterexample (`coplanar_collides_L2`);
  - exact finite-amplitude Gribov drop (`cornwall_exact_finite_gribov_drop`), complete `O(γ¹..⁴)`
    bi-invariant `SU(2)` Haar plaquette screening (`su2_haar_plaquette_complete_screening`), and
    bare coupling factor-of-4 normalization check (`cornwall_bare_coupling_factor_eight`).
-/
