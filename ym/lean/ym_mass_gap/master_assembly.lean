module

public import ym_mass_gap.master_assembly.contracts
public import ym_mass_gap.master_assembly.birkhoff
public import ym_mass_gap.master_assembly.wilson_slab
public import ym_mass_gap.master_assembly.wall_contraction
public import ym_mass_gap.master_assembly.slab_to_final
public import ym_mass_gap.master_assembly.variance_shield
public import ym_mass_gap.master_assembly.su2_schwinger_dyson
public import ym_mass_gap.master_assembly.su2_faithful_calibration

/-!
# Master Clay Assembly & Birkhoff–Hopf Projective Slab Contraction (`ym_mass_gap.master_assembly`)

Root entry point for Agent 7 (Local Neon #0 — Integrator & Attack 3 Owner):

* `contracts.lean`: Pre-frozen Lean 4 contracts for Routes 1 & 2 and the disjunction theorem
  `master_clay_problem_of_any_route : (∀ g, Nonempty (MasterClayRoute g (tables g))) → Final.Problem tables`.
* `birkhoff.lean`: Measure-theoretic Birkhoff–Hopf projective cone contraction on compact
  probability spaces `(X, μ)`, iterated/coarse sub-slab contraction, universal two-box defect
  inequality `2 log hs(S) - log hs(block S) ≤ D`, involution flux-ratio bound `(tanh(D/4))^2`,
  and Birkhoff spectral eigenvalue contraction `|lam| ≤ tanh(D/4) * l`.
* `wilson_slab.lean`: All-`β` projective diameter bounds for arbitrary compact gauge groups
  (`torus_kern_projDiam`, `torus_slab_projDiam`, `torus_test_of_slab_projDiam`,
  `torus_test_of_subslab_projDiam`), explicit all-`β` strict vortex-ratio contraction
  `wilsonVortexRatio m M β ≤ tanh(4 m^2 |β|) < 1` into `strings/bridge.lean`, and all-`β`
  projective diameter `12 a b c |β|` for `VolumeGap.wilsonKernel`.
* `wall_contraction.lean`: Unconditional all-`β > 0` finite-box `TransferGap` and
  `SelectedSectorGap` on `VolumeGap.wilsonPhysTransfer a b c β`, doubly-exponential-in-`M`
  `ℤ₂³` center-twist flux contraction, and measure-space `walls.md` §7 cross-ratio centered
  correlation bounds.
* `slab_to_final.lean`: Center-independent `BirkhoffCutoff` / `SubslabOverlap` / `BirkhoffCubes`
  wired into `Final.from_boxes`, `Final.from_cubes`, and `master_clay_problem_of_three_routes`.
* `variance_shield.lean`: Universal `cos θ ≥ 1 - θ²/2` Variance-Shield zero-free complex strip
  (`partition_norm_ge_var`, `partition_ne_zero_of_var`, `complex_zero_im_lower_bound`),
  heat-capacity derivative identities (`energyMean_deriv`, `reading_second_deriv`), and purely
  real-axis variance → Cauchy slope guard (`reading_slope_of_real_var`), upgrading the trivial
  `L⁻⁴` disc radius to `1/√Var ~ L⁻²`.
* `su2_schwinger_dyson.lean`: Coordinate-free left-Haar infinitesimal derivation of the exact
  all-`β`, all-volume 4D `SU(2)` lattice Schwinger–Dyson identity (`su2_4d_link_schwinger_dyson`,
  `su2_4d_mean_eq_transverse`), 1-link `dim SU(2) = 3` vs. `dim U(1) = 1` contrast, uniform
  non-freezing floor `1/(4β + 1) ≤ 1 - mean n β` (`su2_4d_plaquette_nonfreezing`), and exact
  finite-volume response formula `response n β = 27 β n⁴ (Δ_n(β) - Δ_{3n}(β))`.
* `su2_faithful_calibration.lean`: Exact `SU(2) → SO(3)` trace identity (`adj_su2Gauge_trace`),
  `Torus.Sized` proofs for the faithful fundamental `SU(2)` Wilson action (`su2Fund_sized`,
  `su2_sized`) and the entire Bhanot–Creutz fundamental–adjoint plane (`su2Mixed_sized`) without
  center-blind `SO(3)` bulk transitions, plus the lukewarm-corridor calibration and continuum-mass
  endpoint (`su2Fund_reached_of_lukewarm`).
-/
