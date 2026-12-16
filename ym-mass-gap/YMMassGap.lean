module

public import YMMassGap.Defs
public import YMMassGap.Classical.AllPointsYM
public import YMMassGap.Classical.Blowup
public import YMMassGap.Classical.Instantons
public import YMMassGap.Classical.AsymptoticFreedom
public import YMMassGap.Quantum.OSReconstruction
public import YMMassGap.Quantum.SU2Harmonic
public import YMMassGap.Quantum.YM2D
public import YMMassGap.Lattice.Wilson4D
public import YMMassGap.Lattice.MassGapTransfer

@[expose] public section

/-!
# `YMMassGap` — Classical Yang–Mills Geometry, Quantum OS Reconstruction & Mass-Gap Program

Public entry point uniting Track A (classical Yang–Mills jet-geometry, constraint blow-up,
4D instantons, and 1-loop asymptotic freedom) and Track B (Osterwalder–Schrader Hilbert-space
reconstruction, exact 2D continuum $SU(2)$ Yang–Mills mass gap, unconditional 4D $SU(2)$ Wilson
lattice reflection positivity and strong-coupling mass gap, unconditional hierarchical RG
continuum-limit mass gap, and the conditional 4D continuum Yang–Mills mass-gap transfer theorem):

### Track A — Classical Gauge-Geometry & Perturbative Structure
1. **`YMMassGap.Defs`**:
   - Adjoint Casimirs `su2_hasAdjointCasimir` ($C_A = 2$) and concrete Gell-Mann
     `su3_hasAdjointCasimir` ($C_A = 3$); 4D Hodge star, BPST instanton connection, compact
     unit-quaternion `Group SU2`, Chebyshev characters, and discrete/continuous OS systems.
2. **`YMMassGap.Classical.AllPointsYM`**:
   - Global concrete $\mathfrak{su}(3)$ irreducible witness & local perturbation density
     (`su3Witness_infinitesimallyIrreducible`, `su3_infinitesimallyIrreducible_dense`).
   - All-points strong-Whitney open-dense $SU(2)$ irreducibility and universal localized
     Gauss-law gluing on $\mathbb{R}^n$ for all $n \ge 3$, in particular $n = 3, 4$
     (`ym_su2_all_points_irreducible`, `ym_su2_all_points_gauss_gluing`).
3. **`YMMassGap.Classical.Blowup`**:
   - Holonomy Gram degeneracy at reducible/abelian/vacuum connections, sharp $C^0$ linear
     $\Omega(c/d)$ and nonlinear $\min(\Omega(c/d), \Omega(\sqrt{c}))$ blow-up barriers,
     $O((\det \mathrm{ymGram})^{-3})$ right-inverse upper bound, and quantitative Faddeev–Popov
     coercivity (`ym_linear_blowup_inv_d`, `ym_nonlinear_vacuum_barrier`,
     `ymRightInv_cost_upper_bound`, `ym_faddeev_popov_pos`).
4. **`YMMassGap.Classical.Instantons`**:
   - 4D Hodge star involution, pointwise & integrated Bogomol'nyi bound (`bogomolnyi_pointwise`,
     `bogomolnyi_integrated`), global smoothness, self-duality, full nonlinear Yang–Mills
     equations, and exact action/topological charge `8 π²` for the 4D $SU(2)$ BPST 1-instanton
     (`bpst_self_dual`, `bpst_yang_mills_eq`, `bpst_total_action_eq_eight_pi_sq`,
     `bpst_total_topo_eq_eight_pi_sq`).
5. **`YMMassGap.Classical.AsymptoticFreedom`**:
   - Exact 4D background-field 1-loop Seeley–DeWitt coefficient $\beta_0 = \frac{11}{3} C_A$
     (`ym_one_loop_beta0_eq`, `ym_beta0_su2`, `ym_beta0_su3`), exact 1-loop RG ODE, ultraviolet
     asymptotic freedom, dimensional transmutation invariance of $\Lambda_{\mathrm{YM}}$, and
     infrared Landau pole (`asymptotic_freedom_tendsto_zero`, `lambdaYM_rg_invariant`,
     `rg_landau_pole_tendsto_top`).

### Track B — Quantum Reconstruction, Exact 2D Continuum, 4D Lattice & Continuum Transfer
6. **`YMMassGap.Quantum.OSReconstruction`**:
   - Complete Osterwalder–Schrader Hilbert-space reconstruction (`OSHilbert`, `osTransfer`,
     `OSContHilbert`, `osContSemigroup`), exact mass-gap equivalences
     (`os_discrete_mass_gap_iff_exp_decay`, `os_continuous_mass_gap_iff_exp_decay`), and
     thermodynamic / continuum / scaling-limit mass-gap preservation
     (`os_discrete_limit_preserves_mass_gap`, `os_continuous_limit_preserves_mass_gap`,
     `os_scaling_limit_preserves_mass_gap`).
7. **`YMMassGap.Quantum.SU2Harmonic`**:
   - Exact Peter–Weyl character orthonormality on $SU(2)$ (`su2_char_orthonormal`), heat kernel
     (`su2HeatKernel_weyl_integral_char`, `su2HeatKernel_spectral_gap`), and Wilson plaquette
     character expansion (`wilsonCharCoeff_pos`, `abs_wilsonCharCoeff_le`,
     `wilsonCharNormRatio_lt_one`, `wilsonCharCoeff_summable`).
8. **`YMMassGap.Quantum.YM2D`**:
   - Exact continuum 2D $SU(2)$ Yang–Mills cylinder QFT (`ym2DCylinderOS`), exact sharp mass gap
     $\Delta_{2\mathrm{D}} = \frac{3}{8} g^2 L$ (`ym2d_su2_exact_mass_gap`,
     `ym2d_su2_mass_gap_sharp`), exact excited Casimir spectrum (`ym2d_su2_excited_spectrum`),
     and exact Wilson-loop area law with Casimir string tension (`ym2d_su2_wilson_area_law`,
     `ym2d_su2_fundamental_string_tension`).
9. **`YMMassGap.Lattice.Wilson4D`**:
   - Genuine compact Haar probability measure `su2Haar` on $SU(2)$, exact 4D local gauge
     invariance and $\mathbb{Z}_2$ Polyakov center symmetry (`wilsonAction4_gauge_invariant`,
     `wilsonExpect4_gauge_invariant`, `wilson4D_polyakov_zero`), unconditional 4D site- and
     link-hyperplane reflection positivity for all $\beta \ge 0$
     (`wilson4D_site_reflection_positive`, `wilson4D_link_reflection_positive`), uniform-in-volume
     4D Dobrushin strong-coupling decay and Polyakov confinement (`wilson4D_strong_coupling_decay`,
     `wilson4D_polyakov_confinement`), infinite-volume $\mathbb{Z}^4$ thermodynamic limit
     (`wilson4D_infinite_volume_exists`), and unconditional 4D Hilbert-space strong-coupling
     mass gap (`wilson4D_strong_coupling_mass_gap`) for all $0 < \beta < 1/72$.
10. **`YMMassGap.Lattice.MassGapTransfer`**:
    - Functional-inequality spectral-gap engine (`holley_stroock_poincare`,
      `poincare_tensor_prod`, `poincare_product_glauber`, `hasTransferGap_of_exp_decay_const`).
    - Exact $SU(2)$ modified Bessel monotonicity and weak-coupling Casimir asymptotics
      (`su2BesselI_strictAnti`, `su2WilsonRatio_asymptotic`), unconditional Migdal–Kadanoff RG
      flow to confinement (`mk_su2_rg_flows_to_confinement`), and unconditional hierarchical
      $SU(2)$ continuum-limit mass gap (`hierarchical_su2_continuum_mass_gap`).
    - Conditional 4D continuum Yang–Mills mass-gap transfer theorem
      (`ym4d_continuum_mass_gap_of_rg_crossover`, `ym4d_su2_continuum_mass_gap_of_rg_crossover`,
      `ym4d_su3_continuum_mass_gap_of_rg_crossover`, `ym4d_mass_gap_rg_invariant`) isolating the
      open Clay Millennium RG crossover frontier in `UniformRGCrossover4D`.
-/

end
