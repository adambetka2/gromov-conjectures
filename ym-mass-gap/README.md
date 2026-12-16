# `YMMassGap` — Yang–Mills Classical Geometry, Quantum OS Reconstruction & Mass-Gap Program

A standalone Lean 4 library (entry point `YMMassGap`) extending the classical gauge-constraint machinery of `Gromov.Physics.YangMills` and `Gromov.Curved` into a unified classical + quantum Yang–Mills mass-gap formalization.

Every definition and theorem in this directory is machine-checked in Lean 4 with:
- **Zero `sorry`**, **zero `admit`**, **zero custom `axiom`**, **zero `native_decide`**, and **zero unchecked external computation**.
- **Standard axioms only**: `#print axioms` on all 83 flagship roots in `Audit.lean` reports exclusively subsets of `[propext, Classical.choice, Quot.sound]`.
- **Independent statement validation**: `StatementAudit.lean` independently validates all core definitions (`su2`, `su3`, compact `SU2`, 4D Hodge star, Bogomol'nyi splitting, and non-vacuity/sharpness of `HasTransferGap` / `DiscreteOSSystem`) against Mathlib and `Gromov.Physics.YangMills`.
- **Independent multi-kernel paranoid verification**: exported roots replayed via `./verify-module.sh YMMassGap` (`lake check --from-export ... --paranoid`).

---

## Scope and Mathematical Honesty

Let us be completely explicit about what is proved **unconditionally** and what remains the **open Clay Millennium frontier**:

- **Proved unconditionally (no unproven conjectures or physics axioms)**:
  1. **Classical all-points gauge geometry & $\mathfrak{su}(3)$**: concrete Gell-Mann $\mathfrak{su}(3)$ ($C_A = 3$) with globally irreducible witness and local perturbation density; all-points strong-Whitney open-dense $SU(2)$ infinitesimal irreducibility and universal localized Gauss-law gluing on $\mathbb{R}^n$ for all $n \ge 3$ ($n = 3, 4$ included).
  2. **Classical reducibility / vacuum blow-up & Faddeev–Popov coercivity**: sharp $C^0$ linear $\Omega(c/d)$ and nonlinear $\min(\Omega(c/d), \Omega(\sqrt{c}))$ blow-up barriers approaching any reducible or flat-vacuum connection, $O((\det \mathrm{ymGram})^{-3})$ right-inverse upper bound, and strict $L^2$ Faddeev–Popov positivity $D_A^* D_A > 0$.
  3. **4D instanton geometry**: exact 4D Hodge star involution $\star^2 = 1$, pointwise and integrated Bogomol'nyi bound $|\int \mathcal{Q}| \le \int \mathcal{L}_{\mathrm{YM}}$, global $C^\infty$ smoothness, self-duality, nonlinear Yang–Mills equations, and exact Euclidean action and topological charge $8\pi^2$ of the 4D $SU(2)$ BPST 1-instanton (independent of scale $\rho > 0$).
  4. **4D 1-loop asymptotic freedom & dimensional transmutation**: exact background-field Seeley–DeWitt $a_2$ trace $\beta_0 = \frac{11}{3} C_A$ ($\beta_0(SU(2)) = \frac{22}{3}$, $\beta_0(SU(3)) = 11$), exact 1-loop RG ODE, ultraviolet asymptotic freedom $g^2(\mu) \to 0$, exact RG-invariance of $\Lambda_{\mathrm{YM}}$, and infrared Landau pole.
  5. **Osterwalder–Schrader (OS) Hilbert-space reconstruction**: full GNS/OS quotient and completion (`OSHilbert`, `osTransfer`, `OSContHilbert`, `osContSemigroup`), exact equivalences `HasTransferGap ↔ OSHasExpDecay` and `HasContinuousGap ↔ OSContHasExpDecay`, and thermodynamic-, continuum-, and lattice-to-continuum scaling-limit mass-gap preservation.
  6. **Exact continuum 2D $SU(2)$ Yang–Mills mass gap & area law**: complete Peter–Weyl harmonic analysis on $SU(2)$, continuum 2D cylinder QFT with exact sharp mass gap $\Delta_{2\mathrm{D}} = \frac{3}{8} g^2 L$ (with sharpness witness in spin-$1/2$), exact discrete Casimir spectrum, and exact Wilson-loop area law with fundamental string tension $\sigma_1 = \frac{3}{8} g^2$.
  7. **4D $SU(2)$ Wilson lattice gauge theory**: genuine Mathlib compact Haar probability measure on $SU(2) \cong S^3$, exact 4D local gauge invariance, exact $\mathbb{Z}_2$ center symmetry (vanishing Polyakov loop for all $\beta \in \mathbb{R}$), **unconditional 4D site- and link-hyperplane reflection positivity for all $\beta \ge 0$**, uniform-in-volume 4D Dobrushin strong-coupling exponential decay and Polyakov confinement for $0 < \beta < 1/72$, existence of the infinite-volume $\mathbb{Z}^4$ thermodynamic limit, and **unconditional 4D infinite-volume Hilbert-space transfer-matrix mass gap** $\Delta(\beta) = -\ln(72\beta) > 0$ for all $0 < \beta < 1/72$.
  8. **Functional-inequality mixing engine & unconditional hierarchical $SU(2)$ RG continuum-limit mass gap**: Poincaré Holley–Stroock bounded perturbation theorem, dimension-independent product tensorization, exact $SU(2)$ modified Bessel monotonicity and weak-coupling Casimir asymptotics $\beta(1 - u_m(\beta)) \to 2 C_2(m/2)$, Migdal–Kadanoff RG flow to confinement from arbitrarily weak bare coupling, and an unconditional continuum scaling limit with strictly positive Hilbert-space mass gap.

- **Conditional on the open 4D RG crossover frontier**:
  - Proving that 4D lattice $SU(2)$ or $SU(3)$ Wilson gauge theory enters the uniform infrared mixing/clustering regime along a weak-coupling continuum-limit trajectory $a_k \to 0^+$ ($\beta_k \to \infty$) at physical scale $c \Lambda_{\mathrm{YM}}$ remains the open Clay Millennium Prize problem.
  - This exact open input is cleanly isolated in the structure `UniformRGCrossover4D` in `YMMassGap/Lattice/MassGapTransfer.lean`, and `ym4d_continuum_mass_gap_of_rg_crossover` proves unconditionally that any 4D continuum limit satisfying `UniformRGCrossover4D` inherits a strictly positive, RG-invariant Hilbert-space mass gap $\Delta = c \Lambda_{\mathrm{YM}} > 0$.

---

## Module Architecture

| File | Track | Key Definitions & Flagship Theorems |
| --- | --- | --- |
| `YMMassGap/Defs.lean` | Core | `HasAdjointCasimir`, `su2_hasAdjointCasimir`, `su3`, `su3_hasAdjointCasimir`, `eps4`, `hodgeDual2`, `bpstConnection`, `SU2`, `chebyshevU`, `su2Char`, `su2Casimir`, `su2WeylIntegral`, `DiscreteOSSystem`, `ContinuousOSSystem`, `HasTransferGap`, `HasContinuousGap` |
| `StatementAudit.lean` | Audit | Independent validation of `su2`, `su3`, `SU2`, `hodgeDual2`, Bogomol'nyi splitting, and non-vacuity/sharpness of `HasTransferGap` & `DiscreteOSSystem` |
| `YMMassGap/Classical/AllPointsYM.lean` | Track A | `su3Witness_infinitesimallyIrreducible`, `su3_infinitesimallyIrreducible_dense`, `ym_su2_all_points_irreducible` (`_n3`, `_n4`), `ym_su2_all_points_gauss_gluing` (`_n3`, `_n4`) |
| `YMMassGap/Classical/Blowup.lean` | Track A | `ymGram_det_eq_zero_of_reducible`, `ymGram_det_zero_at_vacuum`, `ym_linear_blowup_inv_d`, `ym_linear_cost_tendsto_top`, `ym_nonlinear_blowup_min_bound`, `ym_nonlinear_vacuum_barrier`, `ymRightInv_cost_upper_bound`, `ym_covariant_laplacian_coercivity`, `ym_faddeev_popov_pos` |
| `YMMassGap/Classical/Instantons.lean` | Track A | `hodgeDual2_involution`, `bogomolnyi_pointwise`, `bogomolnyi_integrated`, `bpstConnection_contDiff`, `bpst_curvature`, `bpst_self_dual`, `bpst_yang_mills_eq`, `bpst_total_action_eq_eight_pi_sq`, `bpst_total_topo_eq_eight_pi_sq` |
| `YMMassGap/Classical/AsymptoticFreedom.lean` | Track A | `ym_one_loop_beta0_eq`, `ym_one_loop_beta0_curvature`, `ym_beta0_su2`, `ym_beta0_su3`, `rgRunningCouplingSq_ode`, `asymptotic_freedom_tendsto_zero`, `lambdaYM_rg_invariant`, `rg_landau_pole_tendsto_top` |
| `YMMassGap/Quantum/OSReconstruction.lean` | Track B | `OSHilbert`, `osTransfer`, `OSContHilbert`, `osContSemigroup`, `os_discrete_mass_gap_iff_exp_decay`, `os_continuous_mass_gap_iff_exp_decay`, `os_discrete_limit_preserves_mass_gap`, `os_continuous_limit_preserves_mass_gap`, `os_scaling_limit_preserves_mass_gap`, `os_scaling_limit_transfer_gap_preserves_mass_gap` |
| `YMMassGap/Quantum/SU2Harmonic.lean` | Track B | `su2_char_orthonormal`, `su2HeatKernel_weyl_integral_char`, `su2HeatKernel_spectral_gap`, `wilsonCharCoeff_pos`, `abs_wilsonCharCoeff_le`, `wilsonCharNormRatio_lt_one`, `wilsonCharCoeff_summable` |
| `YMMassGap/Quantum/YM2D.lean` | Track B | `ym2DCylinderOS`, `ym2DForm_eq_weylIntegral`, `ym2d_su2_exact_mass_gap`, `ym2d_su2_mass_gap_sharp`, `ym2d_su2_excited_spectrum`, `ym2d_su2_wilson_area_law`, `ym2d_su2_fundamental_string_tension` |
| `YMMassGap/Lattice/Wilson4D.lean` | Track B | `su2Haar`, `plaquetteHol4_gaugeTransform`, `wilsonAction4_gauge_invariant`, `wilsonLoop4_gauge_invariant`, `wilsonExpect4_gauge_invariant`, `wilson4D_polyakov_zero`, `wilson4D_site_reflection_positive`, `wilson4D_link_reflection_positive`, `dobrushin_cov_exp_decay`, `dobrushin_boundary_comparison`, `wilson4D_strong_coupling_decay`, `wilson4D_polyakov_confinement`, `wilson4D_infinite_volume_exists`, `hasTransferGap_of_connected_exp_decay_const`, `wilson4DInfiniteOS`, `wilson4D_strong_coupling_mass_gap` |
| `YMMassGap/Lattice/MassGapTransfer.lean` | Track B | `holley_stroock_poincare`, `poincare_tensor_prod`, `poincare_product_glauber`, `hasTransferGap_iff_dirichlet`, `hasTransferGap_of_exp_decay_const`, `su2BesselI_strictAnti`, `su2WilsonRatio_strictAnti`, `su2WilsonRatio_asymptotic`, `wilsonHierarchicalOS_mass_gap`, `mk_su2_rg_flows_to_confinement`, `hierarchical_su2_continuum_mass_gap`, `UniformRGCrossover4D`, `ym4d_continuum_mass_gap_of_rg_crossover`, `ym4d_su2_continuum_mass_gap_of_rg_crossover`, `ym4d_su3_continuum_mass_gap_of_rg_crossover`, `ym4d_mass_gap_rg_invariant` |
| `YMMassGap.lean` | Entry | Public re-export of all 10 submodules |
| `Audit.lean` | Audit | Type checks and `#print axioms` on all 83 flagship roots |

---

## Verification Commands

From the repository root:

```sh
# 1. Build the entire YMMassGap library
lake build YMMassGap

# 2. Verify independent statement audit with warnings as errors
lake env lean -DwarningAsError=true --root=ym-mass-gap ym-mass-gap/StatementAudit.lean

# 3. Verify all 83 flagship theorem types and axioms with warnings as errors
lake env lean -DwarningAsError=true --root=ym-mass-gap ym-mass-gap/Audit.lean

# 4. Export all roots and replay with independent paranoid kernels
./verify-module.sh YMMassGap
```
