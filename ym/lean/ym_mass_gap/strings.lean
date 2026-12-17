module

public import ym_mass_gap.strings.loops
public import ym_mass_gap.strings.confinement
public import ym_mass_gap.strings.purity_independence
public import ym_mass_gap.strings.casimir
public import ym_mass_gap.strings.channels
public import ym_mass_gap.strings.bridge

/-!
# Confinement, Scalar Glueball Casimir Scaling, and Neutral–Flux Comparison

Public entry point (`ym_mass_gap.strings`) for the NEON 2 study of two pre-2020 Yang–Mills
problems and the sharp bridge between the local neutral Hilbert space and the externally sourced
center-flux sector on the four-dimensional $SU(2)$ Wilson lattice.

## Module Map

- `ym_mass_gap.strings.loops`: Rectangular fundamental & adjoint Wilson loops, exact four-side
  and full-wrap factorizations, orientation-reversal invariance, adjoint screening under center
  flips, twisted 4D Wilson actions, exact $\mathbb{Z}_2$ seam-mobility / parity theorem, and
  Chatterjee (2018, Problem 4.1) infinite-volume quantifiers (`WilsonConfinementSU2`).
- `ym_mass_gap.strings.confinement`: Unconditional all-$\beta$ Tomboulis–Yaffe area-law
  confinement inequality directly on `wilsonExpect4 (2 * m) (2 * M) β`, proved purely via
  product-Haar boundary disintegration, $2 \times 2$ complex matrix trace inequalities, and
  algebraic even/odd log-convexity (`wilson4D_rect_loop_le_flux_ratio`,
  `wilson4D_rect_loop_le_flux_ratio_symm`, `wilson4D_area_law_of_vortex_decay`).
- `ym_mass_gap.strings.purity_independence`: Complete analysis of the repo's purity estimate
  (`Gromov.Quantum.FluxPair.Law`, `cost`, `phase`): proves the positive linear-decay ceiling on
  the magnetic branch and constructs explicit countermodels to the abstract purity-to-confinement
  implication on both the electric branch (wrong sign) and the magnetic branch (linear rate
  `e^{-c n}` causing the Tomboulis–Yaffe area exponent `(Z_- / Z_+)^{RT/(4m²)}` to collapse to `1`).
- `ym_mass_gap.strings.casimir`: Problem 2 — scalar glueball Casimir scaling of Hong, Lee, Lucini,
  Piai, and Vadacchino (2017, eqs. (2)–(4)): scale-invariance, $SU(2)$ vs. $SU(3)$ ratio `32 / 27`,
  non-circular sharp string tension vs. area-bound countermodels, trace-anomaly scalar state and
  spectral edge (`exists_nonzero_centered_trace`, `global_mass_le_scalar_trace_edge`), continuous
  threshold without particle pole, and exact two-peak & gapless-continuum tests against all three
  trace-anomaly moments `(M_{-1}, M_0, M_1)`.
- `ym_mass_gap.strings.channels`: Continuum `lp 2` counterexample showing a sharp string tension
  and an isolated scalar glueball mass leave other neutral channels open
  (`single_channel_gap_leaves_other_channels_open`), paired with positive continuum corollaries
  requiring a **total** probe family (`ym_mass_gap.final`).
- `ym_mass_gap.strings.bridge`: Sharp constant-1 comparison in the same 4D periodic $SU(2)$ Wilson
  law between the separated reflected neutral return amplitude `Q_∅(F)` and the center-vortex
  flux ratio (`|μ_∅(F) - μ_+(F)| ≤ √(wilsonVortexRatio) * √(Q_∅(F))`), surviving continuum
  refinement without `‖F‖_∞` and feeding directly into `ym_mass_gap.final`.
-/
