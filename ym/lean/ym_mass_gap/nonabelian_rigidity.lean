module

public import ym_mass_gap.nonabelian_rigidity.su2_spectral_gap
public import ym_mass_gap.nonabelian_rigidity.shell_fisher
public import ym_mass_gap.nonabelian_rigidity.ir_cft_obstruction
public import ym_mass_gap.nonabelian_rigidity.wilson_4d_gap
public import ym_mass_gap.nonabelian_rigidity.multiscale_rg_bridge

/-!
# Non-Abelian Rigidity Package (`ym_mass_gap.nonabelian_rigidity`)

Three formally verified pillars for the 4D `SU(2)` Yang–Mills Quantum Rigidity audit & attack:

1. **Pillar 1 — Exact Continuum 4D IR-CFT Obstruction (`shell_fisher`, `ir_cft_obstruction`)**:
   - Exact Bessel `K_ν` shell identities (`VShell z < 6`, `u2Shell z = z² - 4 xShell z`,
     Fisher variance excess `Var ≥ V - 6` with strict inequality on non-trivial mixtures).
   - Exact Banks–Zaks (`banks_zaks_ir_collapse`) and closed-form `N = 2` Seiberg–Witten
     (`seiberg_witten_finite_time_trap`, `seiberg_witten_ir_collapse`, `seiberg_witten_L_spike`)
     obstructions proving continuum 2-point stress-tensor rigidity cannot force `m > 0`
     without independently excluding `c_IR > 0`.
2. **Pillar 2 — Exact Uniform-in-`κ` `S³ = SU(2)` Single-Link Spectral Gap (`su2_spectral_gap`)**:
   - Four exact closed-form Lyapunov supersolutions + Picone/Agmon–Allegretto–Piepenbrink
     integration + Darboux SUSY factorization proving `λ₁^{SU(2)}(κ) ≥ max(3, 7/4 + 3κ/4)`
     and `Var_{p_κ}(⟨u, w⟩) ≤ min(1/4, 4/(11 + 3κ))` for ALL `κ ≥ 0`, defeating pointwise
     Bakry–Émery (`2 - κ`), Holley–Stroock (`3 e^{-2κ}`), and abelian `U(1)` everywhere.
3. **Pillar 3 — 4D `SU(2)` Wilson Gap & Multiscale RG Bridge (`wilson_4d_gap`, `multiscale_rg_bridge`)**:
   - Exact `SU(2)` plaquette mixed-Hessian operator norm `= 1` (Euler four-square identity).
   - Sharp uniform-in-volume `L²` Glauber–Otto–Reznikoff Poincaré inequality (`1 / (ρ(1 - γ))`)
     and weighted exponential covariance decay on arbitrary finite graphs.
   - 4D `SU(2)` Wilson specialization across `0 < β < √3 / 9 ≈ 0.19245` (`√3 / 7 ≈ 0.24744`
     in temporal gauge), strictly beating `Feedback.rate β`, `1/12` (Bakry–Émery), `√2/18` (`U(1)`
     by exact factor `√6`), `1/18`, and `1/72`.
   - Dyadic transfer-gap descent (`B = 2^r`), Multiscale RG-to-Nonabelian-Basin Continuum Mass
     Gap theorem, bare-scale no-go contrast, 1-loop asymptotic freedom RG invariance, and
     4-filter physical separation isolating the open Clay crossover window `[√3/7, 2.25]`.
-/
