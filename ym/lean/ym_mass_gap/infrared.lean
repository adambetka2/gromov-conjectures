module

public import ym_mass_gap.infrared.conventions
public import ym_mass_gap.infrared.regulated_vacuum
public import ym_mass_gap.infrared.greensite
public import ym_mass_gap.infrared.cornwall
public import ym_mass_gap.infrared.discriminating
public import ym_mass_gap.infrared.hessian_obstruction
public import ym_mass_gap.infrared.flexibility_bridge

/-!
# Infrared Structure of the Pure 3+1-Dimensional Yang–Mills Vacuum (`ym_mass_gap.infrared`)

Public entry point analyzing two pre-2020 proposals for the ground-state wavefunctional
of pure 3+1D Yang–Mills theory alongside the exact regulated vacuum equations and the
Bochner flexibility bridge (`YMMassGap.Final.from_flexibility`):

- `conventions`: positive-trace vs. anti-Hermitian matrix translation, `SU(N)` GNLS
  gauge invariance/positivity, and Cornwall's strict inverse-mass expansion vs. `Z`-replacement.
- `regulated_vacuum`: first and second Killing derivatives of `-κ(Δℓ + |∇ℓ|²) + U_B = E₀`,
  unconditional charged-sector Casimir inversion and Duhamel tail, exact link-by-link
  virial second-variation bound `≤ (3/2) b`, singlet-inverse circularity, and two-sector
  no-threshold control model.
- `greensite`: Proposal 1 (Greensite 1979 / Greensite–Olejník eq. (1)) — free Maxwell
  refutation, short-range Ward rigidity (`C²` at `k = 0` + single universal `μ`), exact
  `SU(2)` `O(b)` / `O(b²)` lattice strong-coupling derivation (`μ(b) = (2/3) b + (73/702) b²`),
  and fixed-amplitude non-Abelian failure.
- `cornwall`: Proposal 2 (Cornwall 2007 §IV.B eqs. (41)–(43)) — separate verdicts for
  fixing `U = I`, choosing a stationary point `U_*(A)` (nonlocal `1/|k|²` pole & non-Abelian
  Gribov instability for `α > 2π/L`), and integrating over `U` (exact gauge invariance,
  `O(γ⁴)` plaquette screening, and `γ_lat(a) → 0` under asymptotic freedom).
- `discriminating`: `k → 0` transverse kernel incompatibility, 3D scaling of `A_λ(x) = λ A(λ x)`,
  exact lattice and `C^∞` noncommuting continuum survival under gauge reduction
  (`1/432 ≤ M[noncommProfile]`), and quantitative remainder incompatibility.
- `hessian_obstruction`: `C⁰`/`C¹`-to-`C²` loss of control, non-Abelian gauge-orbit and
  noncommuting horizontal negative Hessian sign tests, and integration-by-parts bound for `V`.
- `flexibility_bridge`: explicit signed bridge to `YMMassGap.Final.from_flexibility` and
  the diverging negative-remainder obstruction for positive-Hessian infrared models.
-/
