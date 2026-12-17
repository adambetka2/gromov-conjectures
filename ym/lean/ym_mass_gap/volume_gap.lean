module

public import ym_mass_gap.volume_gap.statement
public import ym_mass_gap.volume_gap.rect_wilson
public import ym_mass_gap.volume_gap.transfer_kernel
public import ym_mass_gap.volume_gap.transfer_operator
public import ym_mass_gap.volume_gap.strong_coupling
public import ym_mass_gap.volume_gap.route_analysis
public import ym_mass_gap.volume_gap.corollaries

/-!
# Volume-Uniform Mass Gap in Physical Units (`ym_mass_gap.volume_gap`)

Public entry point re-exporting all submodules for the finite-volume uniform mass gap study on
genuine 4D $SU(2)$ Wilson lattice integrals:

- `volume_gap.statement`: historical Jaffe–Witten finite-volume milestone (`VolumeUniformMilestone`),
  stronger transfer-operator approximant estimate (`TransferGap`, handling zero restriction
  separately), single-box / selected-sector / subsequence variants, and ordered regulator &
  large-volume limit passage theorems.
- `volume_gap.rect_wilson`: genuine 4D rectangular $SU(2)$ Wilson integrals, exact 4-axis
  permutation symmetry, unconditional `ThermalBridge.Wilson.Matches`, and exact extensive-canceling
  rectangular defect derivative & integral identity.
- `volume_gap.transfer_kernel`: gauge-projected positive Lüscher transfer kernel, exact local gauge
  and `ℤ₂³` center-twist invariance, uniform finite-rank positive Taylor approximation (yielding
  Lüscher positivity for all `β ≥ 0`), and exact `t`-step periodic trace identity.
- `volume_gap.transfer_operator`: physical gauge-invariant Hilbert space `physSpace`, 8 orthogonal
  `ℤ₂³` electric-flux sectors `fluxSector`, compactness/self-adjointness/positivity, simple
  strictly positive Perron–Frobenius vacuum (`vacMultiplicity = 1`), zero-restriction `β = 0` gap,
  exact Mercer trace expansion unconditionally discharging `Gromov.Quantum.Thermal.Tori` and
  `ThermalBridge.Wilson.Law`, and volume-uniform `TransferGap` / `SelectedSectorGap` from defect
  or pressure.
- `volume_gap.strong_coupling`: unconditional strong-coupling (`0 ≤ β < 1 / 72`) two-box plaquette
  comparison, rectangular defect, symmetric Wilson pressure, unconditional `Wilson.Control`
  (`0 ≤ β ≤ 1 / (72 exp 3)`), and unconditional volume-uniform `TransferGap` on the genuine
  gauge-invariant 4D $SU(2)$ transfer operator.
- `volume_gap.route_analysis`: Route 1 (`Wilson.Control`, finite-volume transfer gap without phase
  selection, exact spectral Shannon-entropy bound), Route 2 (opposite-slab Hilbert-space
  angle-length defect bound), and four formalized stress-test obstructions (fixed clock loss,
  vacuum multiplicity, extensive spatial degeneracy, and finite-coupling phase transition).
- `volume_gap.corollaries`: separate import of `ym_mass_gap.final` connecting both routes on
  genuine `wilsonRun` to `Final.from_thermal` and `Final.thermal_floor` with all dynamical and
  `Periods.Selected` matching hypotheses explicitly on the left.
-/
