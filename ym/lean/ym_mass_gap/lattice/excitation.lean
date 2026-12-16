module

public import ym_mass_gap.lattice.excitation.defs
public import ym_mass_gap.lattice.excitation.haar_moments
public import ym_mass_gap.lattice.excitation.variance
public import ym_mass_gap.lattice.excitation.one_step

@[expose] public section

/-!
# Genuine Wilson Excitation on the Reflection Plane (`YMMassGap.Lattice.Excitation`)

Constructs a genuine reflection-plane excitation for the 4D `SU(2)` Wilson lattice gauge theory
(`wilson4DInfiniteOS`) using the normalized trace of the spatial `(0, 1)` plaquette at the origin
on the reflection plane `t = 0`:

1. **Observable & Centering (`defs.lean`)**:
   - `spatialPlaqPosObs : PosLocalGaugeObs4` with `spatialPlaqObs_thetaSiteZ4` and
     `spatialPlaqObs_gauge_invariant`.
   - `centeredPlaqObs β hβ = osCenter (wilson4DInfiniteOS β hβ) spatialPlaqPosObs` centers the
     plaquette using the actual infinite-volume Wilson expectation `wilson4DInfExpect β hβ`.
   - `plaqExcitedVec β hβ : OSHilbert (wilson4DInfiniteOS β hβ)` is orthogonal to `osVac` with
     exact variance norm squared and connected one-step transfer correlation.

2. **Volume-Independent Conditional Variance & OS Norm Positivity (`variance.lean`)**:
   - Varying one link of the spatial plaquette against `SU(2)` Haar measure while controlling the
     at most `6` plaquettes touching that link yields `(1 / 4) * exp (-12 |β|) ≤ Var(P₀)` uniformly
     on finite cubes (`wilsonCubeExpect K β`, `1 ≤ K`) and periodic boxes (`wilsonExpect4 L T β`,
     `3 ≤ L, 3 ≤ T`) for all `β : ℝ`.
   - Passing both moments (`𝔼[P₀]` and `𝔼[P₀²]`) to `wilson4DInfExpect β hβ` yields
     `(1 / 4) * exp (-12 β) ≤ ‖plaqExcitedVec β hβ‖²` for all `0 < β < 1 / 72`.

3. **Zero-Coupling Control (`defs.lean`, `variance.lean`)**:
   - On the exact `β = 0` Wilson measures (`wilsonCubeExpect K 0`, `wilsonPeriodicBoxExpect N 0`,
     `wilsonOpenBoxExpect N 0`, and the infinite-volume OS system `wilson4DZeroCouplingOS`), the
     centered spatial plaquette `zeroPlaqVec` has strictly positive OS norm `‖zeroPlaqVec‖² = 1 / 4`,
     yet `⟪zeroPlaqVec, T zeroPlaqVec⟫ = 0` and `T zeroPlaqVec = 0` (immediate erasure in one step).

4. **Strict One-Step Positivity & Fixed-Lattice vs. Physical-Time Survival (`haar_moments.lean`,
   `one_step.lean`)**:
   - Exact `O(β⁴)` strong-coupling expansion on finite cubes (`1 / 1024` from the 6-face unit cube)
     combined with the `K = 6, R = 1` Dobrushin truncation bound (`O(β⁵)`) establishes an explicit
     positive threshold `0 < betaStar ≤ 1 / 72` such that for all `0 < β < betaStar`:
     `(1 / 4096) * β ^ 4 ≤ ⟪ψ, T ψ⟫ ≤ 72 * β * ‖ψ‖²`, hence `0 < ⟪ψ, T ψ⟫` and `T ψ ≠ 0`.
   - Multi-step lattice correlations decay geometrically `⟪ψ, T^[k] ψ⟫ ≤ (72 * β) ^ k * ‖ψ‖² → 0`,
     and by `YMMassGap.Survival.no_survival_below`, no continuum scaling limit at any fixed coupling
     `β ∈ (0, 1 / 72)` retains a positive-time excitation (`¬ Survival.Survives S`).
-/

set_option autoImplicit false
noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

namespace YMMassGap.Excitation

/-- **Master Theorem: Genuine Wilson Plaquette Excitation, Zero-Coupling Control, Strict One-Step
Positivity, and Fixed-Lattice vs. Physical-Time Survival Distinction**.

1. For every coupling `β` in the proved strong-coupling interval `(0, 1 / 72)`:
   - `plaqExcitedVec β hβ` is orthogonal to `osVac (wilson4DInfiniteOS β hβ)`,
   - its OS norm squared satisfies the volume-independent bound
     `(1 / 4) * exp (-12 * β) ≤ ‖plaqExcitedVec β hβ‖ ^ 2` (so `plaqExcitedVec β hβ ≠ 0`),
   - its `k`-step correlations decay geometrically as `(72 * β) ^ k * ‖plaqExcitedVec β hβ‖ ^ 2`.
2. At zero coupling (`β = 0`), `zeroPlaqVec` in `wilson4DZeroCouplingOS` has positive OS norm
   `‖zeroPlaqVec‖ ^ 2 = 1 / 4` (`zeroPlaqVec ≠ 0`), yet is immediately erased in one lattice step
   (`T zeroPlaqVec = 0`).
3. Below the explicit positive threshold `betaStar` (`0 < betaStar ≤ 1 / 72`), for every
   `0 < β < betaStar`:
   - the one-step transfer correlation is strictly positive with two-sided bracket
     `(1 / 4096) * β ^ 4 ≤ ⟪ψ, T ψ⟫ ≤ 72 * β * ‖ψ‖ ^ 2` and `T ψ ≠ 0`,
   - yet fixed-lattice positivity does not yield survival at fixed physical time: every
     `Survival.Scaling S (fun _ => wilson4DInfiniteOS β hβ) a` satisfies `¬ Survival.Survives S`. -/
theorem wilson4D_genuine_excitation :
    (∀ {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72),
      plaqExcitedVec β hβ ≠ 0 ∧
      inner ℝ (plaqExcitedVec β hβ) (osVac (wilson4DInfiniteOS β hβ)) = 0 ∧
      (1 / 4 : ℝ) * Real.exp (-12 * β) ≤ ‖plaqExcitedVec β hβ‖ ^ 2) ∧
    (inner ℝ zeroPlaqVec (osVac wilson4DZeroCouplingOS) = 0 ∧
      ‖zeroPlaqVec‖ ^ 2 = 1 / 4 ∧
      zeroPlaqVec ≠ 0 ∧
      inner ℝ zeroPlaqVec (osTransfer wilson4DZeroCouplingOS zeroPlaqVec) = 0 ∧
      osTransfer wilson4DZeroCouplingOS zeroPlaqVec = 0) ∧
    (0 < betaStar ∧ betaStar ≤ 1 / 72) ∧
    (∀ {β : ℝ} (hβ : 0 < β ∧ β < 1 / 72), β < betaStar →
      (1 / 4096 : ℝ) * β ^ 4 ≤
          inner ℝ (plaqExcitedVec β hβ)
            (osTransfer (wilson4DInfiniteOS β hβ) (plaqExcitedVec β hβ)) ∧
        inner ℝ (plaqExcitedVec β hβ)
            (osTransfer (wilson4DInfiniteOS β hβ) (plaqExcitedVec β hβ)) ≤
          72 * β * ‖plaqExcitedVec β hβ‖ ^ 2 ∧
        osTransfer (wilson4DInfiniteOS β hβ) (plaqExcitedVec β hβ) ≠ 0 ∧
        (∀ k : ℕ, inner ℝ (plaqExcitedVec β hβ)
            ((osTransfer (wilson4DInfiniteOS β hβ))^[k] (plaqExcitedVec β hβ)) ≤
          (72 * β) ^ k * ‖plaqExcitedVec β hβ‖ ^ 2) ∧
        (∀ (S : ContinuousOSSystem) (a : ℕ → ℝ),
          Survival.Scaling S (fun _ => wilson4DInfiniteOS β hβ) a → ¬ Survival.Survives S)) := by
  refine ⟨fun hβ => wilson4D_plaq_excited_nonzero hβ,
    wilson4D_zero_coupling_control,
    ⟨betaStar_pos, betaStar_le⟩,
    fun hβ hsmall => ?_⟩
  have hfs := wilson4D_fixed_lattice_vs_physical_survival hβ hsmall
  have hpos := wilson4D_plaq_one_step_pos hβ hsmall
  exact ⟨hfs.1, hfs.2.1, hpos.2, hfs.2.2.1, hfs.2.2.2⟩

end YMMassGap.Excitation
end
