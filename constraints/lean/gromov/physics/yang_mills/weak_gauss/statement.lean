module

public import gromov.physics.yang_mills.weak_gauss.defs

@[expose] public section

/-!
# Exact Target Statements for Weak `su(2)` Yang–Mills Gauss Law and Near-Flat Cost

This file states the exact mathematical propositions to be proved, BEFORE constructing the
analytic solvers and cost proofs. All definitions and statements are audited independently in
`weak_gauss/statement_audit.lean` against `Gromov.Physics.YangMills.Defs`,
`Gromov.Physics.Einstein.FlatCorrection`, `Gromov.Physics.Projected`, and Mathlib.

Classical charge obstructions on the Euclidean unit 3-ball `B ⊂ ℝ³` are kept completely
separate from the Osterwalder–Schrader vacuum (`YMMassGap`).
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology RealInnerProductSpace
open Filter Topology Set MeasureTheory
open Gromov.Physics Gromov.Physics.YangMills Gromov.Physics.Einstein.FlatCorrection

namespace Gromov.Physics.YangMills.WeakGauss

/-! ### 1. Flat bounded zero-extension solver for `E ↦ -div E` modulo the 3 constant color charges -/

/-- Bundled flat bounded zero-extension solver for `su(2)`-valued negative divergence on the
Euclidean unit 3-ball `B ⊂ ℝ³`, modulo the 3 constant color charges `projCharge`. -/
structure FlatGaussSolver where
  /-- Bounded linear right inverse modulo `projCharge`: `L²(B; su(2)) →L[ℝ] H₀¹(B; YM1Form)`. -/
  S_div : L2B EuclVec →L[ℝ] H01 YM1Form
  /-- Uniform inhomogeneous `L² → H¹` constant, independent of `ρ`. -/
  C_div : ℝ
  /-- Uniform homogeneous `L² → Ḣ¹` constant, independent of `ρ`. -/
  C_div_hom : ℝ
  C_div_pos : 0 < C_div
  C_div_hom_pos : 0 < C_div_hom
  /-- Exact weak equation after zero extension: `weakNegDiv (S_div ρ) = zeroExt (ρ - projCharge ρ)`. -/
  solves : ∀ ρ : L2B EuclVec, weakNegDiv (S_div ρ) = zeroExt (ρ - projCharge ρ)
  /-- Uniform inhomogeneous `L² → H¹` bound. -/
  bound_H1 : ∀ ρ : L2B EuclVec, ‖S_div ρ‖ ≤ C_div * ‖ρ‖
  /-- Uniform homogeneous `L² → Ḣ¹` bound (distinct from inhomogeneous `‖·‖`). -/
  bound_H1_hom : ∀ ρ : L2B EuclVec, H01.homNorm (S_div ρ) ≤ C_div_hom * ‖ρ‖
  /-- Weak `L²(B)` adjoint kernel identification: `IsWeakFlatGaussKernel φ ↔ φ ∈ FlatColorKernelL2`. -/
  weak_kernel_iff : ∀ φ : L2B EuclVec, IsWeakFlatGaussKernel φ ↔ φ ∈ FlatColorKernelL2

/-- Pure existential target proposition for the flat zero-extension negative-divergence solver,
weak adjoint kernel identification, and both range inclusions.
Quantifier order: `S_div`, `C_div`, `C_div_hom` are chosen ONCE, independently of `ρ`. -/
def FlatGaussTarget : Prop :=
  ∃ (S_div : L2B EuclVec →L[ℝ] H01 YM1Form) (C_div C_div_hom : ℝ),
    0 < C_div ∧ 0 < C_div_hom ∧
    projCharge.comp projCharge = projCharge ∧
    Module.finrank ℝ FlatColorKernelL2 = 3 ∧
    (∀ ρ : L2B EuclVec,
      weakNegDiv (S_div ρ) = zeroExt (ρ - projCharge ρ) ∧
      weakNegDivB (S_div ρ) = ρ - projCharge ρ ∧
      SupportedInB (S_div ρ).1.val ∧
      (∀ i : Fin 3, SupportedInB ((S_div ρ).1.d1 i)) ∧
      ‖S_div ρ‖ ≤ C_div * ‖ρ‖ ∧
      H01.homNorm (S_div ρ) ≤ C_div_hom * ‖ρ‖ ∧
      (∀ φ : YMGauge 3 3, ContDiff ℝ ∞ φ →
        ∫ x : Vec 3, ∑ i : Fin 3,
          ⟪(((S_div ρ).1.val : Vec 3 → YM1Form) x).comp i, toE3 (ymCovDeriv su2 0 φ x i)⟫ =
        ∫ x in unitBall, ⟪((ρ - projCharge ρ : L2B EuclVec) : Vec 3 → EuclVec) x, toE3 (φ x)⟫)) ∧
    (∀ φ : L2B EuclVec, IsWeakFlatGaussKernel φ ↔ φ ∈ FlatColorKernelL2) ∧
    (∀ E : H01 YM1Form, weakNegDivB E ∈ ZeroChargeL2) ∧
    (∀ ρ : L2B EuclVec, ρ ∈ ZeroChargeL2 → ∃ E : H01 YM1Form, weakNegDiv E = zeroExt ρ)

/-- Helper: integrating `zeroExt g` against a smooth gauge parameter `φ` on `ℝ³` equals the
`unitBall` integral. -/
lemma integral_zeroExt_inner_gauge (g : L2B EuclVec) {φ : YMGauge 3 3} (_hφ : ContDiff ℝ ∞ φ) :
    ∫ x : Vec 3, ⟪(zeroExt g : Vec 3 → EuclVec) x, toE3 (φ x)⟫ =
      ∫ x in unitBall, ⟪(g : Vec 3 → EuclVec) x, toE3 (φ x)⟫ := by
  rw [← integral_indicator unitBall_measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [zeroExt_coeFn g] with x hx
  rw [hx]
  by_cases hm : x ∈ unitBall
  · simp [Set.indicator_of_mem hm]
  · simp [Set.indicator_of_notMem hm]

/-- Any `FlatGaussSolver` immediately yields the full `FlatGaussTarget`, including both range
inclusions and global distributional pairing against `YangMills.ymCovDeriv su2 0`. -/
theorem FlatGaussSolver.toTarget (sol : FlatGaussSolver) : FlatGaussTarget := by
  refine ⟨sol.S_div, sol.C_div, sol.C_div_hom, sol.C_div_pos, sol.C_div_hom_pos,
    projCharge_idempotent, finrank_flatColorKernelL2, ?_, sol.weak_kernel_iff,
    weakNegDivB_totalCharge_eq_zero, ?_⟩
  · intro ρ
    have hB : weakNegDivB (sol.S_div ρ) = ρ - projCharge ρ := by
      change restrictB (weakNegDiv (sol.S_div ρ)) = _
      rw [sol.solves ρ, restrictB_zeroExt]
    refine ⟨sol.solves ρ, hB, H01.supportedInB_val (sol.S_div ρ),
      H01.supportedInB_d1 (sol.S_div ρ), sol.bound_H1 ρ, sol.bound_H1_hom ρ, ?_⟩
    intro φ hφ
    rw [← weakNegDiv_distributional (sol.S_div ρ) hφ, sol.solves ρ,
      integral_zeroExt_inner_gauge (ρ - projCharge ρ) hφ]
  · intro ρ hρ
    refine ⟨sol.S_div ρ, ?_⟩
    have hp : projCharge ρ = 0 := (projCharge_eq_zero_iff ρ).mpr hρ
    rw [sol.solves ρ, hp, sub_zero]

/-! ### 2. First charge map rank and sharp near-flat Gauss-law restoration cost -/

/-- The first charge map `E ↦ ∫_B L₁(E)` on divergence-free fields `E ∈ ker weakNegDivB`
has full rank 3 (is surjective onto `su(2) ≅ ℝ³`). -/
def FirstChargeRankThree (e₁ e₂ : Vec 3) : Prop :=
  Function.Surjective (firstChargeMap e₁ e₂) ∧
    Module.finrank ℝ (LinearMap.range (firstChargeMap e₁ e₂)) = 3

/-- Exact target proposition for restoring Gauss law near the flat connection along
`A_0 = 0`, `A_1 = ε x_0 e₁`, `A_2 = ε x_0 e₂` with independent color axes `e₁, e₂`:
1. Full rank 3 of the first charge map on divergence-free test fields.
2. Bounded linear right inverse `R(ε) : L²(B; su(2)) →L[ℝ] H₀¹(B; YM1Form)` for all
   `0 < |ε| ≤ ε₀` solving `weakGauss e₁ e₂ ε (R ε ρ) = ρ` with zero extension, satisfying the
   sharp two-scale bound `‖R ε ρ‖ ≤ C_unif ‖ρ‖ + (C_ch / |ε|) ‖totalCharge ρ‖` (in particular,
   uniform `O(1)` bound on zero-mean sources `totalCharge ρ = 0` and `O(1/|ε|)` upper bound on
   all sources).
3. Universal `Ω(1/|ε|)` lower bound for EVERY weak solution `E ∈ H₀¹(B; YM1Form)` in the
   inhomogeneous `H¹`, `L²`, and homogeneous `Ḣ¹` norms (with no regularity/selection assumption).
4. Matching `O(1/|ε|)` upper and `Ω(1/|ε|)` lower bounds on every fixed source with nonzero charge
   (witnessed explicitly on `colorBumpL2 0`).
5. Exact `Gromov.Physics.Projected` classification at order `k = 1`: vanishing order-1 projected
   obstructions (`D₁ = 0`), 3-dimensional order-0 obstructions (`dim D₀ = 3`), and exact
   `HasOrder`/`NeedsOrder` dichotomy. -/
def NearFlatGaussCostTarget (e₁ e₂ : Vec 3) : Prop :=
  FirstChargeRankThree e₁ e₂ ∧
  ∃ (R : ℝ → L2B EuclVec →L[ℝ] H01 YM1Form) (ε₀ C_unif C_ch c_low : ℝ),
    0 < ε₀ ∧ 0 < C_unif ∧ 0 < C_ch ∧ 0 < c_low ∧
    -- (a) Exact zero-extended bounded linear right inverse with sharp two-scale upper bound
    (∀ ε : ℝ, 0 < |ε| → |ε| ≤ ε₀ → ∀ ρ : L2B EuclVec,
      weakGauss e₁ e₂ ε (R ε ρ) = ρ ∧
      weakGaussR3 e₁ e₂ ε (R ε ρ) = zeroExt ρ ∧
      SupportedInB (R ε ρ).1.val ∧
      ‖R ε ρ‖ ≤ C_unif * ‖ρ‖ + (C_ch / |ε|) * ‖totalCharge ρ‖ ∧
      (totalCharge ρ = 0 → ‖R ε ρ‖ ≤ C_unif * ‖ρ‖) ∧
      (∀ φ : YMGauge 3 3, ContDiff ℝ ∞ φ →
        ∫ x in unitBall, ∑ i : Fin 3,
          ⟪(((R ε ρ).1.val : Vec 3 → YM1Form) x).comp i,
            toE3 (ymCovDeriv su2 (nearFlatConn e₁ e₂ ε) φ x i)⟫ =
        ∫ x in unitBall, ⟪(ρ : Vec 3 → EuclVec) x, toE3 (φ x)⟫)) ∧
    -- (b) Universal lower bound for ALL weak solutions in H¹, L², and Ḣ¹
    (∀ (ε : ℝ) (ρ : L2B EuclVec) (E : H01 YM1Form),
      weakGauss e₁ e₂ ε E = ρ →
        c_low * ‖totalCharge ρ‖ ≤ |ε| * ‖E‖ ∧
        c_low * ‖totalCharge ρ‖ ≤ |ε| * ‖E.1.val‖ ∧
        (c_low / 2) * ‖totalCharge ρ‖ ≤ |ε| * H01.homNorm E) ∧
    -- (c) Matching 1/|ε| upper and lower costs on any fixed nonzero-charge source
    (∀ ρ : L2B EuclVec, totalCharge ρ ≠ 0 →
      (∃ D > (0 : ℝ), ∀ ε : ℝ, 0 < |ε| → |ε| ≤ ε₀ →
        ∃ E : H01 YM1Form, weakGauss e₁ e₂ ε E = ρ ∧ |ε| * ‖E‖ ≤ D) ∧
      (∃ d > (0 : ℝ), ∀ ε : ℝ, 0 < |ε| →
        ∀ E : H01 YM1Form, weakGauss e₁ e₂ ε E = ρ → d ≤ |ε| * ‖E‖)) ∧
    -- (d) Exact Projected Taylor classification at order k = 1
    Gromov.Physics.Projected.obstacles (gaussTaylorCoeff e₁ e₂) (Fin.last 1) = ⊥ ∧
    Module.finrank ℝ (Gromov.Physics.Projected.obstacles (gaussTaylorCoeff e₁ e₂) (0 : Fin 2)) = 3 ∧
    (∀ ρ : L2B EuclVec,
      (Gromov.Physics.Projected.HasOrder (weakGauss e₁ e₂) 0 ρ ↔ totalCharge ρ = 0) ∧
      (totalCharge ρ ≠ 0 → Gromov.Physics.Projected.NeedsOrder (weakGauss e₁ e₂) 1 ρ) ∧
      Gromov.Physics.Projected.HasOrder (weakGauss e₁ e₂) 1 ρ)

end Gromov.Physics.YangMills.WeakGauss
end
