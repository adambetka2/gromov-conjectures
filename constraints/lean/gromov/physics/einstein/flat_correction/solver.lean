module

public import gromov.physics.einstein.flat_correction.statement
public import gromov.physics.einstein.flat_correction.fourier_bound

@[expose] public section

/-!
# Bounded Linear Flat Einstein Constraint Solver on `L²(B)`

Using the dense subspace `embedL2B.range ⊆ L²(B)` (`denseRange_embedL2B`), the completeness
of `H₀²(B; Sym²)` and `H₀¹(B; Sym²)`, the exact smooth right-inverse identities
`weakLinH_smoothSolverH` and `weakLinM_smoothSolverM`, and the uniform `L² → Ḣ² / H²` and
`L² → Ḣ¹ / H¹` Fourier-slice bounds from `flat_correction/fourier_bound.lean`, we extend
`smoothSolverH` and `smoothSolverM` via `LinearMap.extendOfNorm` to bounded linear operators:

- `S_H : L2B ℝ →L[ℝ] H02 Sym2Tensor`,
- `S_M : L2B EuclVec →L[ℝ] H01 Sym2Tensor`,
- `S0 : L2B ℝ × L2B EuclVec →L[ℝ] H02 Sym2Tensor × H01 Sym2Tensor`,

assemble `flatCorrectionSolver : FlatCorrectionSolver`, and prove the full target proposition
`flatCorrectionTarget : FlatCorrectionTarget`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology RealInnerProductSpace
open Filter Topology Set MeasureTheory
open Gromov.Physics Gromov.Physics.Einstein

namespace Gromov.Physics.Einstein.FlatCorrection

/-- Bounded linear Hamiltonian solver `S_H : L²(B; ℝ) →L[ℝ] H₀²(B; Sym²)` obtained by
continuous linear extension of `smoothSolverH` from the dense subspace `C_c^∞(B; ℝ)`. -/
def S_H : L2B ℝ →L[ℝ] H02 Sym2Tensor :=
  (embedH02.comp smoothSolverH).extendOfNorm embedL2B

/-- Bounded linear momentum solver `S_M : L²(B; ℝ³) →L[ℝ] H₀¹(B; Sym²)` obtained by
continuous linear extension of `smoothSolverM` from the dense subspace `C_c^∞(B; ℝ³)`. -/
def S_M : L2B EuclVec →L[ℝ] H01 Sym2Tensor :=
  (embedH01.comp smoothSolverM).extendOfNorm embedL2B

/-- Combined bounded linear solver `S₀ = (S_H, S_M)`. -/
def S0 : L2B ℝ × L2B EuclVec →L[ℝ] H02 Sym2Tensor × H01 Sym2Tensor :=
  S_H.prodMap S_M

lemma S_H_embedL2B (ρ : CcInfB ℝ) :
    S_H (embedL2B ρ) = embedH02 (smoothSolverH ρ) :=
  LinearMap.extendOfNorm_eq denseRange_embedL2B ⟨C_H, smoothSolverH_norm_le⟩ ρ

lemma S_M_embedL2B (J : CcInfB EuclVec) :
    S_M (embedL2B J) = embedH01 (smoothSolverM J) :=
  LinearMap.extendOfNorm_eq denseRange_embedL2B ⟨C_M, smoothSolverM_norm_le⟩ J

/-- Uniform inhomogeneous `L² → H²` bound for `S_H` with constant `C_H` independent of `ρ`. -/
theorem S_H_norm_le (ρ : L2B ℝ) : ‖S_H ρ‖ ≤ C_H * ‖ρ‖ :=
  LinearMap.norm_extendOfNorm_apply_le denseRange_embedL2B C_H smoothSolverH_norm_le ρ

/-- Uniform inhomogeneous `L² → H¹` bound for `S_M` with constant `C_M` independent of `J`. -/
theorem S_M_norm_le (J : L2B EuclVec) : ‖S_M J‖ ≤ C_M * ‖J‖ :=
  LinearMap.norm_extendOfNorm_apply_le denseRange_embedL2B C_M smoothSolverM_norm_le J

private lemma continuous_H01_homNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] : Continuous (H01.homNorm (V := V)) := by
  unfold H01.homNorm H1Space.homNorm
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum Finset.univ fun i _ =>
      ((H1Space.d1CLM i).continuous.comp continuous_subtypeVal).norm.pow 2)

private lemma continuous_H02_homNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] : Continuous (H02.homNorm (V := V)) := by
  unfold H02.homNorm H2Space.homNorm
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ =>
        ((H2Space.d2CLM i j).continuous.comp continuous_subtypeVal).norm.pow 2)

/-- Uniform homogeneous `L² → Ḣ²` bound for `S_H` with constant `C_H_hom` independent of `ρ`. -/
theorem S_H_homNorm_le (ρ : L2B ℝ) : H02.homNorm (S_H ρ) ≤ C_H_hom * ‖ρ‖ := by
  have hcl : IsClosed { f : L2B ℝ | H02.homNorm (S_H f) ≤ C_H_hom * ‖f‖ } :=
    isClosed_le (continuous_H02_homNorm.comp S_H.continuous) (continuous_const.mul continuous_norm)
  have hsub : Set.range (embedL2B (V := ℝ)) ⊆ { f : L2B ℝ | H02.homNorm (S_H f) ≤ C_H_hom * ‖f‖ } := by
    rintro _ ⟨f, rfl⟩
    simpa only [Set.mem_ofPred_eq, S_H_embedL2B f] using smoothSolverH_homNorm_le f
  exact closure_minimal hsub hcl (by rw [denseRange_embedL2B.closure_eq]; trivial)

/-- Uniform homogeneous `L² → Ḣ¹` bound for `S_M` with constant `C_M_hom` independent of `J`. -/
theorem S_M_homNorm_le (J : L2B EuclVec) : H01.homNorm (S_M J) ≤ C_M_hom * ‖J‖ := by
  have hcl : IsClosed { f : L2B EuclVec | H01.homNorm (S_M f) ≤ C_M_hom * ‖f‖ } :=
    isClosed_le (continuous_H01_homNorm.comp S_M.continuous) (continuous_const.mul continuous_norm)
  have hsub : Set.range (embedL2B (V := EuclVec)) ⊆
      { f : L2B EuclVec | H01.homNorm (S_M f) ≤ C_M_hom * ‖f‖ } := by
    rintro _ ⟨f, rfl⟩
    simpa only [Set.mem_ofPred_eq, S_M_embedL2B f] using smoothSolverM_homNorm_le f
  exact closure_minimal hsub hcl (by rw [denseRange_embedL2B.closure_eq]; trivial)

/-- Exact weak Hamiltonian equation on all of `L²(B; ℝ)` after zero extension:
`weakLinH (S_H ρ) = zeroExt (ρ - projH ρ)`. -/
theorem weakLinH_S_H (ρ : L2B ℝ) :
    weakLinH (S_H ρ) = zeroExt (ρ - projH ρ) := by
  have hcl : IsClosed { f : L2B ℝ | weakLinH (S_H f) = zeroExt (f - projH f) } :=
    isClosed_eq (weakLinH.continuous.comp S_H.continuous)
      (zeroExt.continuous.comp (continuous_id.sub projH.continuous))
  have hsub : Set.range (embedL2B (V := ℝ)) ⊆
      { f : L2B ℝ | weakLinH (S_H f) = zeroExt (f - projH f) } := by
    rintro _ ⟨f, rfl⟩
    simpa only [Set.mem_ofPred_eq, S_H_embedL2B f] using weakLinH_smoothSolverH f
  exact closure_minimal hsub hcl (by rw [denseRange_embedL2B.closure_eq]; trivial)

/-- Exact weak momentum equation on all of `L²(B; ℝ³)` after zero extension:
`weakLinM (S_M J) = zeroExt (J - projM J)`. -/
theorem weakLinM_S_M (J : L2B EuclVec) :
    weakLinM (S_M J) = zeroExt (J - projM J) := by
  have hcl : IsClosed { f : L2B EuclVec | weakLinM (S_M f) = zeroExt (f - projM f) } :=
    isClosed_eq (weakLinM.continuous.comp S_M.continuous)
      (zeroExt.continuous.comp (continuous_id.sub projM.continuous))
  have hsub : Set.range (embedL2B (V := EuclVec)) ⊆
      { f : L2B EuclVec | weakLinM (S_M f) = zeroExt (f - projM f) } := by
    rintro _ ⟨f, rfl⟩
    simpa only [Set.mem_ofPred_eq, S_M_embedL2B f] using weakLinM_smoothSolverM f
  exact closure_minimal hsub hcl (by rw [denseRange_embedL2B.closure_eq]; trivial)

/-- Exact combined weak Einstein constraint equation on `L²(B; ℝ) × L²(B; ℝ³)` after zero extension. -/
theorem weakLin0_S0 (f : L2B ℝ × L2B EuclVec) :
    weakLin0 (S0 f) = (zeroExt (f.1 - projH f.1), zeroExt (f.2 - projM f.2)) :=
  Prod.ext (weakLinH_S_H f.1) (weakLinM_S_M f.2)

/-- Complete bundled flat linearized Einstein constraint correction solver on the Euclidean unit ball `B ⊂ ℝ³`. -/
def flatCorrectionSolver : FlatCorrectionSolver where
  S_H := S_H
  S_M := S_M
  C_H := C_H
  C_M := C_M
  C_H_hom := C_H_hom
  C_M_hom := C_M_hom
  C_H_pos := C_H_pos
  C_M_pos := C_M_pos
  C_H_hom_pos := C_H_hom_pos
  C_M_hom_pos := C_M_hom_pos
  solves_H := weakLinH_S_H
  solves_M := weakLinM_S_M
  bound_H2 := S_H_norm_le
  bound_H1 := S_M_norm_le
  bound_H2_hom := S_H_homNorm_le
  bound_H1_hom := S_M_homNorm_le
  weak_kid_iff := isWeakFlatKID_iff

/-- Main theorem: existence of a bounded linear flat Einstein constraint correction operator
`S₀ : L²(B; ℝ) × L²(B; ℝ³) →L[ℝ] H₀²(B; Sym²) × H₀¹(B; Sym²)` with zero extension, exact 10-mode
idempotent projection `Π = proj0`, distinct uniform inhomogeneous `H² × H¹` and homogeneous
`Ḣ² × Ḣ¹` bounds, global distributional pairing against `Einstein.adjEinstein I 0`, and full
weak `L²(B)` KID cokernel characterization. -/
theorem flatCorrectionTarget : FlatCorrectionTarget :=
  flatCorrectionSolver.toTarget

end Gromov.Physics.Einstein.FlatCorrection
end
