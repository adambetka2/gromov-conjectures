module

public import gromov.physics.core.calculus
public import Mathlib.Algebra.Lie.Basic

@[expose] public section

/-!
Definitions for the Yang–Mills Gauss constraint (cf. Oh–Tataru, arXiv:1709.08604):
finite-dimensional metric Lie algebras (including concrete `su2`), covariant derivative `D_A`,
Gauss constraint `D_A^* E`, curvature `F_{ij}`, covariant curvature derivative `D_k F_{ij}`,
irreducibility, and the infinitesimal irreducibility Gram matrix.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Set

namespace Gromov.Physics.YangMills

/-- A finite-dimensional real Lie algebra on `Vec d = Fin d → ℝ` equipped with an
Ad-invariant Euclidean inner product `⟨[X, Y], Z⟩ + ⟨Y, [X, Z]⟩ = 0`. -/
structure MetricLieAlg (d : ℕ) where
  bracket : Vec d → Vec d → Vec d
  bracket_add_left : ∀ X Y Z, bracket (X + Y) Z = bracket X Z + bracket Y Z
  bracket_smul_left : ∀ (c : ℝ) X Y, bracket (c • X) Y = c • bracket X Y
  bracket_antisymm : ∀ X Y, bracket X Y = -bracket Y X
  bracket_jacobi : ∀ X Y Z,
    bracket X (bracket Y Z) + bracket Y (bracket Z X) + bracket Z (bracket X Y) = 0
  ad_invariant : ∀ X Y Z,
    euclInner (bracket X Y) Z + euclInner Y (bracket X Z) = 0

namespace MetricLieAlg

variable {d : ℕ} (L : MetricLieAlg d)

lemma bracket_add_right (X Y Z : Vec d) :
    L.bracket X (Y + Z) = L.bracket X Y + L.bracket X Z := by
  rw [L.bracket_antisymm X (Y + Z), L.bracket_add_left, neg_add,
    ← L.bracket_antisymm X Y, ← L.bracket_antisymm X Z]

lemma bracket_smul_right (c : ℝ) (X Y : Vec d) :
    L.bracket X (c • Y) = c • L.bracket X Y := by
  rw [L.bracket_antisymm X (c • Y), L.bracket_smul_left, ← smul_neg, ← L.bracket_antisymm]

lemma bracket_zero_left (Y : Vec d) : L.bracket 0 Y = 0 := by
  have h := L.bracket_smul_left 0 0 Y
  simpa using h

lemma bracket_zero_right (X : Vec d) : L.bracket X 0 = 0 := by
  rw [L.bracket_antisymm, L.bracket_zero_left, neg_zero]

lemma bracket_neg_left (X Y : Vec d) : L.bracket (-X) Y = -L.bracket X Y := by
  simpa using L.bracket_smul_left (-1) X Y

lemma bracket_neg_right (X Y : Vec d) : L.bracket X (-Y) = -L.bracket X Y := by
  simpa using L.bracket_smul_right (-1) X Y

lemma bracket_sub_left (X Y Z : Vec d) :
    L.bracket (X - Y) Z = L.bracket X Z - L.bracket Y Z := by
  rw [sub_eq_add_neg, L.bracket_add_left, L.bracket_neg_left, ← sub_eq_add_neg]

lemma bracket_sub_right (X Y Z : Vec d) :
    L.bracket X (Y - Z) = L.bracket X Y - L.bracket X Z := by
  rw [sub_eq_add_neg, L.bracket_add_right, L.bracket_neg_right, ← sub_eq_add_neg]

lemma bracket_self (X : Vec d) : L.bracket X X = 0 := by
  funext a
  have h := congrFun (L.bracket_antisymm X X) a
  simp only [Pi.neg_apply, Pi.zero_apply] at h ⊢
  linarith

lemma bracket_sum_left {ι : Type*} (s : Finset ι) (f : ι → Vec d) (Y : Vec d) :
    L.bracket (∑ i ∈ s, f i) Y = ∑ i ∈ s, L.bracket (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L.bracket_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, L.bracket_add_left, ih, Finset.sum_insert ha]

lemma bracket_sum_right {ι : Type*} (s : Finset ι) (X : Vec d) (f : ι → Vec d) :
    L.bracket X (∑ i ∈ s, f i) = ∑ i ∈ s, L.bracket X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L.bracket_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, L.bracket_add_right, ih, Finset.sum_insert ha]

lemma bracket_leibniz (X Y Z : Vec d) :
    L.bracket X (L.bracket Y Z) = L.bracket (L.bracket X Y) Z + L.bracket Y (L.bracket X Z) := by
  have hj := L.bracket_jacobi X Y Z
  have h1 : L.bracket Y (L.bracket Z X) = -L.bracket Y (L.bracket X Z) := by
    rw [L.bracket_antisymm Z X, L.bracket_neg_right]
  have h2 : L.bracket Z (L.bracket X Y) = -L.bracket (L.bracket X Y) Z :=
    L.bracket_antisymm Z (L.bracket X Y)
  rw [h1, h2] at hj
  funext a
  have ha := congrFun hj a
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at ha
  simp only [Pi.add_apply]
  linarith

/-- Bilinear map representation of the Lie bracket. -/
def bracketBilin : Vec d →ₗ[ℝ] Vec d →ₗ[ℝ] Vec d :=
  LinearMap.mk₂ ℝ L.bracket L.bracket_add_left L.bracket_smul_left
    L.bracket_add_right L.bracket_smul_right

/-- Continuous bilinear map representation of the Lie bracket. -/
def bracketCLM : Vec d →L[ℝ] Vec d →L[ℝ] Vec d :=
  ∑ a : Fin d, (ContinuousLinearMap.proj (R := ℝ) a).smulRight
    (∑ b : Fin d, (ContinuousLinearMap.proj (R := ℝ) b).smulRight (L.bracket (eVec a) (eVec b)))

@[simp] lemma bracketCLM_apply (X Y : Vec d) : L.bracketCLM X Y = L.bracket X Y := by
  have hX : X = ∑ a : Fin d, X a • eVec a := by
    funext c; simp [eVec, Pi.single_apply]
  have hY : Y = ∑ b : Fin d, Y b • eVec b := by
    funext c; simp [eVec, Pi.single_apply]
  have hL : L.bracketCLM X Y = ∑ a : Fin d, X a • ∑ b : Fin d, Y b • L.bracket (eVec a) (eVec b) := by
    change ContinuousLinearMap.apply ℝ (Vec d) Y
      (ContinuousLinearMap.apply ℝ (Vec d →L[ℝ] Vec d) X
        (∑ a : Fin d, (ContinuousLinearMap.proj (R := ℝ) a).smulRight
          (∑ b : Fin d, (ContinuousLinearMap.proj (R := ℝ) b).smulRight (L.bracket (eVec a) (eVec b))))) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change X a • ContinuousLinearMap.apply ℝ (Vec d) Y
      (∑ b : Fin d, (ContinuousLinearMap.proj (R := ℝ) b).smulRight (L.bracket (eVec a) (eVec b))) = _
    rw [map_sum]
    rfl
  rw [hL]
  conv_rhs => rw [hX, L.bracket_sum_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [L.bracket_smul_left]
  congr 1
  conv_rhs => rw [hY, L.bracket_sum_right]
  exact Finset.sum_congr rfl fun b _ => (L.bracket_smul_right (Y b) (eVec a) (eVec b)).symm

lemma bracket_contDiffAt {n : ℕ} {f g : Vec n → Vec d} {x : Vec n}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => L.bracket (f y) (g y)) x := by
  have h := (L.bracketCLM.contDiff.contDiffAt.comp (f := f) x hf).clm_apply hg
  simpa only [Function.comp_apply, bracketCLM_apply] using h

lemma bracket_contDiff {n : ℕ} {f g : Vec n → Vec d}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun y => L.bracket (f y) (g y)) :=
  contDiff_iff_contDiffAt.mpr fun _ => L.bracket_contDiffAt hf.contDiffAt hg.contDiffAt

lemma pderiv_bracket {n : ℕ} {f g : Vec n → Vec d} {x : Vec n} (i : Fin n)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => L.bracket (f y) (g y)) x =
      L.bracket (pderiv i f x) (g x) + L.bracket (f x) (pderiv i g x) := by
  have h := L.bracketCLM.fderiv_of_bilinear hf hg
  have heq : (fun y => L.bracket (f y) (g y)) = (fun y => L.bracketCLM (f y) (g y)) := by
    funext y; exact (L.bracketCLM_apply (f y) (g y)).symm
  rw [heq, pderiv, h]
  change L.bracketCLM (f x) (pderiv i g x) + L.bracketCLM (pderiv i f x) (g x) = _
  rw [L.bracketCLM_apply, L.bracketCLM_apply, add_comm]

/-- Matrix of `ad_X : v ↦ [X, v]` in the standard basis. -/
def adMat (X : Vec d) : Matrix (Fin d) (Fin d) ℝ := fun a b => L.bracket X (eVec b) a

lemma adMat_mulVec (X v : Vec d) : L.adMat X *ᵥ v = L.bracket X v := by
  have hv : v = ∑ b : Fin d, v b • eVec b := by
    funext a; simp [eVec, Pi.single_apply]
  conv_rhs => rw [hv, L.bracket_sum_right]
  funext a
  simp only [Matrix.mulVec, dotProduct, adMat, Finset.sum_apply, L.bracket_smul_right,
    Pi.smul_apply, smul_eq_mul, mul_comm]

lemma adMat_skew (X : Vec d) : (L.adMat X)ᵀ = -L.adMat X := by
  ext a b
  have h := L.ad_invariant X (eVec a) (eVec b)
  have h1 : euclInner (L.bracket X (eVec a)) (eVec b) = L.bracket X (eVec a) b := by
    simp [euclInner, eVec, Pi.single_apply]
  have h2 : euclInner (eVec a) (L.bracket X (eVec b)) = L.bracket X (eVec b) a := by
    simp [euclInner, eVec, Pi.single_apply]
  rw [h1, h2] at h
  simp only [Matrix.transpose_apply, Matrix.neg_apply, adMat]
  linarith

end MetricLieAlg

/-- The concrete 3-dimensional compact simple Lie algebra `su(2) ≅ (ℝ³, ×)`. -/
def su2Bracket (u v : Vec 3) : Vec 3
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

def su2 : MetricLieAlg 3 where
  bracket := su2Bracket
  bracket_add_left X Y Z := by
    funext i; fin_cases i <;> simp [su2Bracket] <;> ring
  bracket_smul_left c X Y := by
    funext i; fin_cases i <;> simp [su2Bracket] <;> ring
  bracket_antisymm X Y := by
    funext i; fin_cases i <;> simp [su2Bracket] <;> ring
  bracket_jacobi X Y Z := by
    funext i; fin_cases i <;> simp [su2Bracket] <;> ring
  ad_invariant X Y Z := by
    simp [euclInner, Fin.sum_univ_three, su2Bracket]
    ring

/-! ### Yang–Mills fields, Gauss constraint, curvature, and irreducibility -/

/-- A `𝔤`-valued 1-form / spatial connection or electric field on `ℝⁿ`. -/
abbrev YMField (n d : ℕ) := Vec n → Fin n → Vec d

/-- A `𝔤`-valued 0-form / gauge parameter or charge density on `ℝⁿ`. -/
abbrev YMGauge (n d : ℕ) := Vec n → Vec d

variable {n d : ℕ}

/-- Covariant exterior derivative `(D_A φ)_i = ∂_i φ + [A_i, φ]` (formal adjoint of Gauss law). -/
def ymCovDeriv (L : MetricLieAlg d) (A : YMField n d) (φ : YMGauge n d)
    (x : Vec n) (i : Fin n) : Vec d :=
  pderiv i φ x + L.bracket (A x i) (φ x)

/-- Yang–Mills Gauss constraint `D_A^* E = -∑_i (∂_i E_i + [A_i, E_i])`. -/
def ymGauss (L : MetricLieAlg d) (A E : YMField n d) (x : Vec n) : Vec d :=
  -∑ i : Fin n, (pderiv i (fun y => E y i) x + L.bracket (A x i) (E x i))

/-- Linearization of `(A, E) ↦ D_A^* E` in direction `(a, e)`:
`D𝒢_{(A, E)}(a, e) = D_A^* e - ∑_i [a_i, E_i]`. -/
def ymGaussLin (L : MetricLieAlg d) (A E a e : YMField n d) (x : Vec n) : Vec d :=
  ymGauss L A e x - ∑ i : Fin n, L.bracket (a x i) (E x i)

/-- Yang–Mills curvature 2-form `F_{ij}(A) = ∂_i A_j - ∂_j A_i + [A_i, A_j]`. -/
def ymCurvature (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) (i j : Fin n) : Vec d :=
  pderiv i (fun y => A y j) x - pderiv j (fun y => A y i) x + L.bracket (A x i) (A x j)

/-- First covariant derivative of curvature `D_k F_{ij}(A) = ∂_k F_{ij} + [A_k, F_{ij}]`. -/
def ymCurvatureDeriv (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) (k i j : Fin n) : Vec d :=
  pderiv k (fun y => ymCurvature L A y i j) x + L.bracket (A x k) (ymCurvature L A x i j)

/-- A connection `A` is irreducible on `U` if `ker(D_A|_U) = {0}` on smooth gauge parameters. -/
def YMIrreducibleOn (L : MetricLieAlg d) (U : Set (Vec n)) (A : YMField n d) : Prop :=
  ∀ φ : YMGauge n d, ContDiff ℝ ∞ φ → (∀ x ∈ U, ∀ i, ymCovDeriv L A φ x i = 0) →
    ∀ x ∈ U, φ x = 0

/-- Infinitesimal holonomy Gram matrix at `x` from `F_{ij}` and `D_k F_{ij}`:
`G_A(x) = ∑_{i,j} (ad_{F_{ij}})ᵀ ad_{F_{ij}} + ∑_{k,i,j} (ad_{D_k F_{ij}})ᵀ ad_{D_k F_{ij}}`. -/
def ymGram (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) : Matrix (Fin d) (Fin d) ℝ :=
  (∑ i : Fin n, ∑ j : Fin n,
    (L.adMat (ymCurvature L A x i j))ᵀ * L.adMat (ymCurvature L A x i j)) +
  (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
    (L.adMat (ymCurvatureDeriv L A x k i j))ᵀ * L.adMat (ymCurvatureDeriv L A x k i j))

/-- Pointwise infinitesimal irreducibility: the curvature + first-derivative holonomy Gram matrix
is invertible (`det G_A(x) > 0`, equivalently `ker(ad_F, ad_{DF}) = {0}`). -/
def YMInfinitesimallyIrreducible (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) : Prop :=
  0 < (ymGram L A x).det

/-- Curvature-only Gram matrix `G_A^{(0)}(x) = ∑_{i,j} (ad_{F_{ij}})ᵀ ad_{F_{ij}}`. -/
def ymGram0 (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (L.adMat (ymCurvature L A x i j))ᵀ * L.adMat (ymCurvature L A x i j)

end Gromov.Physics.YangMills
end
