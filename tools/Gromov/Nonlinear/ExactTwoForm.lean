import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact two-form pullback equation

In Cartesian coordinates, the primitive of a smooth exact two-form is a smooth
covector field `∑ᵢ aᵢ(x) dxᵢ`. The construction below realizes its exterior
derivative as the pullback of the fixed flat symplectic form `∑ᵢ dpᵢ ∧ dqᵢ`.
It matches the full alternating bilinear form at every source point, not just
a characteristic distribution or a linearized equation.
-/

noncomputable section

open scoped BigOperators ContDiff
namespace Gromov.Nonlinear.ExactTwoForm

abbrev Space (n : ℕ) := Fin n → ℝ

def exterior (a : Fin n → Space n → ℝ) (x u v : Space n) : ℝ :=
  ∑ i, (fderiv ℝ (a i) x u * v i - fderiv ℝ (a i) x v * u i)

def symplectic (u v : (Fin n ⊕ Fin n) → ℝ) : ℝ :=
  ∑ i : Fin n, (u (.inr i) * v (.inl i) - v (.inr i) * u (.inl i))

def graph (a : Fin n → Space n → ℝ) (x : Space n) : (Fin n ⊕ Fin n) → ℝ
  | .inl i => x i
  | .inr i => a i x

private theorem graph_smooth (a : Fin n → Space n → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) : ContDiff ℝ ∞ (graph a) := by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i => exact (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ).contDiff
  | inr i => exact ha i

private theorem graph_d (a : Fin n → Space n → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (x u : Space n) (i : Fin n ⊕ Fin n) :
    fderiv ℝ (graph a) x u i =
      match i with
      | .inl j => u j
      | .inr j => fderiv ℝ (a j) x u := by
  have hd (j : Fin n ⊕ Fin n) : DifferentiableAt ℝ (fun y => graph a y j) x :=
    ((contDiff_pi.mp (graph_smooth a ha)) j).differentiable (by simp) x
  cases i with
  | inl j =>
      change fderiv ℝ (fun y i => graph a y i) x u (.inl j) = u j
      rw [fderiv_pi hd]
      change fderiv ℝ (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ) x u = u j
      rw [ContinuousLinearMap.fderiv]; rfl
  | inr j =>
      rw [fderiv_pi hd]; rfl

theorem exists_exact_symplectic_immersion (a : Fin n → Space n → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) :
    ∃ F : Space n → (Fin n ⊕ Fin n) → ℝ,
      ContDiff ℝ ∞ F ∧ Function.Injective F ∧
      (∀ x, Function.Injective (fderiv ℝ F x)) ∧
      ∀ x u v, symplectic (fderiv ℝ F x u) (fderiv ℝ F x v) = exterior a x u v := by
  refine ⟨graph a, graph_smooth a ha, ?_, ?_, ?_⟩
  · intro x y heq
    ext i
    exact congrFun heq (.inl i)
  · intro x u v heq
    ext i
    simpa [graph_d a ha] using congrFun heq (.inl i)
  · intro x u v
    simp [symplectic, exterior, graph_d a ha]

#print axioms exists_exact_symplectic_immersion
end Gromov.Nonlinear.ExactTwoForm
