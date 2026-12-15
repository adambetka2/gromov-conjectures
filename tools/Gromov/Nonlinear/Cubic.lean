import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Exact realization of arbitrary smooth symmetric cubic tensors in Cartesian charts

The target has the fixed flat tensor `∑ₐ dyₐ ⊗ dyₐ ⊗ dyₐ`. The construction
uses products of differentials and polarization, rather than a dimension count
or an assumption of a right inverse. No smallness or positivity is required.
-/

noncomputable section

open scoped BigOperators ContDiff
namespace Gromov.Nonlinear.Cubic

abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Coeff (n : ℕ) := Space n → Fin n → Fin n → Fin n → ℝ
abbrev Block (n : ℕ) := Fin n × (Fin n × Fin n)
abbrev Target (n : ℕ) := (Block n × (Fin 4 × Fin 7)) ⊕ (Fin n ⊕ Fin n)

def T (c : Coeff n) (x u v w : Space n) : ℝ :=
  ∑ p : Block n, c x p.1 p.2.1 p.2.2 * u p.1 * v p.2.1 * w p.2.2

def pull [Fintype A] (f : A → Space n → ℝ) (x u v w : Space n) : ℝ :=
  ∑ a, fderiv ℝ (f a) x u * fderiv ℝ (f a) x v * fderiv ℝ (f a) x w

private def polar (a b c : Space n → ℝ) (j : Fin 7) : Space n → ℝ :=
  ![a+b+c, -(a+b), -(a+c), -(b+c), a, b, c] j

private theorem smooth_polar {a b c : Space n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (j : Fin 7) :
    ContDiff ℝ ∞ (polar a b c j) := by
  fin_cases j
  · exact (ha.add hb).add hc
  · exact (ha.add hb).neg
  · exact (ha.add hc).neg
  · exact (hb.add hc).neg
  · exact ha
  · exact hb
  · exact hc

private theorem polar_diag {a b c : Space n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (x v : Space n) :
    pull (polar a b c) x v v v =
      6 * fderiv ℝ a x v * fderiv ℝ b x v * fderiv ℝ c x v := by
  have ha' := (ha.differentiable (by simp) x)
  have hb' := (hb.differentiable (by simp) x)
  have hc' := (hc.differentiable (by simp) x)
  simp [pull, polar, Fin.sum_univ_succ, fderiv_add, fderiv_neg, ha', hb', hc',
    ha'.add hb']
  ring

private def block (a b c e : Space n → ℝ) (j : Fin 4) (k : Fin 7) : Space n → ℝ :=
  ![polar ((1/6 : ℝ) • (a * b)) c e k,
    polar ((-1/12 : ℝ) • a) (b * c) e k,
    polar ((-1/12 : ℝ) • a) (b * e) c k,
    polar ((1/12 : ℝ) • a) (c * e) b k] j

private theorem smooth_block {a b c e : Space n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (he : ContDiff ℝ ∞ e) (j : Fin 4) (k : Fin 7) :
    ContDiff ℝ ∞ (block a b c e j k) := by
  fin_cases j
  · exact smooth_polar ((ha.mul hb).const_smul (1/6 : ℝ)) hc he k
  · exact smooth_polar (ha.const_smul (-1/12 : ℝ)) (hb.mul hc) he k
  · exact smooth_polar (ha.const_smul (-1/12 : ℝ)) (hb.mul he) hc k
  · exact smooth_polar (ha.const_smul (1/12 : ℝ)) (hc.mul he) hb k

private theorem block_diag {a b c e : Space n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (he : ContDiff ℝ ∞ e) (x v : Space n) :
    (∑ j : Fin 4, pull (block a b c e j) x v v v) =
      a x * fderiv ℝ b x v * fderiv ℝ c x v * fderiv ℝ e x v := by
  have ha' := (ha.differentiable (by simp) x)
  have hb' := (hb.differentiable (by simp) x)
  have hc' := (hc.differentiable (by simp) x)
  have he' := (he.differentiable (by simp) x)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change pull (polar ((1/6 : ℝ) • (a * b)) c e) x v v v +
      (pull (polar ((-1/12 : ℝ) • a) (b * c) e) x v v v +
        (pull (polar ((-1/12 : ℝ) • a) (b * e) c) x v v v +
          pull (polar ((1/12 : ℝ) • a) (c * e) b) x v v v)) = _
  have hab : ContDiff ℝ ∞ ((1/6 : ℝ) • (a * b)) := (ha.mul hb).const_smul (1/6 : ℝ)
  have han : ContDiff ℝ ∞ ((-1/12 : ℝ) • a) := ha.const_smul (-1/12 : ℝ)
  have hap : ContDiff ℝ ∞ ((1/12 : ℝ) • a) := ha.const_smul (1/12 : ℝ)
  have hbc : ContDiff ℝ ∞ (b * c) := hb.mul hc
  have hbe : ContDiff ℝ ∞ (b * e) := hb.mul he
  have hce : ContDiff ℝ ∞ (c * e) := hc.mul he
  rw [polar_diag hab hc he, polar_diag han hbc he,
    polar_diag han hbe hc, polar_diag hap hce hb]
  simp [fderiv_const_smul, fderiv_mul, ha', hb', hc', he', ha'.mul hb', smul_eq_mul]
  ring

private def coord (i : Fin n) (x : Space n) : ℝ := x i

private theorem smooth_coord (i : Fin n) : ContDiff ℝ ∞ (coord i) :=
  (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ).contDiff

@[simp] private theorem deriv_coord (i : Fin n) (x v : Space n) :
    fderiv ℝ (coord i) x v = v i := by
  change fderiv ℝ (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ) x v = v i
  rw [ContinuousLinearMap.fderiv]; rfl

def realization (c : Coeff n) : Target n → Space n → ℝ
  | .inl (p, j, k) =>
      block (fun x => c x p.1 p.2.1 p.2.2) (coord p.1) (coord p.2.1) (coord p.2.2) j k
  | .inr (.inl i) => coord i
  | .inr (.inr i) => -(coord i)

theorem realization_smooth (c : Coeff n)
    (hc : ∀ i j k, ContDiff ℝ ∞ (fun x => c x i j k)) :
    ContDiff ℝ ∞ (fun x a => realization c a x) := by
  apply contDiff_pi.mpr
  intro a
  rcases a with ⟨p,j,k⟩ | (i | i)
  · exact smooth_block (hc _ _ _) (smooth_coord _) (smooth_coord _) (smooth_coord _) j k
  · exact smooth_coord _
  · exact (smooth_coord _).neg

theorem realization_injective (c : Coeff n) :
    Function.Injective (fun x a => realization c a x) := by
  intro x y h
  ext i
  exact congrFun h (.inr (.inl i))

theorem diagonal_exact (c : Coeff n)
    (hc : ∀ i j k, ContDiff ℝ ∞ (fun x => c x i j k)) (x v : Space n) :
    pull (realization c) x v v v = T c x v v v := by
  classical
  unfold pull T
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hcancel : (∑ i : Fin n, fderiv ℝ (realization c (.inr (.inl i))) x v *
      fderiv ℝ (realization c (.inr (.inl i))) x v *
      fderiv ℝ (realization c (.inr (.inl i))) x v) +
      (∑ i : Fin n, fderiv ℝ (realization c (.inr (.inr i))) x v *
      fderiv ℝ (realization c (.inr (.inr i))) x v *
      fderiv ℝ (realization c (.inr (.inr i))) x v) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    simp [realization, fderiv_neg]
  rw [hcancel, add_zero, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_prod_type]
  change (∑ j : Fin 4, pull
    (block (fun y => c y p.1 p.2.1 p.2.2) (coord p.1) (coord p.2.1) (coord p.2.2) j)
    x v v v) = _
  rw [block_diag (hc _ _ _) (smooth_coord _) (smooth_coord _) (smooth_coord _)]
  simp

def Symmetric (c : Coeff n) : Prop :=
  (∀ x i j k, c x i j k = c x j i k) ∧ (∀ x i j k, c x i j k = c x i k j)

private theorem T_swap12 {c : Coeff n} (hc : Symmetric c) (x u v w : Space n) :
    T c x u v w = T c x v u w := by
  classical
  simp only [T, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hc.1 x j i k]
  ring

private theorem T_swap23 {c : Coeff n} (hc : Symmetric c) (x u v w : Space n) :
    T c x u v w = T c x u w v := by
  classical
  simp only [T, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hc.2 x i k j]
  ring

private theorem polarization {V : Type*} [Add V] (B : V → V → V → ℝ)
    (a1 : ∀ u v w z, B (u + v) w z = B u w z + B v w z)
    (a2 : ∀ u v w z, B u (v + w) z = B u v z + B u w z)
    (a3 : ∀ u v w z, B u v (w + z) = B u v w + B u v z)
    (s1 : ∀ u v w, B u v w = B v u w)
    (s2 : ∀ u v w, B u v w = B u w v) (u v w : V) :
    B (u+v+w) (u+v+w) (u+v+w) - B (u+v) (u+v) (u+v)
      - B (u+w) (u+w) (u+w) - B (v+w) (v+w) (v+w) +
      B u u u + B v v v + B w w w = 6 * B u v w := by
  have p1 := s2 u w v
  have p2 := s1 v u w
  have p3 : B v w u = B u v w := (s2 v w u).trans p2
  have p4 : B w u v = B u v w := (s1 w u v).trans p1
  have p5 : B w v u = B u v w := (s2 w v u).trans p4
  simp only [a1, a2, a3, p1, p2, p3, p4, p5]
  ring

private theorem pull_polarization [Fintype A] (f : A → Space n → ℝ) (x u v w : Space n) :
    pull f x (u+v+w) (u+v+w) (u+v+w) - pull f x (u+v) (u+v) (u+v)
      - pull f x (u+w) (u+w) (u+w) - pull f x (v+w) (v+w) (v+w) +
      pull f x u u u + pull f x v v v + pull f x w w w = 6 * pull f x u v w := by
  apply polarization
  · intro a b c d
    simp [pull, add_mul, Finset.sum_add_distrib]
  · intro a b c d
    simp [pull, mul_add, add_mul, Finset.sum_add_distrib]
  · intro a b c d
    simp [pull, mul_add, Finset.sum_add_distrib]
  · intro a b c
    unfold pull
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro a b c
    unfold pull
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem T_polarization {c : Coeff n} (h : Symmetric c) (x u v w : Space n) :
    T c x (u+v+w) (u+v+w) (u+v+w) - T c x (u+v) (u+v) (u+v)
      - T c x (u+w) (u+w) (u+w) - T c x (v+w) (v+w) (v+w) +
      T c x u u u + T c x v v v + T c x w w w = 6 * T c x u v w := by
  apply polarization
  · intro a b d e
    simp [T, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  · intro a b d e
    simp [T, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  · intro a b d e
    simp [T, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · exact T_swap12 h x
  · exact T_swap23 h x

theorem exact_trilinear (c : Coeff n)
    (hc : ∀ i j k, ContDiff ℝ ∞ (fun x => c x i j k)) (hs : Symmetric c)
    (x u v w : Space n) : pull (realization c) x u v w = T c x u v w := by
  have hp := pull_polarization (realization c) x u v w
  simp only [diagonal_exact c hc] at hp
  rw [T_polarization hs] at hp
  exact (mul_left_cancel₀ (by norm_num : (6 : ℝ) ≠ 0) hp).symm

private theorem realization_fderiv (c : Coeff n)
    (hc : ∀ i j k, ContDiff ℝ ∞ (fun x => c x i j k))
    (x v : Space n) (a : Target n) :
    fderiv ℝ (fun y b => realization c b y) x v a =
      fderiv ℝ (realization c a) x v := by
  have hd (b : Target n) : DifferentiableAt ℝ (realization c b) x :=
    ((contDiff_pi.mp (realization_smooth c hc)) b).differentiable (by simp) x
  rw [fderiv_pi hd]; rfl

private theorem realization_fderiv_injective (c : Coeff n)
    (hc : ∀ i j k, ContDiff ℝ ∞ (fun x => c x i j k)) (x : Space n) :
    Function.Injective (fderiv ℝ (fun y b => realization c b y) x) := by
  intro u v huv
  ext i
  have hh := congrFun huv (.inr (.inl i))
  rw [realization_fderiv c hc, realization_fderiv c hc] at hh
  simpa only [realization, deriv_coord] using hh

/-- Every smooth symmetric covariant cubic tensor on Euclidean space is the
pullback of the fixed diagonal cubic tensor by a smooth injective immersion.
All tangent triples, not only repeated tangent vectors, are included. -/
theorem exists_exact_cubic_immersion (c : Coeff n)
    (hc : ∀ i j k, ContDiff ℝ ∞ (fun x => c x i j k)) (hs : Symmetric c) :
    ∃ F : Space n → Target n → ℝ,
      ContDiff ℝ ∞ F ∧ Function.Injective F ∧
      (∀ x, Function.Injective (fderiv ℝ F x)) ∧
      ∀ x u v w, (∑ a, fderiv ℝ F x u a * fderiv ℝ F x v a *
        fderiv ℝ F x w a) = T c x u v w := by
  refine ⟨fun x a => realization c a x, realization_smooth c hc, realization_injective c,
    realization_fderiv_injective c hc, ?_⟩
  intro x u v w
  simp only [realization_fderiv c hc]
  exact exact_trilinear c hc hs x u v w

/-- The selected immersion depends on the tensor coefficients pointwise.
In particular, changing the coefficients only inside a set does not move the
selected realization at any point outside that set. -/
theorem realization_congr_at {c₀ c₁ : Coeff n} {x : Space n}
    (h : ∀ i j k, c₀ x i j k = c₁ x i j k) :
    (fun a => realization c₀ a x) = fun a => realization c₁ a x := by
  funext a
  rcases a with ⟨p,j,k⟩ | (i | i)
  · fin_cases j <;> fin_cases k <;> simp [realization, block, polar, h]
  · rfl
  · rfl

/-- Relative exact realization from the canonical base immersion: an arbitrary
smooth symmetric perturbation supported in `U` has an exact global lift that
agrees with the canonical base outside `U`. The cubic identity holds on the
whole source and involves the actual Fréchet derivative. -/
theorem exists_relative_cubic_lift (c₀ c₁ : Coeff n) (U : Set (Space n))
    (h₁ : ∀ i j k, ContDiff ℝ ∞ (fun x => c₁ x i j k)) (hs₁ : Symmetric c₁)
    (hrel : ∀ x ∉ U, ∀ i j k, c₀ x i j k = c₁ x i j k) :
    ∃ F : Space n → Target n → ℝ,
      ContDiff ℝ ∞ F ∧ Function.Injective F ∧
      (∀ x, Function.Injective (fderiv ℝ F x)) ∧
      (∀ x ∉ U, F x = fun a => realization c₀ a x) ∧
      ∀ x u v w, (∑ a, fderiv ℝ F x u a * fderiv ℝ F x v a *
        fderiv ℝ F x w a) = T c₁ x u v w := by
  refine ⟨fun x a => realization c₁ a x, realization_smooth c₁ h₁, realization_injective c₁,
    realization_fderiv_injective c₁ h₁, ?_, ?_⟩
  · intro x hx
    exact (realization_congr_at (hrel x hx)).symm
  · intro x u v w
    simp only [realization_fderiv c₁ h₁]
    exact exact_trilinear c₁ h₁ hs₁ x u v w

#print axioms exists_exact_cubic_immersion
#print axioms exists_relative_cubic_lift
end Gromov.Nonlinear.Cubic
