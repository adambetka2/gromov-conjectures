module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import ym_mass_gap.bending.gauss_cost.airy
public import ym_mass_gap.bending.gauss_cost.matrix_valley
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Local Hilbert-space estimates for gauge derivatives. These lemmas do
not assume a gap. The identification of the blocks with derivatives of
a gauge-invariant function and the differential analysis are on paper. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace YMMassGap.Bending.GaussCost
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At the vertex the skew pieces form an antisymmetric array of
six rows. The prescribed row sums fix its least possible squared norm. -/
theorem vertex (A : Fin 6 → Fin 6 → E) (J : Fin 6 → E)
    (anti : ∀ i j, A i j = -A j i) (row : ∀ i, ∑ j, A i j = J i) :
    (∑ i, ‖J i‖ ^ 2) / 3 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  have col (j : Fin 6) : ∑ i, A i j = -J j := by
    conv_lhs => arg 2; ext i; rw [anti i j]
    rw [Finset.sum_neg_distrib, row]
  have zero : ∑ i, J i = 0 := by
    have e : (∑ i, J i) = -(∑ i, J i) := by
      calc
        _ = ∑ i, ∑ j, A i j := by simp only [row]
        _ = ∑ j, ∑ i, A i j := Finset.sum_comm
        _ = _ := by simp only [col, Finset.sum_neg_distrib]
    apply norm_eq_zero.mp
    have v := congrArg (fun x => ⟪x,∑ i, J i⟫) e
    simp only [inner_neg_left, real_inner_self_eq_norm_sq] at v
    nlinarith
  have r : (∑ i, ∑ j, ⟪A i j,J i⟫) = ∑ i, ‖J i‖ ^ 2 := by
    simp only [← sum_inner, row, real_inner_self_eq_norm_sq]
  have s : (∑ i, ∑ j, ⟪A i j,J j⟫) = -(∑ j, ‖J j‖ ^ 2) := by
    rw [Finset.sum_comm]
    simp only [← sum_inner, col, inner_neg_left, real_inner_self_eq_norm_sq,
      Finset.sum_neg_distrib]
  have d : (∑ i, ∑ j, ‖J i - J j‖ ^ 2) = 12 * ∑ i, ‖J i‖ ^ 2 := by
    simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← inner_sum, zero, inner_zero_right, mul_zero,
      sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have p := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) (fun j _ =>
      sq_nonneg ‖(6:ℝ) • A i j - (J i - J j)‖))
  simp only [norm_sub_sq_real ((6:ℝ) • _) _, inner_sub_right,
    real_inner_smul_left, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6),
    mul_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at p
  linarith only [p,r,s,d]

/-- One Cauchy bound handles both the five symmetric neighbors and
the next five links where columns may be counted twice. -/
theorem weighted {ι : Type*} [Fintype ι] (v : ι → E) (m : ι → ℝ)
    (hm : ∀ i, 0 < m i) {c : ℝ} (hc : 0 < c) (budget : ∑ i, m i ≤ c) :
    ‖∑ i, v i‖ ^ 2 ≤ c * ∑ i, ‖v i‖ ^ 2 / m i := by
  let z := ∑ i, v i
  have point (i : ι) :
      2 * c * ⟪v i,z⟫ ≤ c^2 * (‖v i‖^2 / m i) + m i * ‖z‖^2 := by
    have p := sq_nonneg ‖c • v i - m i • z‖
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (hm i).le] at p
    have hi := hm i
    field_simp
    linarith only [p]
  have p := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [← Finset.mul_sum, ← sum_inner, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul] at p
  change 2*c*⟪z,z⟫ ≤ _ at p
  rw [real_inner_self_eq_norm_sq] at p
  change ‖z‖^2 ≤ _
  apply le_of_mul_le_mul_left _ hc
  linarith only [p, mul_le_mul_of_nonneg_right budget (sq_nonneg ‖z‖)]

theorem symmetric (v : Fin 5 → E) : ‖∑ i, v i‖ ^ 2 / 5 ≤ ∑ i, ‖v i‖ ^ 2 := by
  have p := weighted v (fun _ => 1) (fun _ => by norm_num)
    (c := 5) (by norm_num) (by simp)
  simp only [div_one] at p
  linarith

theorem next_layer (v : Fin 5 → E) (m : Fin 5 → ℝ)
    (hm : ∀ i, 0 < m i) (budget : ∑ i, m i ≤ 6) :
    ‖∑ i, v i‖ ^ 2 ≤ 6 * ∑ i, ‖v i‖^2 / m i :=
  weighted v m hm (by norm_num) budget

/-- After counting incidences, A and F denote ordered adjacent and
disjoint pairs, Q the gradient energy, D the same-link Hessian energy. -/
theorem mixed {A F Q D : ℝ} (stars : Q / 3 + 2 * D / 5 ≤ A) (outer : A ≤ 6 * F) :
    7/18 * Q + 7/15 * D ≤ A + F := by linarith

/-- Combine the six-link stars and the outer rows. The geometry inputs
identify the same adjacent-pair energy in two frames, and count the
weighted disjoint pairs. No lower estimate for either sum is an input. -/
theorem incidence {V L : Type*} [Fintype V] [Fintype L]
    (a : V → Fin 6 → Fin 6 → E) (j : V → Fin 6 → E)
    (s : V → Fin 6 → Fin 5 → E) (v : L → Fin 5 → E) (m : L → Fin 5 → ℝ)
    (anti : ∀ x i k, a x i k = -a x k i) (row : ∀ x i, ∑ k, a x i k = j x i)
    (hm : ∀ l i, 0 < m l i) (budget : ∀ l, ∑ i, m l i ≤ 6)
    {A F Q D : ℝ}
    (casimir : ∑ x, ∑ i, ‖j x i‖^2 = Q)
    (diagonal : ∑ x, ∑ i, ‖∑ k, s x i k‖^2 = 2*D)
    (adjacent : (∑ x, ∑ i, ∑ k, ‖a x i k‖^2) + (∑ x, ∑ i, ∑ k, ‖s x i k‖^2) = A)
    (columns : ∑ l, ‖∑ k, v l k‖^2 = A)
    (disjoint : (∑ l, ∑ k, ‖v l k‖^2 / m l k) ≤ F) :
    7/18 * Q + 7/15 * D ≤ A + F := by
  have ha := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => vertex (a x) (j x) (anti x) (row x))
  rw [← Finset.sum_div, casimir] at ha
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => symmetric (s x i)))
  simp only [← Finset.sum_div, diagonal] at hs
  have hv := Finset.sum_le_sum (s := Finset.univ)
    (fun l _ => next_layer (v l) (m l) (hm l) (budget l))
  rw [columns, ← Finset.mul_sum] at hv
  exact mixed (by linarith only [ha,hs,adjacent]) (by linarith only [hv,disjoint])

/-- A comparison of the matrix-model first two levels, given the
radial bound, the angular bound and a variational energy. -/
theorem matrix_gap {vacuum excited a b : ℝ}
    (vac : vacuum ≤ 81855873 / 19827520)
    (first : 2338/1000 < a) (second : 40879/10000 < b)
    (comparison : min (2*a+b) (a+20/3) / 2 ≤ excited) :
    2535/10000 < excited - vacuum := by
  rcases le_total (2*a+b) (a+20/3) with h | h
  · rw [min_eq_left h] at comparison
    linarith
  · rw [min_eq_right h] at comparison
    linarith

theorem response {A F Q D L B rate d : ℝ} (stars : Q / 3 + 2 * D / 5 ≤ A)
    (outer : A ≤ 6 * F) (links : d * Q ≤ L)
    (bochner : rate * Q = L + A + F - B) :
    (7/18 + d - rate) * Q + 7/15 * D ≤ B := by
  linarith only [mixed stars outer, links, bochner]

/-- The inequality used on the localized pieces in the lower min-max
comparison. There is no assumption that the projection has full rank. -/
theorem localize {p e r s m x y t err : ℝ} (lo : p - e ≥ s*t + m*(x-y) - err)
    (slow : r*y ≤ t) (hs : 0 ≤ s) (norm : y ≤ x) (cost : s*r ≤ m) :
    e + s*r*x - err ≤ p := by
  linarith only [lo, mul_le_mul_of_nonneg_left slow hs,
    mul_le_mul_of_nonneg_right cost (sub_nonneg.mpr norm)]

/-- The loss from clipping a normalized source. At cutoff 1/t the
bounded pairing is at most t, the vacuum tail probability at most t²,
and the low-state tail probability exceeds it by at most 2t². -/
theorem clipped {core tail t p q : ℝ} (hc : |core| ≤ t) (ht : tail^2 ≤ p)
    (mass : p ≤ q + 2*t^2) (vac : q ≤ t^2) :
    (core + tail)^2 ≤ 8 * t^2 := by
  have hc' := pow_le_pow_left₀ (abs_nonneg core) hc 2
  rw [sq_abs] at hc'
  linarith only [hc', ht, mass, vac, sq_nonneg (core-tail)]

/-- **Unconditional SU(2) Matrix-Model Spectral Gap Assembly (`matrix-valley.md` §§2–6)**:
Discharges all three numerical inputs to `matrix_gap` from scratch:
1. The exact physical `L²(ℝ⁹, leb9)` Rayleigh quotient `81855873 / 19827520` of the gauge-invariant
   singlet trial function `MatrixValley.psiPhys` (`MatrixValley.variational_rayleigh_L2_exact`),
2. Certified first two zeros `a₁, a₂` of the decaying Airy function `Airy.airyNorm (-x)` with
   `2338/1000 < a₁ < 40879/10000 < a₂` (`Airy.airyNorm_first_two_zeros`),
3. Complemented by the 9D sum-of-squares decomposition (`MatrixValley.matrix_sos_integral_and_lower_bound`)
   and the `10/3` angular Riccati supersolution lower bound (`MatrixValley.angular_L_lower_bound`). -/
theorem matrix_gap_unconditional :
    ∃ a₁ a₂ : ℝ,
      Airy.airyNorm (-a₁) = 0 ∧
      Airy.airyNorm (-a₂) = 0 ∧
      (∀ x ∈ Set.Ico (0 : ℝ) a₁, 0 < Airy.airyNorm (-x)) ∧
      (∀ x ∈ Set.Ioo a₁ a₂, Airy.airyNorm (-x) < 0) ∧
      (0 < ∫ X, (MatrixValley.psiPhys X) ^ 2 ∂MatrixValley.leb9) ∧
      ∀ {vacuum excited : ℝ},
        vacuum ≤
          (∫ X, ((1 / 2 : ℝ) * (∑ k : Fin 9, (MatrixValley.pderiv9 k MatrixValley.psiPhys X) ^ 2) +
              (1 / 2 : ℝ) * MatrixValley.WVal X * (MatrixValley.psiPhys X) ^ 2) ∂MatrixValley.leb9) /
            (∫ X, (MatrixValley.psiPhys X) ^ 2 ∂MatrixValley.leb9) →
        min (2 * a₁ + a₂) (a₁ + 20 / 3) / 2 ≤ excited →
        2535 / 10000 < excited - vacuum := by
  obtain ⟨a₁, a₂, ha₁, _, ha₂, hz1, hz2, hpos, hneg⟩ := Airy.airyNorm_first_two_zeros
  obtain ⟨hden_pos, hray⟩ := MatrixValley.variational_rayleigh_L2_exact
  refine ⟨a₁, a₂, hz1, hz2, hpos, hneg, hden_pos, fun hvac hexc => ?_⟩
  rw [hray] at hvac
  exact matrix_gap hvac ha₁ ha₂ hexc

end YMMassGap.Bending.GaussCost
