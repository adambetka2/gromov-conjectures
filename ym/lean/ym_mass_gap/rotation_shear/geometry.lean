module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Euclidean 4D rotation-shear geometry and constants (`rotation.md` §§2–5)

Formalizes the exact geometric ingredients behind the dyadic rotation-shear
contraction in 4D Euclidean Yang–Mills:

1. Exact contraction constants `K_rot = 8⁴ · (4π²/3)`,
   `lam_rot = (3/(2π)) · √(13/2)`, and `contractionConst A O D`.
2. Exact 1D Hopf/angular integrals yielding `∫_{S³} |ω n| dΩ = 4π²/3`,
   `E|n₁² − n₂²| = E|2 n₁ n₂| = 1/π`, `E|n₁ n₃| = 1/(2π)`, and the total
   coordinate-plane rotation flux weight `2π(3 O + D)`.
3. The 4D orthonormal polarization Frobenius identity `∑_{i<k} a_{ik}² = 1 − 2 ∑_i c_i²`
   and sharp polarization bound `∑_{i<k} |a_{ik}| + (1/2) ∑_i |c_i| ≤ √(13/2)`.
4. Dyadic tree subtree radius `< 1/7` and 1D cell-bracketing clearance `≥ 1/4`
   from all cell seams (strictly exceeding `1/7` by `3/28`).
-/
@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Real MeasureTheory intervalIntegral

namespace YMMassGap.RotationShear

/-! ## 1. Exact rotation-shear contraction constants (`rotation.md` eqs. (55)–(63)) -/

/-- Dyadic rotation-split constant `K = 8⁴ · (4π²/3)`. -/
def K_rot : ℝ := (8 : ℝ) ^ 4 * (4 * Real.pi ^ 2 / 3)

/-- Polarization-to-flux matching constant `λ = (3 / (2π)) · √(13/2)`. -/
def lam_rot : ℝ := (3 / (2 * Real.pi)) * Real.sqrt (13 / 2)

/-- Scale-averaged contraction constant `b(ℓ) = 16 K · min(A, √(λ O (3 O + D)))`. -/
def contractionConst (A O D : ℝ) : ℝ :=
  16 * K_rot * min A (Real.sqrt (lam_rot * O * (3 * O + D)))

/-- Dyadic scale ladder `L_j = 2 ℓ · 8^j` for tree depth `j`. -/
def dyadicScale (ℓ : ℝ) (j : ℕ) : ℝ := 2 * ℓ * (8 : ℝ) ^ j

theorem K_rot_pos : 0 < K_rot := by
  unfold K_rot
  positivity

theorem lam_rot_pos : 0 < lam_rot := by
  unfold lam_rot
  positivity

theorem contractionConst_nonneg {A O D : ℝ} (hA : 0 ≤ A) :
    0 ≤ contractionConst A O D := by
  unfold contractionConst
  have hK : 0 ≤ K_rot := K_rot_pos.le
  have hmin : 0 ≤ min A (Real.sqrt (lam_rot * O * (3 * O + D))) :=
    le_min hA (Real.sqrt_nonneg _)
  positivity

theorem dyadicScale_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) : 0 < dyadicScale ℓ j := by
  unfold dyadicScale
  positivity

theorem dyadicScale_zero (ℓ : ℝ) : dyadicScale ℓ 0 = 2 * ℓ := by
  simp [dyadicScale]

theorem dyadicScale_succ (ℓ : ℝ) (j : ℕ) :
    dyadicScale ℓ (j + 1) = 8 * dyadicScale ℓ j := by
  unfold dyadicScale
  rw [pow_succ]
  ring

/-- Exact algebraic match between the tree leaf constant `K · 16² · λ` and the
direct `S³` angular-flux bound `8⁴ √(13/2) · 16² · (2π)` (`rotation.md` eq. (62)). -/
theorem K_rot_mul_leaf_lam :
    K_rot * 16 ^ 2 * lam_rot = (8 : ℝ) ^ 4 * Real.sqrt (13 / 2) * 16 ^ 2 * (2 * Real.pi) := by
  unfold K_rot lam_rot
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-! ## 2. Exact `S³` Hopf / angular flux integrals (`rotation.md` eqs. (59), (61)) -/

/-- Radial integral in `∫_{S³} |ω n| dΩ = 2π² ∫₀¹ √t dt = 4π²/3`. -/
theorem integral_sqrt_unit : ∫ t in (0 : ℝ)..1, Real.sqrt t = 2 / 3 := by
  have heq : Set.EqOn (fun t : ℝ => Real.sqrt t) (fun t : ℝ => t ^ (1 / 2 : ℝ)) (Set.uIcc 0 1) := by
    intro t _
    exact Real.sqrt_eq_rpow t
  rw [intervalIntegral.integral_congr heq]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
  norm_num

theorem sphere3_rotation_flux_integral :
    2 * Real.pi ^ 2 * (∫ t in (0 : ℝ)..1, Real.sqrt t) = 4 * Real.pi ^ 2 / 3 := by
  rw [integral_sqrt_unit]
  ring

/-- Quarter-period cosine integral `∫₀^{π/2} cos θ dθ = 1`. -/
theorem integral_cos_quarter : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ = 1 := by
  rw [integral_cos]
  simp [Real.sin_pi_div_two]

/-- Hopf radial integral `∫₀¹ t dt = 1/2` for diagonal/same-plane `S³` averages. -/
theorem integral_id_unit : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
  simp

/-- Hopf radial integral `∫₀^{π/2} 2 sin² θ cos² θ dθ = π/8`
(the substitution `t = sin² θ` of `∫₀¹ √(t(1 − t)) dt = π/8`). -/
theorem integral_hopf_cross_radial :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2 = Real.pi / 8 := by
  let F : ℝ → ℝ := fun θ => θ / 4 - Real.sin (4 * θ) / 16
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (2 * (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) θ := by
      simpa using (hasDerivAt_id θ).div_const (4 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (4 * x) / 16)
        (Real.cos (4 * θ) * 4 / 16) θ := by
      have hm : HasDerivAt (fun x : ℝ => 4 * x) 4 θ := by
        simpa using (hasDerivAt_id θ).const_mul (4 : ℝ)
      exact (hm.sin).div_const (16 : ℝ)
    have hsub := h1.sub h2
    have htrig : 1 / 4 - Real.cos (4 * θ) * 4 / 16 =
        2 * (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2 := by
      have hc4 : Real.cos (4 * θ) = 1 - 2 * (Real.sin (2 * θ)) ^ 2 := by
        rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul']
        have hs := Real.sin_sq_add_cos_sq (2 * θ)
        linarith
      have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
      rw [hc4, hs2]
      ring
    rwa [htrig] at hsub
  have hint : IntervalIntegrable (fun θ => 2 * (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2)
      volume 0 (Real.pi / 2) := by
    exact (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hs : Real.sin (4 * (Real.pi / 2)) = 0 := by
    rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring]
    exact Real.sin_two_pi
  simp only [F, hs, mul_zero, Real.sin_zero, zero_div, sub_zero]
  ring

/-- Exact total `S³` angular flux weight for `T(n, ω n)` (`rotation.md` eq. (61)):
`Vol(S³) · (E|n₁² − n₂²| · O + E|2 n₁ n₂| · D + 4 E|n₁ n₃| · O) = 2π(3 O + D)`. -/
theorem sphere3_angular_flux_weight (O D : ℝ) :
    let eCos := (1 / (2 * Real.pi)) * (4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ)
    let eDiag := (∫ t in (0 : ℝ)..1, t) * eCos
    let eCross := (∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2) * eCos ^ 2
    2 * Real.pi ^ 2 * (eDiag * O + eDiag * D + 4 * eCross * O) = 2 * Real.pi * (3 * O + D) := by
  dsimp only
  rw [integral_cos_quarter, integral_id_unit, integral_hopf_cross_radial]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-! ## 3. 4D polarization Frobenius identity and `√(13/2)` bound (`rotation.md` eq. (60)) -/

/-- Diagonal polarization coefficient `c_i = p_i q_i`. -/
def polDiag (p q : Fin 4 → ℝ) (i : Fin 4) : ℝ := p i * q i

/-- Off-diagonal symmetric polarization coefficient `a_{ik} = p_i q_k + p_k q_i`. -/
def polOff (p q : Fin 4 → ℝ) (i k : Fin 4) : ℝ := p i * q k + p k * q i

/-- Exact Frobenius identity for orthonormal vectors `p, q ∈ ℝ⁴`:
`∑_{i<k} (p_i q_k + p_k q_i)² = 1 − 2 ∑_i (p_i q_i)²`. -/
theorem polarization_frobenius_id {p q : Fin 4 → ℝ}
    (hp : ∑ i : Fin 4, p i ^ 2 = 1)
    (hq : ∑ i : Fin 4, q i ^ 2 = 1)
    (horth : ∑ i : Fin 4, p i * q i = 0) :
    (∑ i : Fin 4, ∑ k : Fin 4, if i.val < k.val then (polOff p q i k) ^ 2 else 0) =
      1 - 2 * ∑ i : Fin 4, (polDiag p q i) ^ 2 := by
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two] at hp hq horth ⊢
  norm_num [polOff, polDiag]
  have h1 : (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) *
      (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) = 1 := by rw [hp, hq]; ring
  have h2 : (p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3) ^ 2 = 0 := by rw [horth]; ring
  linarith only [h1, h2]

private lemma six_term_cs (x0 x1 x2 x3 x4 x5 : ℝ) :
    (x0 + x1 + x2 + x3 + x4 + x5) ^ 2 ≤
      6 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2) := by
  nlinarith [sq_nonneg (x0 - x1), sq_nonneg (x0 - x2), sq_nonneg (x0 - x3),
    sq_nonneg (x0 - x4), sq_nonneg (x0 - x5), sq_nonneg (x1 - x2), sq_nonneg (x1 - x3),
    sq_nonneg (x1 - x4), sq_nonneg (x1 - x5), sq_nonneg (x2 - x3), sq_nonneg (x2 - x4),
    sq_nonneg (x2 - x5), sq_nonneg (x3 - x4), sq_nonneg (x3 - x5), sq_nonneg (x4 - x5)]

private lemma four_term_cs (y0 y1 y2 y3 : ℝ) :
    (y0 + y1 + y2 + y3) ^ 2 ≤ 4 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
  nlinarith [sq_nonneg (y0 - y1), sq_nonneg (y0 - y2), sq_nonneg (y0 - y3),
    sq_nonneg (y1 - y2), sq_nonneg (y1 - y3), sq_nonneg (y2 - y3)]

/-- Sharp polarization cost bound (`rotation.md` eq. (60)):
for any orthonormal `p, q ∈ ℝ⁴`,
`∑_{i<k} |p_i q_k + p_k q_i| + (1/2) ∑_i |p_i q_i| ≤ √(13/2)`. -/
theorem polarization_cost_bound {p q : Fin 4 → ℝ}
    (hp : ∑ i : Fin 4, p i ^ 2 = 1)
    (hq : ∑ i : Fin 4, q i ^ 2 = 1)
    (horth : ∑ i : Fin 4, p i * q i = 0) :
    (∑ i : Fin 4, ∑ k : Fin 4, if i.val < k.val then |polOff p q i k| else 0) +
      (1 / 2 : ℝ) * ∑ i : Fin 4, |polDiag p q i| ≤ Real.sqrt (13 / 2) := by
  have hfrob := polarization_frobenius_id hp hq horth
  set S_off := ∑ i : Fin 4, ∑ k : Fin 4, if i.val < k.val then |polOff p q i k| else 0
  set S_diag := ∑ i : Fin 4, |polDiag p q i|
  set Q_off := ∑ i : Fin 4, ∑ k : Fin 4, if i.val < k.val then (polOff p q i k) ^ 2 else 0
  set Q_diag := ∑ i : Fin 4, (polDiag p q i) ^ 2
  have hS_off_nn : 0 ≤ S_off :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by
      split_ifs <;> positivity
  have hS_diag_nn : 0 ≤ S_diag := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hQ_off_nn : 0 ≤ Q_off :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by
      split_ifs <;> positivity
  have hQ_diag_nn : 0 ≤ Q_diag := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs6 : S_off ^ 2 ≤ 6 * Q_off := by
    have hS : S_off = |polOff p q 0 1| + |polOff p q 0 2| + |polOff p q 0 3| +
        |polOff p q 1 2| + |polOff p q 1 3| + |polOff p q 2 3| := by
      dsimp [S_off]
      simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      ring
    have hQ : Q_off = (polOff p q 0 1) ^ 2 + (polOff p q 0 2) ^ 2 + (polOff p q 0 3) ^ 2 +
        (polOff p q 1 2) ^ 2 + (polOff p q 1 3) ^ 2 + (polOff p q 2 3) ^ 2 := by
      dsimp [Q_off]
      simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      ring
    rw [hS, hQ]
    simpa only [sq_abs] using six_term_cs |polOff p q 0 1| |polOff p q 0 2| |polOff p q 0 3|
      |polOff p q 1 2| |polOff p q 1 3| |polOff p q 2 3|
  have hcs4 : S_diag ^ 2 ≤ 4 * Q_diag := by
    have hS : S_diag = |polDiag p q 0| + |polDiag p q 1| + |polDiag p q 2| + |polDiag p q 3| := by
      dsimp [S_diag]; simp only [Fin.sum_univ_four]
    have hQ : Q_diag = (polDiag p q 0) ^ 2 + (polDiag p q 1) ^ 2 + (polDiag p q 2) ^ 2 +
        (polDiag p q 3) ^ 2 := by
      dsimp [Q_diag]; simp only [Fin.sum_univ_four]
    rw [hS, hQ]
    simpa only [sq_abs] using four_term_cs |polDiag p q 0| |polDiag p q 1|
      |polDiag p q 2| |polDiag p q 3|
  have h_off_le : S_off ≤ Real.sqrt (6 * Q_off) := by
    rw [← Real.sqrt_sq hS_off_nn]
    exact Real.sqrt_le_sqrt hcs6
  have h_diag_le : (1 / 2 : ℝ) * S_diag ≤ Real.sqrt Q_diag := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * S_diag := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h_comb_sq : (Real.sqrt (6 * Q_off) + Real.sqrt Q_diag) ^ 2 ≤ 13 / 2 := by
    have h2 : 0 ≤ (Real.sqrt Q_off - 2 * Real.sqrt 3 * Real.sqrt Q_diag) ^ 2 := sq_nonneg _
    have hs1 : Real.sqrt (6 * Q_off) = Real.sqrt 6 * Real.sqrt Q_off :=
      Real.sqrt_mul (by norm_num) Q_off
    have hs6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hs6_sq : (Real.sqrt (6 * Q_off)) ^ 2 = 6 * Q_off :=
      Real.sq_sqrt (by positivity)
    have hqd_sq : (Real.sqrt Q_diag) ^ 2 = Q_diag := Real.sq_sqrt hQ_diag_nn
    have hqo_sq : (Real.sqrt Q_off) ^ 2 = Q_off := Real.sq_sqrt hQ_off_nn
    have hcross : 2 * Real.sqrt (6 * Q_off) * Real.sqrt Q_diag ≤ (1 / 2 : ℝ) * Q_off + 12 * Q_diag := by
      have hsq : 0 ≤ (Real.sqrt (6 * Q_off) - 2 * Real.sqrt 6 * Real.sqrt Q_diag) ^ 2 := sq_nonneg _
      have hsq_half : 0 ≤ (Real.sqrt (Q_off / 2) - Real.sqrt (12 * Q_diag)) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (Q_off / 2) * Real.sqrt (12 * Q_diag) =
          Real.sqrt (6 * Q_off) * Real.sqrt Q_diag := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; ring
      have ha : (Real.sqrt (Q_off / 2)) ^ 2 = Q_off / 2 := Real.sq_sqrt (by positivity)
      have hb : (Real.sqrt (12 * Q_diag)) ^ 2 = 12 * Q_diag := Real.sq_sqrt (by positivity)
      nlinarith [hsq_half, hprod, ha, hb]
    have hsum : Q_off + 2 * Q_diag = 1 := by linarith [hfrob]
    nlinarith [hs6_sq, hqd_sq, hcross, hsum]
  have hsum_le : S_off + (1 / 2 : ℝ) * S_diag ≤ Real.sqrt (6 * Q_off) + Real.sqrt Q_diag :=
    add_le_add h_off_le h_diag_le
  have htot_nn : 0 ≤ S_off + (1 / 2 : ℝ) * S_diag := by positivity
  have hsqrt_le : Real.sqrt (6 * Q_off) + Real.sqrt Q_diag ≤ Real.sqrt (13 / 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (6 * Q_off) + Real.sqrt Q_diag)]
    exact Real.sqrt_le_sqrt h_comb_sq
  exact hsum_le.trans hsqrt_le

/-! ## 4. Dyadic tree subtree radius and 1D cell-bracketing clearance (`rotation.md` §§2–3) -/

/-- Exact geometric sum for the depth-`j` subtree radius at base ratio `1/8`:
`∑_{r=0}^{j-1} 8^{-(r+1)} = (1 − 8^{-j}) / 7`. -/
theorem subtree_radius_exact (j : ℕ) :
    ∑ r ∈ Finset.range j, (1 / 8 : ℝ) ^ (r + 1) = (1 - (1 / 8 : ℝ) ^ j) / 7 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Every finite dyadic tree has subtree radius strictly less than `1/7`. -/
theorem subtree_radius_lt (j : ℕ) :
    ∑ r ∈ Finset.range j, (1 / 8 : ℝ) ^ (r + 1) < 1 / 7 := by
  rw [subtree_radius_exact]
  have hpos : (0 : ℝ) < (1 / 8 : ℝ) ^ j := by positivity
  linarith

/-- One-coordinate cell bracketing (`rotation.md` §3):
for any two coordinates `x ≤ y` separated by at most one cell width (`y − x ≤ 1`),
there is a unit-cell lattice shift `s ∈ ℝ` such that BOTH `x` and `y` stay at
distance `≥ 1/4` from every cell seam `s + k` (`k ∈ ℤ`), leaving strict clearance
`1/4 − 1/7 = 3/28 > 0` beyond every depth-`j` subtree radius. -/
theorem cell_bracketing_clearance {x y : ℝ} (hxy : x ≤ y) (hδ : y - x ≤ 1) :
    ∃ s : ℝ,
      (∀ k : ℤ, (1 / 4 : ℝ) ≤ |x - (s + k)| ∧ (1 / 4 : ℝ) ≤ |y - (s + k)|) ∧
      ((y - x < 1 / 2 → s + 1 / 4 < x ∧ y < s + 3 / 4) ∧
       (1 / 2 ≤ y - x → s - 1 / 2 ≤ x ∧ x ≤ s - 1 / 4 ∧ s + 1 / 4 ≤ y ∧ y ≤ s + 1 / 2)) ∧
      (∀ j : ℕ, ∑ r ∈ Finset.range j, (1 / 8 : ℝ) ^ (r + 1) + (3 / 28 : ℝ) < 1 / 4) := by
  have hclear : ∀ j : ℕ, ∑ r ∈ Finset.range j, (1 / 8 : ℝ) ^ (r + 1) + (3 / 28 : ℝ) < 1 / 4 := by
    intro j
    linarith [subtree_radius_lt j]
  by_cases hlt : y - x < 1 / 2
  · refine ⟨(x + y) / 2 - 1 / 2, ?_, ⟨?_, ?_⟩, hclear⟩
    · intro k
      have hx_lo : (1 / 4 : ℝ) < x - ((x + y) / 2 - 1 / 2) := by linarith
      have hx_hi : x - ((x + y) / 2 - 1 / 2) ≤ 1 / 2 := by linarith
      have hy_lo : (1 / 2 : ℝ) ≤ y - ((x + y) / 2 - 1 / 2) := by linarith
      have hy_hi : y - ((x + y) / 2 - 1 / 2) < 3 / 4 := by linarith
      rcases le_or_gt k 0 with hk | hk
      · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
        constructor
        · exact le_trans (by linarith) (le_abs_self _)
        · exact le_trans (by linarith) (le_abs_self _)
      · have hk1 : (1 : ℤ) ≤ k := by omega
        have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        constructor
        · exact le_trans (by linarith) (neg_le_abs _)
        · exact le_trans (by linarith) (neg_le_abs _)
    · intro _
      constructor <;> linarith
    · intro hge
      linarith
  · push Not at hlt
    refine ⟨(x + y) / 2, ?_, ⟨?_, ?_⟩, hclear⟩
    · intro k
      have hx_lo : -(1 / 2 : ℝ) ≤ x - (x + y) / 2 := by linarith
      have hx_hi : x - (x + y) / 2 ≤ -(1 / 4 : ℝ) := by linarith
      have hy_lo : (1 / 4 : ℝ) ≤ y - (x + y) / 2 := by linarith
      have hy_hi : y - (x + y) / 2 ≤ 1 / 2 := by linarith
      constructor
      · rcases le_or_gt k (-1) with hk | hk
        · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
          exact le_trans (by linarith) (le_abs_self _)
        · have hk0 : (0 : ℤ) ≤ k := by omega
          have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
          exact le_trans (by linarith) (neg_le_abs _)
      · rcases le_or_gt k 0 with hk | hk
        · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
          exact le_trans (by linarith) (le_abs_self _)
        · have hk1 : (1 : ℤ) ≤ k := by omega
          have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          exact le_trans (by linarith) (neg_le_abs _)
    · intro hlt'
      linarith
    · intro _
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end YMMassGap.RotationShear
