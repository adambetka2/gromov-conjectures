module

public import ym_mass_gap.nonabelian_rigidity.su2_spectral_gap
public import ym_mass_gap.feedback.directions
public import ym_mass_gap.feedback.consequences

/-!
# 4D `SU(2)` Wilson Lattice Mass Gap via Non-Abelian `S³` Otto–Reznikoff Rigidity

Combines the exact uniform-in-`κ` `S³ = SU(2)` single-link spectral gap
`λ₁^{SU(2)}(κ) ≥ max(3, 7/4 + 3κ/4)` and coordinate variance bound
`Var_{p_κ}(⟨u, e⟩) ≤ 1/4` from `su2_spectral_gap.lean` with:

1. **Exact `SU(2)` Plaquette Mixed-Hessian Geometry (`§1`)**:
   - Euler's four-square multiplicative norm identity `euclidSq (SU2.qmul p q) = euclidSq p * euclidSq q`.
   - Exact unit operator norm `‖∇_d ∇_e ((1/2) Tr U_p)‖_op ≤ 1` (`su2_plaquette_mixed_hessian_le`)
     and exact sharpness `= 1` (`su2_plaquette_mixed_hessian_sharp`).
   - Exact chordal isometry of single-link plaquette perturbations
     (`su2_plaquette_chordal_isometry`).
2. **Sharp Uniform-in-Volume `L²` Glauber–Otto–Reznikoff Contraction (`§2`)**:
   - For ANY finite graph `E` and real Hilbert space `H` (`L²(μ)`) with conditional expectations
     `cond e`, gradient `L²` seminorms `gNorm e`, single-site Poincaré constant `ρ > 0`, and
     symmetric interaction matrix `C` with `∑_d C e d ≤ γ < 1`:
     - **Sharp Global Uniform-in-Volume Poincaré Inequality (`glauber_poincare_uniform`)**:
       `‖x - ⟪x, vac⟫ vac‖² ≤ (1 / (ρ (1 - γ))) * ∑_e (gNorm e x)²`
       (sharp at `γ = 0`, completely independent of `|E|` and any finite-volume constant `M`,
       proved purely via damped Glauber iteration `Q_ε = (1 - ε) I + (ε/N) ∑ E_e` as `ε → 0⁺`).
     - **Weighted Exponential `L²` Covariance Decay (`glauber_cov_profile`)**:
       For any superharmonic weight `w ≥ 0` (`∑_f C e f * w f ≤ w e` for `e ∉ B`, `1 ≤ w e` on `B`)
       and any `G` supported on `B`:
       `|⟪F - ⟪F, vac⟫ vac, G - ⟪G, vac⟫ vac⟫| ≤ (1 / √(ρ (1 - γ))) * (∑_e w e * gNorm e F) * ‖G - ⟪G, vac⟫ vac‖`.
3. **4D `SU(2)` Wilson Lattice Specialization & Sharp Threshold Hierarchy (`§3`)**:
   - Symmetry of `wilson4DMatrix` (`wilson4DMatrix_symm`).
   - Non-abelian coupling map `su2Coeff β := β / (2 * Real.sqrt 3)` and
     `Good (su2Coeff β) ↔ 0 < β ∧ β < Real.sqrt 3 / 9`.
   - **4D `SU(2)` Uniform Poincaré Gap (`wilson4D_su2_poincare_uniform`)** for all
     `0 < β < √3 / 9 ≈ 0.19245`, with explicit volume-independent gap `3 * (1 - 3 √3 β) > 0`.
   - **4D `SU(2)` Directional Exponential Covariance Decay (`wilson4D_su2_cov_decay`)** for all
     `0 < β < √3 / 9 ≈ 0.19245`, with decay rate `su2Rate4D β := Feedback.rate (su2Coeff β) > 0`.
   - **Strict Decay-Rate Dominance (`su2Rate4D_gt_feedback_rate`)**:
     `Feedback.rate β < su2Rate4D β` for every `0 < β < 1/18`.
   - **Temporal-Gauge 4D (`√3 / 7 ≈ 0.24744`) & 3D (`√3 / 6`, `√3 / 4`) Thresholds**
     and the exact comparison hierarchy:
     `1/72 < 1/18 < √2/18 < 1/12 < √3/9 < √3/7 < √3/6 < √3/4`,
     with exact `√6` non-abelian advantage over 4D `U(1)` (`(√3/9) / (√2/18) = √6`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Filter Topology
open scoped BigOperators RealInnerProductSpace

namespace YMMassGap.NonabelianRigidity

/-! ## 1. Exact `SU(2) ≅ S³` Plaquette Mixed-Hessian Geometry -/

/-- Squared Euclidean norm on `ℝ⁴` (ambient space of `SU(2) ≅ S³`). -/
def euclidSq (v : Fin 4 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

lemma euclidSq_nonneg (v : Fin 4 → ℝ) : 0 ≤ euclidSq v := by
  unfold euclidSq; positivity

lemma euclidSq_su2 (g : SU2) : euclidSq g.1 = 1 := g.2

/-- Euler's four-square identity: quaternion multiplication is multiplicative on `euclidSq`. -/
theorem qmul_euclidSq (p q : Fin 4 → ℝ) :
    euclidSq (SU2.qmul p q) = euclidSq p * euclidSq q := by
  unfold euclidSq SU2.qmul
  ring

/-- Quaternion conjugation preserves `euclidSq`. -/
theorem qconj_euclidSq (q : Fin 4 → ℝ) :
    euclidSq (SU2.qconj q) = euclidSq q := by
  unfold euclidSq SU2.qconj
  ring

/-- Component `0` is bounded in absolute value by `√(euclidSq v)`. -/
lemma sq_coord0_le_euclidSq (v : Fin 4 → ℝ) : (v 0) ^ 2 ≤ euclidSq v := by
  unfold euclidSq
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

/-- **Exact Plaquette Mixed-Hessian Operator Norm Bound (`≤ 1`)**:
In any Wilson plaquette `P(u, v) = (1/2) Tr(a * u * b * v * c)` on `SU(2) ≅ S³`,
for ANY tangent (or arbitrary) vectors `ξ, η ∈ ℝ⁴` with `‖ξ‖ ≤ 1` and `‖η‖ ≤ 1`,
the mixed second derivative `∂_u^ξ ∂_v^η P = (a * ξ * b * η * c)_0` satisfies `|∂_u^ξ ∂_v^η P| ≤ 1`
uniformly for ALL `a, b, c ∈ SU(2)`. -/
theorem su2_plaquette_mixed_hessian_le (a b c : SU2) {ξ η : Fin 4 → ℝ}
    (hξ : euclidSq ξ ≤ 1) (hη : euclidSq η ≤ 1) :
    |SU2.qmul (SU2.qmul a.1 ξ) (SU2.qmul b.1 (SU2.qmul η c.1)) 0| ≤ 1 := by
  have hsq : (SU2.qmul (SU2.qmul a.1 ξ) (SU2.qmul b.1 (SU2.qmul η c.1)) 0) ^ 2 ≤ 1 := by
    calc (SU2.qmul (SU2.qmul a.1 ξ) (SU2.qmul b.1 (SU2.qmul η c.1)) 0) ^ 2
        ≤ euclidSq (SU2.qmul (SU2.qmul a.1 ξ) (SU2.qmul b.1 (SU2.qmul η c.1))) :=
          sq_coord0_le_euclidSq _
      _ = euclidSq a.1 * euclidSq ξ * (euclidSq b.1 * (euclidSq η * euclidSq c.1)) := by
          simp only [qmul_euclidSq]
      _ = euclidSq ξ * euclidSq η := by
          rw [euclidSq_su2 a, euclidSq_su2 b, euclidSq_su2 c]; ring
      _ ≤ 1 * 1 := mul_le_mul hξ hη (euclidSq_nonneg η) (by norm_num)
      _ = 1 := one_mul 1
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Exact Mixed-Hessian Bound for Inverse-Oriented Link (`v⁻¹`)**:
For `P(u, v) = (1/2) Tr(a * u * b * v⁻¹ * c)`, the mixed derivative with `qconj η`
also satisfies `|∂_u^ξ ∂_v^η P| ≤ 1`. -/
theorem su2_plaquette_mixed_hessian_inv_le (a b c : SU2) {ξ η : Fin 4 → ℝ}
    (hξ : euclidSq ξ ≤ 1) (hη : euclidSq η ≤ 1) :
    |SU2.qmul (SU2.qmul a.1 ξ) (SU2.qmul b.1 (SU2.qmul (SU2.qconj η) c.1)) 0| ≤ 1 :=
  su2_plaquette_mixed_hessian_le a b c hξ (by rwa [qconj_euclidSq])

/-- **Sharpness of the `SU(2)` Mixed-Hessian Operator Norm (`= 1`)**:
The bound `1` is attained by `a = b = c = 1 ∈ SU(2)` and unit tangent vectors
`ξ = η = e₁ ∈ T_1 S³`. -/
theorem su2_plaquette_mixed_hessian_sharp :
    let e₁ : Fin 4 → ℝ := fun i => if i = 1 then 1 else 0
    euclidSq e₁ = 1 ∧
    |SU2.qmul (SU2.qmul (1 : SU2).1 e₁) (SU2.qmul (1 : SU2).1 (SU2.qmul e₁ (1 : SU2).1)) 0| = 1 := by
  refine ⟨by unfold euclidSq; norm_num, ?_⟩
  change |SU2.qmul (SU2.qmul SU2.qone (fun i => if i = 1 then 1 else 0))
    (SU2.qmul SU2.qone (SU2.qmul (fun i => if i = 1 then 1 else 0) SU2.qone)) 0| = 1
  simp [SU2.qmul, SU2.qone]

/-- Linearity of `qmul` in the right argument. -/
lemma qmul_sub_right (p q₁ q₂ : Fin 4 → ℝ) :
    SU2.qmul p (fun i => q₁ i - q₂ i) = fun i => SU2.qmul p q₁ i - SU2.qmul p q₂ i := by
  funext i; fin_cases i <;> simp [SU2.qmul] <;> ring

/-- Linearity of `qmul` in the left argument. -/
lemma qmul_sub_left (p₁ p₂ q : Fin 4 → ℝ) :
    SU2.qmul (fun i => p₁ i - p₂ i) q = fun i => SU2.qmul p₁ q i - SU2.qmul p₂ q i := by
  funext i; fin_cases i <;> simp [SU2.qmul] <;> ring

/-- **Exact Chordal Isometry of Single-Link Plaquette Staple Perturbation**:
Moving one link `f` from `v₁` to `v₂` inside a plaquette `a * u * b * v * c` changes the
quaternion staple multiplying `u` by a vector of Euclidean length EXACTLY equal to `‖v₁ - v₂‖_{ℝ⁴}`. -/
theorem su2_plaquette_chordal_isometry (a b c v₁ v₂ : SU2) :
    euclidSq (fun i =>
      SU2.qmul a.1 (SU2.qmul b.1 (SU2.qmul v₁.1 c.1)) i -
      SU2.qmul a.1 (SU2.qmul b.1 (SU2.qmul v₂.1 c.1)) i) =
    euclidSq (fun i => v₁.1 i - v₂.1 i) := by
  have hrew : (fun i =>
      SU2.qmul a.1 (SU2.qmul b.1 (SU2.qmul v₁.1 c.1)) i -
      SU2.qmul a.1 (SU2.qmul b.1 (SU2.qmul v₂.1 c.1)) i) =
      SU2.qmul a.1 (SU2.qmul b.1 (SU2.qmul (fun i => v₁.1 i - v₂.1 i) c.1)) := by
    rw [qmul_sub_left, qmul_sub_right, qmul_sub_right]
  rw [hrew, qmul_euclidSq, qmul_euclidSq, qmul_euclidSq,
    euclidSq_su2 a, euclidSq_su2 b, euclidSq_su2 c]
  ring

/-! ## 2. Sharp Uniform-in-Volume `L²` Glauber–Otto–Reznikoff Contraction -/

/-- An `L²` Glauber–Otto–Reznikoff system on a finite graph `E` (`N = |E| ≥ 1`) inside a real
Hilbert space `H` (e.g. `L²(μ)` of a lattice Gibbs measure):
- `vac` is the normalized constant state `1` (`‖vac‖ = 1`);
- `cond e` is the conditional expectation onto all variables `≠ e` (self-adjoint idempotent
  fixing `vac`);
- `gNorm e x` is the `L²(μ)` gradient seminorm `‖∇_e x‖₂`;
- `ρ > 0` is the uniform single-site Poincaré constant (`‖x - E_e x‖² ≤ (1/ρ) ‖∇_e x‖₂²`);
- `C e d` is the symmetric non-negative `L²` gradient-influence matrix (`C e e = 0`)
  satisfying `‖∇_d (E_e x)‖₂ ≤ ‖∇_d x‖₂ + C e d * ‖∇_e x‖₂` for `d ≠ e`;
- `finPoincare` is ANY qualitative finite-volume Poincaré bound (with arbitrarily huge
  volume-dependent constant `M`, which completely drops out of the uniform theorem!). -/
structure GlauberL2System (E : Type*) [Fintype E] [DecidableEq E]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  vac : H
  vac_norm : ‖vac‖ = 1
  cond : E → (H →ₗ[ℝ] H)
  cond_vac : ∀ e, cond e vac = vac
  cond_symm : ∀ e x y, ⟪cond e x, y⟫ = ⟪x, cond e y⟫
  cond_idem : ∀ e x, cond e (cond e x) = cond e x
  gNorm : E → H → ℝ
  gNorm_nonneg : ∀ e x, 0 ≤ gNorm e x
  gNorm_add : ∀ e x y, gNorm e (x + y) ≤ gNorm e x + gNorm e y
  gNorm_smul : ∀ e {a : ℝ}, 0 ≤ a → ∀ x, gNorm e (a • x) ≤ a * gNorm e x
  gNorm_sub_vac : ∀ e x (c : ℝ), gNorm e (x - c • vac) = gNorm e x
  ρ : ℝ
  ρ_pos : 0 < ρ
  C : E → E → ℝ
  C_nonneg : ∀ e d, 0 ≤ C e d
  C_diag : ∀ e, C e e = 0
  C_symm : ∀ e d, C e d = C d e
  cond_poincare : ∀ e x, ‖x - cond e x‖ ^ 2 ≤ (1 / ρ) * (gNorm e x) ^ 2
  cond_grad_self : ∀ e x, gNorm e (cond e x) = 0
  cond_grad_other : ∀ e d x, d ≠ e → gNorm d (cond e x) ≤ gNorm d x + C e d * gNorm e x
  finPoincare : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : H, ⟪x, vac⟫ = 0 → ‖x‖ ^ 2 ≤ M * ∑ e : E, (gNorm e x) ^ 2

namespace GlauberL2System

variable {E : Type*} [Fintype E] [DecidableEq E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Centered part `x - ⟪x, vac⟫ vac` (orthogonal projection onto `vac^⊥`). -/
def center (S : GlauberL2System E H) (x : H) : H :=
  x - ⟪x, S.vac⟫ • S.vac

/-- Variance `Var(x) = ‖x - ⟪x, vac⟫ vac‖²`. -/
def var (S : GlauberL2System E H) (x : H) : ℝ :=
  ‖S.center x‖ ^ 2

/-- Covariance `Cov(x, y) = ⟪x - ⟪x, vac⟫ vac, y - ⟪y, vac⟫ vac⟫`. -/
def cov (S : GlauberL2System E H) (x y : H) : ℝ :=
  ⟪S.center x, S.center y⟫

lemma center_orth (S : GlauberL2System E H) (x : H) : ⟪S.center x, S.vac⟫ = 0 := by
  unfold center
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, S.vac_norm]
  ring

lemma gNorm_center (S : GlauberL2System E H) (e : E) (x : H) :
    S.gNorm e (S.center x) = S.gNorm e x :=
  S.gNorm_sub_vac e x ⟪x, S.vac⟫

lemma inner_cond_vac (S : GlauberL2System E H) (e : E) (x : H) :
    ⟪S.cond e x, S.vac⟫ = ⟪x, S.vac⟫ := by
  rw [S.cond_symm, S.cond_vac]

lemma inner_sub_cond_eq_norm_sq (S : GlauberL2System E H) (e : E) (x : H) :
    ⟪x, x - S.cond e x⟫ = ‖x - S.cond e x‖ ^ 2 := by
  have horth : ⟪S.cond e x, x - S.cond e x⟫ = 0 := by
    rw [S.cond_symm, map_sub, S.cond_idem, sub_self, inner_zero_right]
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, horth, sub_zero]

lemma gNorm_sum_le (S : GlauberL2System E H) (d : E) {ι : Type*} (s : Finset ι) (f : ι → H) :
    S.gNorm d (∑ i ∈ s, f i) ≤ ∑ i ∈ s, S.gNorm d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : S.gNorm d (0 : H) ≤ 0 := by
      have h := S.gNorm_smul d (le_refl (0 : ℝ)) (0 : H)
      simpa using h
    simpa using hz
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (S.gNorm_add d _ _).trans (add_le_add le_rfl ih)

omit [DecidableEq E] in
/-- Schur's test in `ℓ²(E)` for a symmetric nonnegative matrix with row sums `≤ γ`. -/
lemma schur_l2_bound {C : E → E → ℝ} {γ : ℝ}
    (hC_nn : ∀ e d, 0 ≤ C e d) (hC_symm : ∀ e d, C e d = C d e)
    (hC_row : ∀ e, ∑ d : E, C e d ≤ γ) (hγ : 0 ≤ γ) (v : E → ℝ) :
    ∑ d : E, (∑ e : E, C e d * v e) ^ 2 ≤ γ ^ 2 * ∑ e : E, (v e) ^ 2 := by
  have hrow : ∀ d : E, (∑ e : E, C e d * v e) ^ 2 ≤
      (∑ e : E, C e d) * (∑ e : E, C e d * (v e) ^ 2) := by
    intro d
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset E)
      (fun e => Real.sqrt (C e d)) (fun e => Real.sqrt (C e d) * v e)
    have h1 : ∀ e : E, Real.sqrt (C e d) * (Real.sqrt (C e d) * v e) = C e d * v e := by
      intro e
      rw [← mul_assoc, Real.mul_self_sqrt (hC_nn e d)]
    have h2 : ∀ e : E, (Real.sqrt (C e d)) ^ 2 = C e d :=
      fun e => Real.sq_sqrt (hC_nn e d)
    have h3 : ∀ e : E, (Real.sqrt (C e d) * v e) ^ 2 = C e d * (v e) ^ 2 := by
      intro e; rw [mul_pow, Real.sq_sqrt (hC_nn e d)]
    simpa only [h1, h2, h3] using hcs
  calc ∑ d : E, (∑ e : E, C e d * v e) ^ 2
      ≤ ∑ d : E, (∑ e : E, C e d) * (∑ e : E, C e d * (v e) ^ 2) :=
        Finset.sum_le_sum fun d _ => hrow d
    _ ≤ ∑ d : E, γ * (∑ e : E, C e d * (v e) ^ 2) := by
        refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right ?_ ?_
        · simpa only [hC_symm _ d] using hC_row d
        · exact Finset.sum_nonneg fun e _ => mul_nonneg (hC_nn e d) (sq_nonneg _)
    _ = γ * ∑ e : E, (∑ d : E, C e d) * (v e) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_mul]
    _ ≤ γ * ∑ e : E, γ * (v e) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) hγ
        exact mul_le_mul_of_nonneg_right (hC_row e) (sq_nonneg _)
    _ = γ ^ 2 * ∑ e : E, (v e) ^ 2 := by
        rw [← Finset.mul_sum]; ring

/-- Damped Glauber operator `Q_ε x = (1 - ε) x + (ε / |E|) ∑_e E_e x`. -/
def dampedGlauber (S : GlauberL2System E H) (ε : ℝ) (x : H) : H :=
  (1 - ε) • x + (ε / (Fintype.card E : ℝ)) • ∑ e : E, S.cond e x

lemma dampedGlauber_orth (S : GlauberL2System E H) (ε : ℝ) {x : H} (hx : ⟪x, S.vac⟫ = 0) :
    ⟪S.dampedGlauber ε x, S.vac⟫ = 0 := by
  unfold dampedGlauber
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, sum_inner, hx]
  have hsum : ∑ e : E, ⟪S.cond e x, S.vac⟫ = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [S.inner_cond_vac, hx]
  rw [hsum]; ring

/-- One-step `ℓ²` gradient contraction of the damped Glauber operator:
`∑_d (gNorm d (Q_ε x))² ≤ (1 - ε(1 - γ)/|E|)² * ∑_d (gNorm d x)²`. -/
lemma dampedGlauber_grad_sq_le [Nonempty E] (S : GlauberL2System E H) {γ ε : ℝ}
    (hγ_nn : 0 ≤ γ) (hC_row : ∀ e, ∑ d : E, S.C e d ≤ γ)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (x : H) :
    ∑ d : E, (S.gNorm d (S.dampedGlauber ε x)) ^ 2 ≤
      (1 - ε * (1 - γ) / (Fintype.card E : ℝ)) ^ 2 * ∑ d : E, (S.gNorm d x) ^ 2 := by
  let N : ℝ := (Fintype.card E : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ge1 : 1 ≤ N := by dsimp only [N]; exact_mod_cast (show 1 ≤ Fintype.card E from Fintype.card_pos)
  let a : ℝ := 1 - ε / N
  let b : ℝ := ε / N
  have ha_nn : 0 ≤ a := by
    dsimp only [a]
    have : ε / N ≤ 1 := (div_le_one hN_pos).mpr (hε_le.trans hN_ge1)
    linarith
  have hb_nn : 0 ≤ b := div_nonneg hε_pos.le hN_pos.le
  -- Pointwise bound: gNorm d (Q_ε x) ≤ a * v d + b * (C^T v) d
  have hpt : ∀ d : E, S.gNorm d (S.dampedGlauber ε x) ≤
      a * S.gNorm d x + b * ∑ e : E, S.C e d * S.gNorm e x := by
    intro d
    unfold dampedGlauber
    have h1 := S.gNorm_add d ((1 - ε) • x) (b • ∑ e : E, S.cond e x)
    have h2 := S.gNorm_smul d (show 0 ≤ 1 - ε by linarith) x
    have h3 := (S.gNorm_smul d hb_nn (∑ e : E, S.cond e x)).trans
      (mul_le_mul_of_nonneg_left (S.gNorm_sum_le d Finset.univ (fun e => S.cond e x)) hb_nn)
    have h4 : ∑ e : E, S.gNorm d (S.cond e x) ≤
        (N - 1) * S.gNorm d x + ∑ e : E, S.C e d * S.gNorm e x := by
      have hterm : ∀ e : E, S.gNorm d (S.cond e x) ≤
          (if e = d then 0 else S.gNorm d x) + S.C e d * S.gNorm e x := by
        intro e
        by_cases hed : e = d
        · subst hed; simp [S.cond_grad_self, S.C_diag]
        · simp only [hed, ↓reduceIte]
          exact S.cond_grad_other e d x (Ne.symm hed)
      calc ∑ e : E, S.gNorm d (S.cond e x)
          ≤ ∑ e : E, ((if e = d then 0 else S.gNorm d x) + S.C e d * S.gNorm e x) :=
            Finset.sum_le_sum fun e _ => hterm e
        _ = (∑ e : E, if e = d then 0 else S.gNorm d x) + ∑ e : E, S.C e d * S.gNorm e x :=
            Finset.sum_add_distrib
        _ = (N - 1) * S.gNorm d x + ∑ e : E, S.C e d * S.gNorm e x := by
            congr 1
            have hsplit : (∑ e : E, if e = d then 0 else S.gNorm d x) + S.gNorm d x =
                ∑ _e : E, S.gNorm d x := by
              have hsing : S.gNorm d x = ∑ e : E, if e = d then S.gNorm d x else 0 := by simp
              conv_lhs => rhs; rw [hsing]
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsplit
            dsimp only [N]; linarith
    have hcomb : (1 - ε) * S.gNorm d x + b * ((N - 1) * S.gNorm d x + ∑ e : E, S.C e d * S.gNorm e x) =
        a * S.gNorm d x + b * ∑ e : E, S.C e d * S.gNorm e x := by
      dsimp only [a, b]; field_simp [hN_pos.ne']; ring
    linarith [h1, h2, h3, mul_le_mul_of_nonneg_left h4 hb_nn]
  -- Square and sum using Minkowski / Cauchy-Schwarz + Schur's test
  let v : E → ℝ := fun e => S.gNorm e x
  let u : E → ℝ := fun d => ∑ e : E, S.C e d * v e
  have hsum_sq : ∑ d : E, (S.gNorm d (S.dampedGlauber ε x)) ^ 2 ≤
      a ^ 2 * ∑ d : E, (v d) ^ 2 + 2 * a * b * ∑ d : E, v d * u d +
      b ^ 2 * ∑ d : E, (u d) ^ 2 := by
    calc ∑ d : E, (S.gNorm d (S.dampedGlauber ε x)) ^ 2
        ≤ ∑ d : E, (a * v d + b * u d) ^ 2 :=
          Finset.sum_le_sum fun d _ =>
            pow_le_pow_left₀ (S.gNorm_nonneg d _) (hpt d) 2
      _ = ∑ d : E, (a ^ 2 * (v d) ^ 2 + 2 * a * b * (v d * u d) + b ^ 2 * (u d) ^ 2) :=
          Finset.sum_congr rfl fun d _ => by ring
      _ = a ^ 2 * ∑ d : E, (v d) ^ 2 + 2 * a * b * ∑ d : E, v d * u d +
          b ^ 2 * ∑ d : E, (u d) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hschur : ∑ d : E, (u d) ^ 2 ≤ γ ^ 2 * ∑ d : E, (v d) ^ 2 :=
    schur_l2_bound S.C_nonneg S.C_symm hC_row hγ_nn v
  have hcross : ∑ d : E, v d * u d ≤ γ * ∑ d : E, (v d) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset E) v u
    have hsq_le : (∑ d : E, v d * u d) ^ 2 ≤ (γ * ∑ d : E, (v d) ^ 2) ^ 2 := by
      have hv_nn : 0 ≤ ∑ d : E, (v d) ^ 2 := Finset.sum_nonneg fun d _ => sq_nonneg _
      calc (∑ d : E, v d * u d) ^ 2
          ≤ (∑ d : E, (v d) ^ 2) * (∑ d : E, (u d) ^ 2) := hcs
        _ ≤ (∑ d : E, (v d) ^ 2) * (γ ^ 2 * ∑ d : E, (v d) ^ 2) :=
            mul_le_mul_of_nonneg_left hschur hv_nn
        _ = (γ * ∑ d : E, (v d) ^ 2) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_le (mul_nonneg hγ_nn (Finset.sum_nonneg fun d _ => sq_nonneg _))
  have hident : a ^ 2 + 2 * a * b * γ + b ^ 2 * γ ^ 2 =
      (1 - ε * (1 - γ) / N) ^ 2 := by
    dsimp only [a, b]; ring
  have h2ab : 0 ≤ 2 * a * b := by positivity
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have hfinal : a ^ 2 * ∑ d : E, (v d) ^ 2 + 2 * a * b * ∑ d : E, v d * u d +
      b ^ 2 * ∑ d : E, (u d) ^ 2 ≤
      (a ^ 2 + 2 * a * b * γ + b ^ 2 * γ ^ 2) * ∑ d : E, (v d) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hcross h2ab, mul_le_mul_of_nonneg_left hschur hb2]
  rw [hident] at hfinal
  exact hsum_sq.trans hfinal

/-- One-step energy dissipation bound for `Q_ε`:
`‖x‖² - ‖Q_ε x‖² ≤ (2 ε / (|E| ρ)) * ∑_e (gNorm e x)²`. -/
lemma dampedGlauber_norm_drop [Nonempty E] (S : GlauberL2System E H) {ε : ℝ}
    (hε_pos : 0 < ε) (x : H) :
    ‖x‖ ^ 2 - ‖S.dampedGlauber ε x‖ ^ 2 ≤
      (2 * ε / ((Fintype.card E : ℝ) * S.ρ)) * ∑ e : E, (S.gNorm e x) ^ 2 := by
  let N : ℝ := (Fintype.card E : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hid : ‖x‖ ^ 2 - ‖S.dampedGlauber ε x‖ ^ 2 =
      2 * ⟪x, x - S.dampedGlauber ε x⟫ - ‖x - S.dampedGlauber ε x‖ ^ 2 := by
    have h1 := norm_sub_sq_real x (S.dampedGlauber ε x)
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  have hle : ‖x‖ ^ 2 - ‖S.dampedGlauber ε x‖ ^ 2 ≤ 2 * ⟪x, x - S.dampedGlauber ε x⟫ := by
    linarith [sq_nonneg ‖x - S.dampedGlauber ε x‖]
  have hdiff : x - S.dampedGlauber ε x = (ε / N) • ∑ e : E, (x - S.cond e x) := by
    unfold dampedGlauber
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, smul_smul, div_mul_cancel₀ ε hN_pos.ne', sub_smul, one_smul]
    abel
  have hinner : ⟪x, x - S.dampedGlauber ε x⟫ = (ε / N) * ∑ e : E, ‖x - S.cond e x‖ ^ 2 := by
    rw [hdiff, real_inner_smul_right, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun e _ => S.inner_sub_cond_eq_norm_sq e x
  have hpoinc : ∑ e : E, ‖x - S.cond e x‖ ^ 2 ≤ (1 / S.ρ) * ∑ e : E, (S.gNorm e x) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => S.cond_poincare e x
  calc ‖x‖ ^ 2 - ‖S.dampedGlauber ε x‖ ^ 2
      ≤ 2 * ⟪x, x - S.dampedGlauber ε x⟫ := hle
    _ = (2 * ε / N) * ∑ e : E, ‖x - S.cond e x‖ ^ 2 := by rw [hinner]; ring
    _ ≤ (2 * ε / N) * ((1 / S.ρ) * ∑ e : E, (S.gNorm e x) ^ 2) :=
        mul_le_mul_of_nonneg_left hpoinc (by positivity)
    _ = (2 * ε / (N * S.ρ)) * ∑ e : E, (S.gNorm e x) ^ 2 := by ring

/-- **Sharp Uniform-in-Volume Global `L²` Poincaré Inequality (Otto–Reznikoff–Glauber)**:
For EVERY finite graph `E`, ANY `0 ≤ γ < 1` dominating `∑_d C e d`, and EVERY observable `x : H`:
$$\operatorname{Var}(x) \le \frac{1}{\rho (1 - \gamma)} \sum_{e \in E} \|\nabla_e x\|_2^2.$$
Sharp at `γ = 0` (exact tensorization of Poincaré) and completely independent of `|E|` and
the finite-volume constant `M`. -/
theorem glauber_poincare_uniform [Nonempty E] (S : GlauberL2System E H) {γ : ℝ}
    (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1) (hC_row : ∀ e, ∑ d : E, S.C e d ≤ γ) (x : H) :
    S.var x ≤ (1 / (S.ρ * (1 - γ))) * ∑ e : E, (S.gNorm e x) ^ 2 := by
  let N : ℝ := (Fintype.card E : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ge1 : 1 ≤ N := by dsimp only [N]; exact_mod_cast (show 1 ≤ Fintype.card E from Fintype.card_pos)
  let x₀ : H := S.center x
  have hx₀_orth : ⟪x₀, S.vac⟫ = 0 := S.center_orth x
  have hg_eq : ∑ e : E, (S.gNorm e x₀) ^ 2 = ∑ e : E, (S.gNorm e x) ^ 2 :=
    Finset.sum_congr rfl fun e _ => by rw [S.gNorm_center]
  -- Step 1: For every ε ∈ (0, 1), get the ε-damped Poincaré bound
  have hstep_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖x₀‖ ^ 2 ≤ (2 / (S.ρ * (1 - γ) * (2 - ε * (1 - γ) / N))) * ∑ e : E, (S.gNorm e x) ^ 2 := by
    intro ε hε_pos hε_lt
    have hε_le : ε ≤ 1 := hε_lt.le
    let r : ℝ := 1 - ε * (1 - γ) / N
    have hδ_pos : 0 < ε * (1 - γ) / N := div_pos (mul_pos hε_pos (by linarith)) hN_pos
    have hδ_lt1 : ε * (1 - γ) / N < 1 := by
      have h2 : ε * (1 - γ) < 1 := by nlinarith
      exact (div_lt_one hN_pos).mpr (lt_of_lt_of_le h2 hN_ge1)
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hr_lt1 : r < 1 := by dsimp only [r]; linarith
    have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
    have hρ_pos : 0 < S.ρ := S.ρ_pos
    -- Inductively track orthogonality and gradient norm along Q_ε^k x₀
    have hiter : ∀ k : ℕ, ⟪(S.dampedGlauber ε)^[k] x₀, S.vac⟫ = 0 ∧
        ∑ e : E, (S.gNorm e ((S.dampedGlauber ε)^[k] x₀)) ^ 2 ≤
          (r ^ 2) ^ k * ∑ e : E, (S.gNorm e x) ^ 2 := by
      intro k
      induction k with
      | zero => exact ⟨hx₀_orth, by simp [hg_eq]⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨S.dampedGlauber_orth ε ih.1, ?_⟩
        calc ∑ e : E, (S.gNorm e (S.dampedGlauber ε ((S.dampedGlauber ε)^[k] x₀))) ^ 2
            ≤ r ^ 2 * ∑ e : E, (S.gNorm e ((S.dampedGlauber ε)^[k] x₀)) ^ 2 :=
              S.dampedGlauber_grad_sq_le hγ_nn hC_row hε_pos hε_le _
          _ ≤ r ^ 2 * ((r ^ 2) ^ k * ∑ e : E, (S.gNorm e x) ^ 2) :=
              mul_le_mul_of_nonneg_left ih.2 (sq_nonneg r)
          _ = (r ^ 2) ^ (k + 1) * ∑ e : E, (S.gNorm e x) ^ 2 := by rw [pow_succ']; ring
    -- Telescope ‖x₀‖² - ‖Q_ε^n x₀‖²
    have htele : ∀ n : ℕ, ‖x₀‖ ^ 2 - ‖(S.dampedGlauber ε)^[n] x₀‖ ^ 2 ≤
        (2 * ε / (N * S.ρ * (1 - r ^ 2))) * ∑ e : E, (S.gNorm e x) ^ 2 := by
      intro n
      have hsum_drop : ‖x₀‖ ^ 2 - ‖(S.dampedGlauber ε)^[n] x₀‖ ^ 2 =
          ∑ k ∈ Finset.range n,
            (‖(S.dampedGlauber ε)^[k] x₀‖ ^ 2 - ‖(S.dampedGlauber ε)^[k + 1] x₀‖ ^ 2) := by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
      rw [hsum_drop]
      have hgeom : ∑ k ∈ Finset.range n, (r ^ 2) ^ k ≤ 1 / (1 - r ^ 2) := by
        rw [geom_sum_eq (by nlinarith : r ^ 2 ≠ 1)]
        have hnum : (r ^ 2) ^ n - 1 ≥ -1 := by linarith [pow_nonneg (sq_nonneg r) n]
        rw [show ((r ^ 2) ^ n - 1) / (r ^ 2 - 1) = (1 - (r ^ 2) ^ n) / (1 - r ^ 2) by
          field_simp [show r ^ 2 - 1 ≠ 0 by nlinarith, h1mr2_pos.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg r) n]) h1mr2_pos.le
      calc ∑ k ∈ Finset.range n,
              (‖(S.dampedGlauber ε)^[k] x₀‖ ^ 2 - ‖(S.dampedGlauber ε)^[k + 1] x₀‖ ^ 2)
          ≤ ∑ k ∈ Finset.range n,
              (2 * ε / (N * S.ρ)) * ((r ^ 2) ^ k * ∑ e : E, (S.gNorm e x) ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Function.iterate_succ_apply']
            exact (S.dampedGlauber_norm_drop hε_pos _).trans
              (mul_le_mul_of_nonneg_left (hiter k).2 (by positivity))
        _ = (2 * ε / (N * S.ρ)) * (∑ k ∈ Finset.range n, (r ^ 2) ^ k) *
              ∑ e : E, (S.gNorm e x) ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
        _ ≤ (2 * ε / (N * S.ρ)) * (1 / (1 - r ^ 2)) * ∑ e : E, (S.gNorm e x) ^ 2 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom (by positivity)) ?_
            exact Finset.sum_nonneg fun e _ => sq_nonneg _
        _ = (2 * ε / (N * S.ρ * (1 - r ^ 2))) * ∑ e : E, (S.gNorm e x) ^ 2 := by
            field_simp [hN_pos.ne', hρ_pos.ne', h1mr2_pos.ne']
    -- Apply finite-volume Poincaré to kill ‖Q_ε^n x₀‖² as n → ∞
    obtain ⟨M, hM_nn, hM⟩ := S.finPoincare
    have hcoeff_eq : 2 * ε / (N * S.ρ * (1 - r ^ 2)) =
        2 / (S.ρ * (1 - γ) * (2 - ε * (1 - γ) / N)) := by
      have h1mr2_eq : 1 - r ^ 2 = (ε * (1 - γ) / N) * (2 - ε * (1 - γ) / N) := by
        dsimp only [r]; ring
      rw [h1mr2_eq]
      have hne1 : N ≠ 0 := hN_pos.ne'
      have hne2 : S.ρ ≠ 0 := S.ρ_pos.ne'
      have hne3 : 1 - γ ≠ 0 := by linarith
      have hne4 : ε ≠ 0 := hε_pos.ne'
      have hne5 : 2 - ε * (1 - γ) / N ≠ 0 := by linarith
      field_simp [hne1, hne2, hne3, hne4, hne5]
    have hbound_n : ∀ n : ℕ, ‖x₀‖ ^ 2 ≤
        (2 / (S.ρ * (1 - γ) * (2 - ε * (1 - γ) / N))) * ∑ e : E, (S.gNorm e x) ^ 2 +
        M * (r ^ 2) ^ n * ∑ e : E, (S.gNorm e x) ^ 2 := by
      intro n
      have htail : ‖(S.dampedGlauber ε)^[n] x₀‖ ^ 2 ≤ M * (r ^ 2) ^ n * ∑ e : E, (S.gNorm e x) ^ 2 := by
        calc ‖(S.dampedGlauber ε)^[n] x₀‖ ^ 2
            ≤ M * ∑ e : E, (S.gNorm e ((S.dampedGlauber ε)^[n] x₀)) ^ 2 :=
              hM _ (hiter n).1
          _ ≤ M * ((r ^ 2) ^ n * ∑ e : E, (S.gNorm e x) ^ 2) :=
              mul_le_mul_of_nonneg_left (hiter n).2 hM_nn
          _ = M * (r ^ 2) ^ n * ∑ e : E, (S.gNorm e x) ^ 2 := by ring
      have ht := htele n
      rw [hcoeff_eq] at ht
      linarith [ht, htail]
    have htend : Tendsto (fun n : ℕ =>
        (2 / (S.ρ * (1 - γ) * (2 - ε * (1 - γ) / N))) * ∑ e : E, (S.gNorm e x) ^ 2 +
        M * (r ^ 2) ^ n * ∑ e : E, (S.gNorm e x) ^ 2)
        atTop (nhds ((2 / (S.ρ * (1 - γ) * (2 - ε * (1 - γ) / N))) * ∑ e : E, (S.gNorm e x) ^ 2)) := by
      have hpow : Tendsto (fun n : ℕ => (r ^ 2) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) (by nlinarith)
      have htail0 : Tendsto (fun n : ℕ => M * (r ^ 2) ^ n * ∑ e : E, (S.gNorm e x) ^ 2)
          atTop (nhds 0) := by
        simpa using (hpow.const_mul M).mul_const (∑ e : E, (S.gNorm e x) ^ 2)
      simpa using tendsto_const_nhds.add htail0
    exact ge_of_tendsto' htend hbound_n
  -- Step 2: Take ε = 1 / (m + 2) → 0⁺!
  have hseq : ∀ m : ℕ, S.var x ≤
      (2 / (S.ρ * (1 - γ) * (2 - (1 / ((m : ℝ) + 2)) * (1 - γ) / N))) *
        ∑ e : E, (S.gNorm e x) ^ 2 := by
    intro m
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hε_pos : 0 < 1 / ((m : ℝ) + 2) := div_pos one_pos hm_pos
    have hε_lt : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one hm_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact hstep_eps (1 / ((m : ℝ) + 2)) hε_pos hε_lt
  have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (nhds 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have hden : Tendsto (fun m : ℕ => S.ρ * (1 - γ) * (2 - (1 / ((m : ℝ) + 2)) * (1 - γ) / N))
      atTop (nhds (S.ρ * (1 - γ) * 2)) := by
    have hinner : Tendsto (fun m : ℕ => 2 - (1 / ((m : ℝ) + 2)) * (1 - γ) / N) atTop (nhds 2) := by
      have h0 : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 2)) * (1 - γ) / N) atTop (nhds 0) := by
        simpa using (hinv.mul_const (1 - γ)).div_const N
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub h0
    exact hinner.const_mul (S.ρ * (1 - γ))
  have hden_ne : S.ρ * (1 - γ) * 2 ≠ 0 := by
    have := S.ρ_pos; positivity
  have hlim : Tendsto (fun m : ℕ =>
      (2 / (S.ρ * (1 - γ) * (2 - (1 / ((m : ℝ) + 2)) * (1 - γ) / N))) *
        ∑ e : E, (S.gNorm e x) ^ 2)
      atTop (nhds ((1 / (S.ρ * (1 - γ))) * ∑ e : E, (S.gNorm e x) ^ 2)) := by
    have hq := ((tendsto_const_nhds (x := (2 : ℝ))).div hden hden_ne).mul_const
      (∑ e : E, (S.gNorm e x) ^ 2)
    have heq : 2 / (S.ρ * (1 - γ) * 2) = 1 / (S.ρ * (1 - γ)) := by
      have h1 : S.ρ ≠ 0 := S.ρ_pos.ne'
      have h2 : 1 - γ ≠ 0 := by linarith
      field_simp [h1, h2]
    rwa [heq] at hq
  exact ge_of_tendsto' hlim hseq

/-- Greedy sweep lemma in `L²(μ)` preserving covariance against `Bset`-supported observables
while contracting `∑_{e ∉ Bset} v e` geometrically and preserving `∑_e w e * v e`. -/
lemma greedy_sweep_l2 (S : GlauberL2System E H) (Bset : Finset E)
    {γ : ℝ} (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1)
    (hC_row : ∀ e, e ∉ Bset → ∑ d : E, S.C e d ≤ γ)
    {w : E → ℝ} (hw : ∀ e, e ∉ Bset → ∑ d : E, S.C e d * w d ≤ w e)
    (F G : H) (hG_dep : ∀ e, e ∉ Bset → S.cond e G = G) :
    ∀ n : ℕ, ∃ (Fn : H) (vn : E → ℝ),
      (∀ e, 0 ≤ vn e) ∧
      (∀ e, S.gNorm e Fn ≤ vn e) ∧
      S.cov Fn G = S.cov F G ∧
      (∑ e : E, w e * vn e ≤ ∑ e : E, w e * S.gNorm e F) ∧
      (∑ e ∈ Finset.univ \ Bset, vn e ≤
        (1 - (1 - γ) / (max (Finset.univ \ Bset).card 1 : ℝ)) ^ n *
          ∑ e ∈ Finset.univ \ Bset, S.gNorm e F) := by
  let rest : Finset E := Finset.univ \ Bset
  let q : ℝ := 1 - (1 - γ) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    have hdiv : (1 - γ) / (max rest.card 1 : ℝ) ≤ 1 - γ := div_le_self (by linarith) h1
    linarith
  intro n
  induction n with
  | zero =>
    exact ⟨F, fun e => S.gNorm e F, fun e => S.gNorm_nonneg e F, fun _ => le_rfl,
      rfl, le_rfl, by simp⟩
  | succ n ih =>
    rcases ih with ⟨Fn, vn, hvn_nn, hgn_le, hcov, hlyap, hrem⟩
    by_cases hne : rest.Nonempty
    · obtain ⟨eStar, heStar_mem, heStar_max⟩ := Finset.exists_max_image rest vn hne
      have heStar_notB : eStar ∉ Bset := (Finset.mem_sdiff.mp heStar_mem).2
      let Fn1 : H := S.cond eStar Fn
      let vn1 : E → ℝ := dobrushinUpdate S.C eStar vn
      refine ⟨Fn1, vn1, ?_, ?_, ?_, ?_, ?_⟩
      · intro e
        dsimp only [vn1, dobrushinUpdate]
        split_ifs
        · exact le_rfl
        · exact add_nonneg (hvn_nn e) (mul_nonneg (S.C_nonneg eStar e) (hvn_nn eStar))
      · intro e
        dsimp only [Fn1, vn1, dobrushinUpdate]
        by_cases he : e = eStar
        · subst he; simp [S.cond_grad_self]
        · simp only [he, ↓reduceIte]
          exact (S.cond_grad_other eStar e Fn he).trans
            (add_le_add (hgn_le e) (mul_le_mul_of_nonneg_left (hgn_le eStar) (S.C_nonneg eStar e)))
      · -- Covariance invariance: ⟪E_{e*} Fn, G⟫ = ⟪Fn, E_{e*} G⟫ = ⟪Fn, G⟫
        rw [← hcov]
        unfold cov center
        have hinnerG : ⟪Fn1, G⟫ = ⟪Fn, G⟫ := by
          dsimp only [Fn1]; rw [S.cond_symm, hG_dep eStar heStar_notB]
        have hinnerV : ⟪Fn1, S.vac⟫ = ⟪Fn, S.vac⟫ := S.inner_cond_vac eStar Fn
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hinnerG, hinnerV]
      · exact (Feedback.update_le (hvn_nn eStar) (S.C_diag eStar)
          (hw eStar heStar_notB)).trans hlyap
      · -- Geometric decay on rest
        have hstep_sum : ∑ e' ∈ rest, vn1 e' ≤ (∑ e' ∈ rest, vn e') - (1 - γ) * vn eStar := by
          have hsub : ∑ e' ∈ rest, vn1 e' - ∑ e' ∈ rest, vn e' =
              vn eStar * (∑ e' ∈ rest, S.C eStar e') - vn eStar := by
            rw [← Finset.sum_sub_distrib]
            have hpt : ∀ e' ∈ rest, vn1 e' - vn e' =
                vn eStar * S.C eStar e' - if e' = eStar then vn eStar else 0 := fun e' _ => by
              dsimp only [vn1, dobrushinUpdate]
              by_cases h : e' = eStar
              · simp [h, S.C_diag eStar]
              · simp [h]; ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq' rest eStar]
            simp only [heStar_mem, ↓reduceIte, ← Finset.mul_sum]
          have hC_rest : ∑ e' ∈ rest, S.C eStar e' ≤ γ :=
            (Finset.sum_le_univ_sum_of_nonneg (S.C_nonneg eStar)).trans
              (hC_row eStar heStar_notB)
          have hmul : vn eStar * (∑ e' ∈ rest, S.C eStar e') ≤ vn eStar * γ :=
            mul_le_mul_of_nonneg_left hC_rest (hvn_nn eStar)
          linarith
        have hcard_pos : 0 < (rest.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
        have hmax_eq : (max rest.card 1 : ℝ) = (rest.card : ℝ) := by
          have h1 : 1 ≤ rest.card := hne.card_pos
          exact_mod_cast max_eq_left h1
        have hsum_le : ∑ e' ∈ rest, vn e' ≤ (rest.card : ℝ) * vn eStar := by
          calc ∑ e' ∈ rest, vn e'
              ≤ ∑ _ ∈ rest, vn eStar := Finset.sum_le_sum fun e' he' => heStar_max e' he'
            _ = (rest.card : ℝ) * vn eStar := by simp
        have hge : (∑ e' ∈ rest, vn e') / (rest.card : ℝ) ≤ vn eStar :=
          (div_le_iff₀ hcard_pos).mpr (by linarith)
        have hcontr : ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := by
          dsimp only [q]
          rw [hmax_eq]
          have h1 : (1 - γ) * ((∑ e' ∈ rest, vn e') / (rest.card : ℝ)) ≤ (1 - γ) * vn eStar :=
            mul_le_mul_of_nonneg_left hge (by linarith)
          calc ∑ e' ∈ rest, vn1 e'
              ≤ (∑ e' ∈ rest, vn e') - (1 - γ) * vn eStar := hstep_sum
            _ ≤ (∑ e' ∈ rest, vn e') - (1 - γ) * ((∑ e' ∈ rest, vn e') / (rest.card : ℝ)) := by
                linarith
            _ = (1 - (1 - γ) / (rest.card : ℝ)) * ∑ e' ∈ rest, vn e' := by ring
        calc ∑ e' ∈ rest, vn1 e'
            ≤ q * ∑ e' ∈ rest, vn e' := hcontr
          _ ≤ q * (q ^ n * ∑ e' ∈ rest, S.gNorm e' F) := mul_le_mul_of_nonneg_left hrem hq_nn
          _ = q ^ (n + 1) * ∑ e' ∈ rest, S.gNorm e' F := by rw [pow_succ']; ring
    · have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨Fn, vn, hvn_nn, hgn_le, hcov, hlyap, ?_⟩
      change ∑ e ∈ rest, vn e ≤ q ^ (n + 1) * ∑ e ∈ rest, S.gNorm e F
      rw [hempty]; simp

omit [DecidableEq E] in
/-- Elementary `ℓ² ≤ ℓ¹` bound for nonnegative reals: `√(∑ v_e²) ≤ ∑ v_e`. -/
lemma sqrt_sum_sq_le_sum {v : E → ℝ} (hv : ∀ e, 0 ≤ v e) :
    Real.sqrt (∑ e : E, (v e) ^ 2) ≤ ∑ e : E, v e := by
  have hsum_nn : 0 ≤ ∑ e : E, v e := Finset.sum_nonneg fun e _ => hv e
  rw [Real.sqrt_le_iff]
  refine ⟨hsum_nn, ?_⟩
  have hle : ∀ e : E, (v e) ^ 2 ≤ v e * ∑ d : E, v d := by
    intro e
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun d _ => hv d) (Finset.mem_univ e)) (hv e)
  calc ∑ e : E, (v e) ^ 2
      ≤ ∑ e : E, v e * ∑ d : E, v d := Finset.sum_le_sum fun e _ => hle e
    _ = (∑ e : E, v e) ^ 2 := by rw [← Finset.sum_mul, sq]

/-- **Weighted Exponential `L²` Covariance Decay Theorem (Otto–Reznikoff Profile)**:
Given any nonnegative superharmonic profile `w` (`∑_d C e d * w d ≤ w e` for `e ∉ B`, `1 ≤ w e`
on `B`), any observable `F`, and any observable `G` supported on `B`:
$$|\operatorname{Cov}(F, G)| \le \frac{1}{\sqrt{\rho (1 - \gamma)}} \left(\sum_{e \in E} w_e \|\nabla_e F\|_2\right) \sqrt{\operatorname{Var}(G)}.$$ -/
theorem glauber_cov_profile [Nonempty E] (S : GlauberL2System E H) (Bset : Finset E)
    {γ : ℝ} (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1) (hC_row : ∀ e, ∑ d : E, S.C e d ≤ γ)
    {w : E → ℝ} (hw : ∀ e, e ∉ Bset → ∑ d : E, S.C e d * w d ≤ w e)
    (hw_nn : ∀ e, 0 ≤ w e) (hw_ge1 : ∀ e ∈ Bset, 1 ≤ w e)
    (F G : H) (hG_dep : ∀ e, e ∉ Bset → S.cond e G = G) :
    |S.cov F G| ≤
      (1 / Real.sqrt (S.ρ * (1 - γ))) * (∑ e : E, w e * S.gNorm e F) * ‖S.center G‖ := by
  let rest : Finset E := Finset.univ \ Bset
  let q : ℝ := 1 - (1 - γ) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    linarith [div_le_self (show 0 ≤ 1 - γ by linarith) h1]
  have hq_lt : q < 1 := by
    dsimp only [q]
    have hpos : 0 < (max rest.card 1 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
    have hdiv : 0 < (1 - γ) / (max rest.card 1 : ℝ) := div_pos (by linarith) hpos
    linarith
  have hρg_pos : 0 < S.ρ * (1 - γ) := mul_pos S.ρ_pos (by linarith)
  have hstep : ∀ n : ℕ, |S.cov F G| ≤
      (1 / Real.sqrt (S.ρ * (1 - γ))) *
        ((∑ e : E, w e * S.gNorm e F) + q ^ n * ∑ e ∈ rest, S.gNorm e F) * ‖S.center G‖ := by
    intro n
    obtain ⟨Fn, vn, hvn_nn, hgn_le, hcov, hlyap, hrem⟩ :=
      S.greedy_sweep_l2 Bset hγ_nn hγ_lt (fun e _ => hC_row e) hw F G hG_dep n
    rw [← hcov]
    -- Cauchy-Schwarz in H
    have hcs : |S.cov Fn G| ≤ ‖S.center Fn‖ * ‖S.center G‖ := abs_real_inner_le_norm _ _
    -- Global uniform Poincaré on Fn
    have hpoinc : ‖S.center Fn‖ ^ 2 ≤ (1 / (S.ρ * (1 - γ))) * ∑ e : E, (vn e) ^ 2 := by
      calc ‖S.center Fn‖ ^ 2
          ≤ (1 / (S.ρ * (1 - γ))) * ∑ e : E, (S.gNorm e Fn) ^ 2 :=
            S.glauber_poincare_uniform hγ_nn hγ_lt hC_row Fn
        _ ≤ (1 / (S.ρ * (1 - γ))) * ∑ e : E, (vn e) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ =>
              pow_le_pow_left₀ (S.gNorm_nonneg e Fn) (hgn_le e) 2) (by positivity)
    have hnormFn : ‖S.center Fn‖ ≤
        (1 / Real.sqrt (S.ρ * (1 - γ))) * ∑ e : E, vn e := by
      have hsq : ‖S.center Fn‖ ≤ Real.sqrt ((1 / (S.ρ * (1 - γ))) * ∑ e : E, (vn e) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg (S.center Fn))]
        exact Real.sqrt_le_sqrt hpoinc
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_one] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_left (sqrt_sum_sq_le_sum hvn_nn) (by positivity))
    -- Split ∑ vn = ∑_{Bset} vn + ∑_{rest} vn
    have hsplit : ∑ e : E, vn e = (∑ e ∈ Bset, vn e) + ∑ e ∈ rest, vn e := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      have hu : Bset ∪ rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Bset)
      rw [hu]
    have hB_le : ∑ e ∈ Bset, vn e ≤ ∑ e : E, w e * S.gNorm e F := by
      calc ∑ e ∈ Bset, vn e
          ≤ ∑ e ∈ Bset, w e * vn e := Finset.sum_le_sum fun e he =>
            le_mul_of_one_le_left (hvn_nn e) (hw_ge1 e he)
        _ ≤ ∑ e : E, w e * vn e :=
            Finset.sum_le_univ_sum_of_nonneg fun e => mul_nonneg (hw_nn e) (hvn_nn e)
        _ ≤ ∑ e : E, w e * S.gNorm e F := hlyap
    have hsum_vn : ∑ e : E, vn e ≤
        (∑ e : E, w e * S.gNorm e F) + q ^ n * ∑ e ∈ rest, S.gNorm e F := by
      linarith [hsplit, hB_le, hrem]
    calc |S.cov Fn G|
        ≤ ‖S.center Fn‖ * ‖S.center G‖ := hcs
      _ ≤ ((1 / Real.sqrt (S.ρ * (1 - γ))) * ∑ e : E, vn e) * ‖S.center G‖ :=
          mul_le_mul_of_nonneg_right hnormFn (norm_nonneg _)
      _ ≤ ((1 / Real.sqrt (S.ρ * (1 - γ))) *
            ((∑ e : E, w e * S.gNorm e F) + q ^ n * ∑ e ∈ rest, S.gNorm e F)) * ‖S.center G‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_vn (by positivity))
            (norm_nonneg _)
  have htend : Tendsto (fun n : ℕ =>
      (1 / Real.sqrt (S.ρ * (1 - γ))) *
        ((∑ e : E, w e * S.gNorm e F) + q ^ n * ∑ e ∈ rest, S.gNorm e F) * ‖S.center G‖)
      atTop (nhds ((1 / Real.sqrt (S.ρ * (1 - γ))) * (∑ e : E, w e * S.gNorm e F) * ‖S.center G‖)) := by
    have hq0 : Tendsto (fun n : ℕ => q ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
    have h1 : Tendsto (fun n : ℕ => (∑ e : E, w e * S.gNorm e F) + q ^ n * ∑ e ∈ rest, S.gNorm e F)
        atTop (nhds (∑ e : E, w e * S.gNorm e F)) := by
      simpa using tendsto_const_nhds.add (hq0.mul_const (∑ e ∈ rest, S.gNorm e F))
    exact (h1.const_mul (1 / Real.sqrt (S.ρ * (1 - γ)))).mul_const ‖S.center G‖
  exact ge_of_tendsto' htend hstep

end GlauberL2System

/-! ## 3. 4D `SU(2)` Wilson Lattice Specialization & Sharp Threshold Hierarchy -/

/-- Symmetry of the 4D Wilson link-plaquette incidence matrix `wilson4DMatrix`. -/
theorem wilson4DMatrix_symm {L T : ℕ} [NeZero L] [NeZero T] (a : ℝ) (e e' : Link4 L T) :
    wilson4DMatrix a e e' = wilson4DMatrix a e' e := by
  unfold wilson4DMatrix
  by_cases h : e' = e
  · subst h; simp
  · have h' : e ≠ e' := Ne.symm h
    simp only [h, h', ↓reduceIte]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    congr 1
    ext qp
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have hm := mem_plaqLinks4_of_mem_incidentPlaqs4 h1
      exact ⟨mem_incidentPlaqs4_of_mem_plaqLinks4 hm.2 h2, hm.1⟩
    · rintro ⟨h1, h2⟩
      have hm := mem_plaqLinks4_of_mem_incidentPlaqs4 h1
      exact ⟨mem_incidentPlaqs4_of_mem_plaqLinks4 hm.2 h2, hm.1⟩

/-- The exact non-abelian `S³` per-plaquette `L²` Otto–Reznikoff influence coefficient:
`c_SU2(β) = β * (1 / (2√3))` (from `λ₁^{SU(2)}(κ) ≥ 3`, `Var_{p_κ}(⟨u, e⟩) ≤ 1/4`, and
mixed-Hessian norm `= 1`). -/
def su2Coeff (β : ℝ) : ℝ := β / (2 * Real.sqrt 3)

/-- Exact 4D `SU(2)` directional exponential decay rate `rate (β / (2√3))`. -/
def su2Rate4D (β : ℝ) : ℝ := Feedback.rate (su2Coeff β)

/-- Exact 4D `SU(2)` uniform-in-volume Poincaré spectral gap `3 (1 - 3 √3 β)`. -/
def su2PoincareGap4D (β : ℝ) : ℝ := 3 * (1 - 3 * Real.sqrt 3 * β)

/-- Exact equivalence: `su2Coeff β` lies in `Feedback.Good` (`(0, 1/18)`) if and only if
`0 < β < √3 / 9 ≈ 0.19245`. -/
theorem su2Coeff_good_iff (β : ℝ) :
    Feedback.Good (su2Coeff β) ↔ 0 < β ∧ β < Real.sqrt 3 / 9 := by
  unfold Feedback.Good su2Coeff
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(div_pos_iff_of_pos_right (by positivity)).mp h1, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at h2
    nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨div_pos h1 (by positivity), ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- The 4D `SU(2)` non-abelian Otto–Reznikoff contraction factor `18 * su2Coeff β = 3 √3 β`. -/
lemma su2Coeff_load_eq (β : ℝ) : 18 * su2Coeff β = 3 * Real.sqrt 3 * β := by
  unfold su2Coeff
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  linear_combination -6 * β * hsq

lemma su2Coeff_load_lt_one {β : ℝ} (hβ : β < Real.sqrt 3 / 9) :
    3 * Real.sqrt 3 * β < 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

lemma su2PoincareGap4D_pos {β : ℝ} (hβ : β < Real.sqrt 3 / 9) :
    0 < su2PoincareGap4D β := by
  unfold su2PoincareGap4D
  linarith [su2Coeff_load_lt_one hβ]

lemma su2Rate4D_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.sqrt 3 / 9) :
    0 < su2Rate4D β :=
  Feedback.gap_pos ((su2Coeff_good_iff β).mpr ⟨hβ0, hβ1⟩).pos

/-- Direct link to Pillar 2 (`su2_spectral_gap.lean`): for every staple magnitude `κ ≥ 0`
and any unit direction `w ∈ S³` satisfying the proved `S³` Poincaré inequality
`su2GapLower κ * Var(⟨u, w⟩) ≤ 1 - Var(⟨u, w⟩) - (E[⟨u, w⟩])²`,
the `S³` interaction ratio `√(Var / λ₁)` is bounded by `1 / (2√3)`, so multiplying by `β`
gives `β * √(Var / λ₁) ≤ su2Coeff β`. -/
theorem su2_single_link_influence_le_su2Coeff {β κ varH meanH : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ)
    (hpoin : SU2SpectralGap.su2GapLower κ * varH ≤ 1 - varH - meanH ^ 2) :
    β * Real.sqrt (varH / SU2SpectralGap.su2GapLower κ) ≤ su2Coeff β := by
  have h := (SU2SpectralGap.su2_interaction_ratio_le hκ hpoin).1
  calc β * Real.sqrt (varH / SU2SpectralGap.su2GapLower κ)
      ≤ β * (1 / (2 * Real.sqrt 3)) := mul_le_mul_of_nonneg_left h hβ
    _ = su2Coeff β := by unfold su2Coeff; ring

/-- **4D `SU(2)` Wilson Lattice Uniform-in-Volume Poincaré Gap (`0 < β < √3 / 9 ≈ 0.19245`)**:
Any 4D `SU(2)` Wilson `L²` Glauber system whose single-site Poincaré constant is `ρ = 3`
(proved in `su2_spectral_gap.lean` for ALL `κ ≥ 0`) and whose per-plaquette `L²` interaction
matrix is `wilson4DMatrix (su2Coeff β / 4)` (from `su2_interaction_ratio_le` and
`su2_plaquette_mixed_hessian_le`) has a UNIFORM-IN-VOLUME spectral gap
`su2PoincareGap4D β = 3 (1 - 3 √3 β) > 0` for all `0 < β < √3 / 9`, completely independent
of `L` and `T`. -/
theorem wilson4D_su2_poincare_uniform {L T : ℕ} [NeZero L] [NeZero T]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.sqrt 3 / 9)
    (S : GlauberL2System (Link4 L T) H)
    (hρ : S.ρ = 3)
    (hC : ∀ e f, S.C e f = wilson4DMatrix (su2Coeff β / 4) e f)
    (x : H) :
    S.var x ≤ (1 / su2PoincareGap4D β) * ∑ e : Link4 L T, (S.gNorm e x) ^ 2 := by
  have hgood := (su2Coeff_good_iff β).mpr ⟨hβ0, hβ1⟩
  have hrow : ∀ e : Link4 L T, ∑ f : Link4 L T, S.C e f ≤ 3 * Real.sqrt 3 * β := by
    intro e
    simp_rw [hC e]
    refine (wilson4DMatrix_row_sum_le (show 0 ≤ su2Coeff β / 4 by linarith [hgood.1]) e).trans ?_
    rw [show 72 * (su2Coeff β / 4) = 18 * su2Coeff β by ring, su2Coeff_load_eq]
  have hγ_nn : 0 ≤ 3 * Real.sqrt 3 * β := by positivity
  have hγ_lt : 3 * Real.sqrt 3 * β < 1 := su2Coeff_load_lt_one hβ1
  have h := S.glauber_poincare_uniform hγ_nn hγ_lt hrow x
  rwa [hρ] at h

/-- **4D `SU(2)` Wilson Lattice Directional Exponential Decay (`0 < β < √3 / 9 ≈ 0.19245`)**:
For every finite 4D torus `L × L × L × T`, every `0 < β < √3 / 9`, and any `F` with `L²` gradient
supported within time distance `≤ R` and `G` supported at time distance `≥ k`,
$$|\operatorname{Cov}(F, G)| \le \frac{\operatorname{cap}(\beta / (2\sqrt{3}), R)}{\sqrt{3 (1 - 3\sqrt{3}\beta)}} \left(\sum_{e \in A} \|\nabla_e F\|_2\right) \sqrt{\operatorname{Var}(G)} \cdot \exp\bigl(-\operatorname{su2Rate4D}(\beta) \cdot k\bigr)$$
with strictly positive decay rate `su2Rate4D β > 0`, extending the repo's `1/18` finite-volume
threshold by `2√3 ≈ 3.464×` and the `1/72` infinite-volume threshold by `8√3 ≈ 13.86×`! -/
theorem wilson4D_su2_cov_decay {L T : ℕ} [NeZero L] [NeZero T]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.sqrt 3 / 9)
    (S : GlauberL2System (Link4 L T) H)
    (hρ : S.ρ = 3)
    (hC : ∀ e f, S.C e f = wilson4DMatrix (su2Coeff β / 4) e f)
    (A B : Finset (Link4 L T)) {R k : ℕ}
    (ha : ∀ e ∈ A, Feedback.dist e.1.2.2.2 ≤ R)
    (hd : ∀ e ∈ B, k ≤ Feedback.dist e.1.2.2.2)
    (F G : H)
    (hF_supp : ∀ e, e ∉ A → S.gNorm e F = 0)
    (hG_dep : ∀ e, e ∉ B → S.cond e G = G) :
    |S.cov F G| ≤
      (Feedback.cap (su2Coeff β) R / Real.sqrt (su2PoincareGap4D β)) *
        (∑ e ∈ A, S.gNorm e F) * ‖S.center G‖ * Real.exp (-(su2Rate4D β) * (k : ℝ)) := by
  have hgood : Feedback.Good (su2Coeff β) := (su2Coeff_good_iff β).mpr ⟨hβ0, hβ1⟩
  have hrow : ∀ e : Link4 L T, ∑ f : Link4 L T, S.C e f ≤ 3 * Real.sqrt 3 * β := by
    intro e
    simp_rw [hC e]
    refine (wilson4DMatrix_row_sum_le (show 0 ≤ su2Coeff β / 4 by linarith [hgood.1]) e).trans ?_
    rw [show 72 * (su2Coeff β / 4) = 18 * su2Coeff β by ring, su2Coeff_load_eq]
  have hγ_nn : 0 ≤ 3 * Real.sqrt 3 * β := by positivity
  have hγ_lt : 3 * Real.sqrt 3 * β < 1 := su2Coeff_load_lt_one hβ1
  let w : Link4 L T → ℝ := fun e => Feedback.weight (su2Coeff β) e * Real.exp (-(su2Rate4D β) * (k : ℝ))
  have hw : ∀ e : Link4 L T, e ∉ B → ∑ f : Link4 L T, S.C e f * w f ≤ w e := by
    intro e _
    simp_rw [hC e]
    dsimp only [w]
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (Feedback.harmonic hgood e) (Real.exp_pos _).le
  have hw_nn : ∀ e, 0 ≤ w e :=
    fun e => mul_nonneg (Feedback.weight_pos hgood e).le (Real.exp_pos _).le
  have hw_ge1 : ∀ e ∈ B, 1 ≤ w e := by
    intro e he
    dsimp only [w, su2Rate4D]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Feedback.lower hgood e) (Real.exp_pos _).le)
    rw [← Real.exp_add]
    apply Real.one_le_exp
    have hu : (k : ℝ) ≤ Feedback.dist e.1.2.2.2 := by exact_mod_cast hd e he
    have hl : 0 < Feedback.rate (su2Coeff β) := Feedback.gap_pos hgood.pos
    nlinarith
  have hcov := S.glauber_cov_profile B hγ_nn hγ_lt hrow hw hw_nn hw_ge1 F G hG_dep
  rw [hρ] at hcov
  change |S.cov F G| ≤ (1 / Real.sqrt (su2PoincareGap4D β)) *
    (∑ e : Link4 L T, w e * S.gNorm e F) * ‖S.center G‖ at hcov
  have hsum : ∑ e : Link4 L T, w e * S.gNorm e F ≤
      (Feedback.cap (su2Coeff β) R * Real.exp (-(su2Rate4D β) * (k : ℝ))) *
        ∑ e ∈ A, S.gNorm e F := by
    rw [← Finset.sum_subset (Finset.subset_univ A), Finset.mul_sum]
    · refine Finset.sum_le_sum fun e he => ?_
      dsimp only [w]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Feedback.upper hgood (ha e he)) (Real.exp_pos _).le)
        (S.gNorm_nonneg e F)
    · intro e _ heA; simp [hF_supp e heA]
  have h1 : (1 / Real.sqrt (su2PoincareGap4D β)) * (∑ e : Link4 L T, w e * S.gNorm e F) *
      ‖S.center G‖ ≤
      (1 / Real.sqrt (su2PoincareGap4D β)) *
        ((Feedback.cap (su2Coeff β) R * Real.exp (-(su2Rate4D β) * (k : ℝ))) *
          ∑ e ∈ A, S.gNorm e F) * ‖S.center G‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum (by positivity)) (norm_nonneg _)
  exact hcov.trans (h1.trans (le_of_eq (by ring)))

/-! ### 3b. Strict Rate Dominance Over Previous `Feedback.rate β` & Exact Threshold Hierarchy -/

/-- `Feedback.stiffness` is strictly decreasing on `(0, 1/18)`. -/
lemma stiffness_strictAnti {b₁ b₂ : ℝ} (h₁ : Feedback.Good b₁) (h₂ : Feedback.Good b₂)
    (hlt : b₁ < b₂) :
    Feedback.stiffness b₂ < Feedback.stiffness b₁ := by
  unfold Feedback.stiffness
  obtain ⟨hb1, hu1⟩ := h₁
  obtain ⟨hb2, hu2⟩ := h₂
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hexp : (1 - 18 * b₁) * (1 - 2 * b₁) * (b₂ * (1 + 6 * b₂)) -
      (1 - 18 * b₂) * (1 - 2 * b₂) * (b₁ * (1 + 6 * b₁)) =
      (b₂ - b₁) * (1 + 6 * (b₁ + b₂) - 156 * b₁ * b₂) := by ring
  have hbb : b₁ * b₂ < 1 / 324 := by nlinarith
  have hinner : 0 < 1 + 6 * (b₁ + b₂) - 156 * b₁ * b₂ := by nlinarith
  have hpos : 0 < (b₂ - b₁) * (1 + 6 * (b₁ + b₂) - 156 * b₁ * b₂) :=
    mul_pos (by linarith) hinner
  linarith

/-- `Feedback.gap` is strictly increasing on `(0, ∞)`. -/
lemma gap_strictMono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hlt : r₁ < r₂) :
    Feedback.gap r₁ < Feedback.gap r₂ := by
  unfold Feedback.gap
  have hsq : Real.sqrt (r₁ * (r₁ + 4)) < Real.sqrt (r₂ * (r₂ + 4)) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  exact Real.log_lt_log (by positivity) (by linarith)

/-- **Strict Decay-Rate Dominance**:
Throughout the entire previous finite-volume regime `0 < β < 1/18`, our non-abelian `S³` decay
rate `su2Rate4D β = rate (β / (2√3))` is STRICTLY LARGER than `Feedback.rate β`. -/
theorem su2Rate4D_gt_feedback_rate {β : ℝ} (hβ : Feedback.Good β) :
    Feedback.rate β < su2Rate4D β := by
  have hs : 1 < 2 * Real.sqrt 3 := by
    have h1 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hlt : su2Coeff β < β := by
    unfold su2Coeff
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hβ.1]
  have hgood_su2 : Feedback.Good (su2Coeff β) :=
    ⟨div_pos hβ.1 (by positivity), hlt.trans hβ.2⟩
  exact gap_strictMono hβ.pos (stiffness_strictAnti hgood_su2 hβ hlt)

/-- **Temporal-Gauge 4D `SU(2)` Threshold (`14` neighbors ⇒ `β < √3 / 7 ≈ 0.24744`)**:
In temporal gauge (`U_t = 1`), each spatial link has `14` interacting neighbors (`4` spatial
plaquettes × `3` + `2` temporal plaquettes × `1`), giving uniform contraction for all
`0 < β < √3 / 7` (`17.8×` larger than `1/72`, `4.45×` larger than `1/18`, `2.97×` larger than
Shen–Zhu–Zhu's `1/12`!). -/
theorem temporal_gauge_4d_su2_contraction {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.sqrt 3 / 7) :
    0 < 14 * su2Coeff β ∧ 14 * su2Coeff β < 1 := by
  unfold su2Coeff
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by positivity, ?_⟩
  rw [show 14 * (β / (2 * Real.sqrt 3)) = 7 * β / Real.sqrt 3 by ring, div_lt_one hs]
  nlinarith

/-- **3D `SU(2)` Thresholds**: `12` neighbors (full 3D ⇒ `β < √3 / 6 ≈ 0.28868`) and
`8` neighbors (temporal-gauge 3D ⇒ `β < √3 / 4 ≈ 0.43301`). -/
theorem su2_3d_contraction_thresholds {β : ℝ} :
    (β < Real.sqrt 3 / 6 → 12 * su2Coeff β < 1) ∧
    (β < Real.sqrt 3 / 4 → 8 * su2Coeff β < 1) := by
  unfold su2Coeff
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    rw [show 12 * (β / (2 * Real.sqrt 3)) = 6 * β / Real.sqrt 3 by ring, div_lt_one hs]
    nlinarith
  · intro h
    rw [show 8 * (β / (2 * Real.sqrt 3)) = 4 * β / Real.sqrt 3 by ring, div_lt_one hs]
    nlinarith

/-- **Exact Quantitative Threshold Hierarchy & Non-Abelian `√6` Separation**:
1. `1/72 < 1/18 < √2/18 < 1/12 < 19/100 < √3/9 < 247/1000 < √3/7 < √3/6 < √3/4`.
2. Exact non-abelian advantage over 4D `U(1)` Otto–Reznikoff (`β_c^{U(1), OR} = √2 / 18`):
   `(√3 / 9) / (√2 / 18) = √6 ≈ 2.4495`.
3. Exact advantage over `Feedback.finite` (`1/18`): `(√3 / 9) / (1 / 18) = 2 √3 ≈ 3.4641`.
4. Exact advantage over Shen–Zhu–Zhu pointwise Bakry–Émery (`1/12`):
   `(√3 / 9) / (1 / 12) = 4 √3 / 3 ≈ 2.3094`. -/
theorem su2_threshold_hierarchy :
    (1 / 72 : ℝ) < 1 / 18 ∧
    (1 / 18 : ℝ) < Real.sqrt 2 / 18 ∧
    Real.sqrt 2 / 18 < 1 / 12 ∧
    (1 / 12 : ℝ) < 19 / 100 ∧
    (19 / 100 : ℝ) < Real.sqrt 3 / 9 ∧
    Real.sqrt 3 / 9 < 247 / 1000 ∧
    (247 / 1000 : ℝ) < Real.sqrt 3 / 7 ∧
    Real.sqrt 3 / 7 < Real.sqrt 3 / 6 ∧
    Real.sqrt 3 / 6 < Real.sqrt 3 / 4 ∧
    (Real.sqrt 3 / 9) / (Real.sqrt 2 / 18) = Real.sqrt 6 ∧
    (Real.sqrt 3 / 9) / (1 / 18 : ℝ) = 2 * Real.sqrt 3 ∧
    (Real.sqrt 3 / 9) / (1 / 12 : ℝ) = 4 * Real.sqrt 3 / 3 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1_lt_s2 : (1 : ℝ) < Real.sqrt 2 := by nlinarith
  have hs2_lt_32 : Real.sqrt 2 < 3 / 2 := by nlinarith
  have hs3_gt : (171 / 100 : ℝ) < Real.sqrt 3 := by nlinarith
  have hs3_gt2 : (1729 / 1000 : ℝ) < Real.sqrt 3 := by nlinarith
  have hs3_lt : Real.sqrt 3 < 2223 / 1000 := by nlinarith
  refine ⟨by norm_num, by linarith, by linarith, by norm_num, by linarith, by linarith,
    by linarith, ?_, ?_, ?_, by ring, by ring⟩
  · exact div_lt_div_of_pos_left hs3 (by norm_num) (by norm_num)
  · exact div_lt_div_of_pos_left hs3 (by norm_num) (by norm_num)
  · have h6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [h6]
    field_simp [hs2.ne']
    nlinarith

end YMMassGap.NonabelianRigidity
