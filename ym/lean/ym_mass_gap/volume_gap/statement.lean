module

public import ym_mass_gap.quantum.osreconstruction
public import ym_mass_gap.continuum_target.spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Target Statements: Finite-Volume Uniform Mass Gap in Physical Units

States the historical finite-volume milestone of Jaffe and Witten (pp. 6–7 and 12) independently
of any particular sufficient thermal test:

1. **Stronger approximant estimate (`TransferGap`)**: for a positive self-adjoint transfer
   operator `T` on a physical Hilbert space `H` with simple top eigenvalue `λ₀ > 0` and normalized
   vacuum `Ω`,
   `‖(T / λ₀)|_{Ω⊥}‖ = 0 ∨ a_time * m ≤ -Real.log ‖(T / λ₀)|_{Ω⊥}‖`,
   handling a zero restriction separately (e.g. rank-one transfer at `β = 0`), together with exact
   equivalences to quadratic contraction and `YMMassGap.HasTransferGap`.
2. **Post-regulator finite-volume Hamiltonian milestone (`VolumeUniformMilestone`)**: after removal
   of the regulator at fixed physical spatial torus side `L`, a single `m > 0` bounds `H_L - E₀(L)`
   below on `Ω_L⊥` for all `L ≥ L₀`. Separate explicit predicates are given for a single box size
   (`SingleBoxGap`), a single invariant flux sector (`SelectedSectorGap`), and a cofinal subsequence
   (`SubsequenceVolumeGap`).
3. **Passage to the limiting theory**: explicit two-stage order of limits — regulator removal
   `a → 0` at fixed physical side `L` first (`regulator_limit_preserves_transfer_gap`), followed by
   large-volume limit `L → ∞` (`large_volume_limit_preserves_gap`), and passage to
   `ContinuumTarget.Sector.OpenGap` (`continuum_sector_gap_of_uniform_volume_decay`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace

namespace YMMassGap.VolumeGap

/-! ### 1. Vacuum Orthogonal Complement and Normalized Transfer Restriction -/

section TransferOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The closed orthogonal complement `Ω⊥` of the vacuum ray `ℝ · Ω`. -/
abbrev vacOrth (Ω : H) : Submodule ℝ H :=
  (Submodule.span ℝ ({Ω} : Set H))ᗮ

lemma mem_vacOrth_iff (Ω ψ : H) : ψ ∈ vacOrth Ω ↔ inner ℝ ψ Ω = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    rw [real_inner_comm]
    exact h Ω (Submodule.subset_span (Set.mem_singleton Ω))
  · intro h u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [real_inner_smul_left, real_inner_comm, h, mul_zero]

lemma vacOrth_invariant {T : H →L[ℝ] H} {Ω : H} {lam₀ : ℝ}
    (hΩ : T Ω = lam₀ • Ω) (hsymm : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y))
    {ψ : H} (hψ : ψ ∈ vacOrth Ω) :
    T ψ ∈ vacOrth Ω := by
  rw [mem_vacOrth_iff] at hψ ⊢
  rw [hsymm, hΩ, real_inner_smul_right, hψ, mul_zero]

/-- The normalized transfer operator `(T / lam₀)|_{Ω⊥}` restricted to the vacuum orthogonal
complement `Ω⊥`. -/
def normalizedRestriction (T : H →L[ℝ] H) (Ω : H) (lam₀ : ℝ)
    (hΩ : T Ω = lam₀ • Ω) (hsymm : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y)) :
    vacOrth Ω →L[ℝ] vacOrth Ω :=
  let S : H →L[ℝ] H := lam₀⁻¹ • T
  have hinv : ∀ ψ ∈ vacOrth Ω, S ψ ∈ vacOrth Ω := fun ψ hψ => by
    have hT : T ψ ∈ vacOrth Ω := vacOrth_invariant hΩ hsymm hψ
    exact (vacOrth Ω).smul_mem lam₀⁻¹ hT
  (S.comp (vacOrth Ω).subtypeL).codRestrict (vacOrth Ω) (fun x => hinv x.1 x.2)

@[simp]
lemma normalizedRestriction_apply (T : H →L[ℝ] H) (Ω : H) (lam₀ : ℝ)
    (hΩ : T Ω = lam₀ • Ω) (hsymm : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y))
    (ψ : vacOrth Ω) :
    ((normalizedRestriction T Ω lam₀ hΩ hsymm ψ : vacOrth Ω) : H) = lam₀⁻¹ • T ψ.1 :=
  rfl

lemma normalizedRestriction_symm (T : H →L[ℝ] H) (Ω : H) (lam₀ : ℝ)
    (hΩ : T Ω = lam₀ • Ω) (hsymm : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y))
    (x y : vacOrth Ω) :
    inner ℝ (normalizedRestriction T Ω lam₀ hΩ hsymm x) y =
      inner ℝ x (normalizedRestriction T Ω lam₀ hΩ hsymm y) := by
  change inner ℝ (lam₀⁻¹ • T x.1) y.1 = inner ℝ x.1 (lam₀⁻¹ • T y.1)
  rw [real_inner_smul_left, real_inner_smul_right, hsymm]

lemma normalizedRestriction_nonneg (T : H →L[ℝ] H) (Ω : H) (lam₀ : ℝ) (hlam : 0 < lam₀)
    (hΩ : T Ω = lam₀ • Ω) (hsymm : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y))
    (hnn : ∀ x : H, 0 ≤ inner ℝ x (T x)) (x : vacOrth Ω) :
    0 ≤ inner ℝ x (normalizedRestriction T Ω lam₀ hΩ hsymm x) := by
  change 0 ≤ inner ℝ x.1 (lam₀⁻¹ • T x.1)
  rw [real_inner_smul_right]
  exact mul_nonneg (inv_nonneg.mpr hlam.le) (hnn x.1)

/-- **Stronger approximant transfer-operator gap**: for a positive self-adjoint transfer
operator `T` with top eigenvalue `lam₀ > 0` and unit vacuum `Ω`, at lattice temporal step
`a_time > 0`, the physical mass gap `m > 0` is witnessed by
`‖(T / lam₀)|_{Ω⊥}‖ = 0 ∨ a_time * m ≤ -Real.log ‖(T / lam₀)|_{Ω⊥}‖`.
The zero-restriction branch handles rank-one transfer operators (e.g. `β = 0`) and trivial `Ω⊥`. -/
structure TransferGap (T : H →L[ℝ] H) (Ω : H) (lam₀ a_time m : ℝ) : Prop where
  lam₀_pos : 0 < lam₀
  a_pos : 0 < a_time
  m_pos : 0 < m
  vac_norm : ‖Ω‖ = 1
  vac_eig : T Ω = lam₀ • Ω
  symm : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y)
  nonneg : ∀ x : H, 0 ≤ inner ℝ x (T x)
  bound :
    let R := normalizedRestriction T Ω lam₀ vac_eig symm
    ‖R‖ = 0 ∨ a_time * m ≤ -Real.log ‖R‖

/-- Operator-norm form of `TransferGap`: `‖(T / lam₀)|_{Ω⊥}‖ ≤ exp(-a_time * m)`. -/
theorem TransferGap.opNorm_le {T : H →L[ℝ] H} {Ω : H} {lam₀ a_time m : ℝ}
    (h : TransferGap T Ω lam₀ a_time m) :
    ‖normalizedRestriction T Ω lam₀ h.vac_eig h.symm‖ ≤ Real.exp (-a_time * m) := by
  set R := normalizedRestriction T Ω lam₀ h.vac_eig h.symm
  rcases h.bound with h0 | hlog
  · rw [h0]
    exact (Real.exp_pos _).le
  · have hpos : 0 < ‖R‖ := by
      by_contra hle
      have h0 : ‖R‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg R)
      rw [h0, Real.log_zero, neg_zero] at hlog
      linarith [mul_pos h.a_pos h.m_pos]
    have hlog' : Real.log ‖R‖ ≤ -a_time * m := by linarith
    have hexp := Real.exp_le_exp.mpr hlog'
    rwa [Real.exp_log hpos] at hexp

/-- Constructing `TransferGap` from the operator-norm bound `‖(T / lam₀)|_{Ω⊥}‖ ≤ exp(-a_time * m)`. -/
theorem TransferGap.of_opNorm_le {T : H →L[ℝ] H} {Ω : H} {lam₀ a_time m : ℝ}
    (hlam : 0 < lam₀) (ha : 0 < a_time) (hm : 0 < m)
    (hΩ : ‖Ω‖ = 1) (heig : T Ω = lam₀ • Ω)
    (hsymm : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y))
    (hnn : ∀ x : H, 0 ≤ inner ℝ x (T x))
    (hnorm : ‖normalizedRestriction T Ω lam₀ heig hsymm‖ ≤ Real.exp (-a_time * m)) :
    TransferGap T Ω lam₀ a_time m := by
  refine ⟨hlam, ha, hm, hΩ, heig, hsymm, hnn, ?_⟩
  set R := normalizedRestriction T Ω lam₀ heig hsymm
  by_cases h0 : ‖R‖ = 0
  · exact Or.inl h0
  · right
    have hpos : 0 < ‖R‖ := lt_of_le_of_ne (norm_nonneg R) (Ne.symm h0)
    have hlog := Real.log_le_log hpos hnorm
    rw [Real.log_exp] at hlog
    linarith

/-- Constructing `TransferGap` directly from the Rayleigh bound on `Ω⊥`:
`∀ ψ ⊥ Ω, ⟨ψ, T ψ⟩ ≤ lam₀ exp(-a_time * m) ‖ψ‖²`. -/
theorem TransferGap.of_quadratic {T : H →L[ℝ] H} {Ω : H} {lam₀ a_time m : ℝ}
    (hlam : 0 < lam₀) (ha : 0 < a_time) (hm : 0 < m)
    (hΩ : ‖Ω‖ = 1) (heig : T Ω = lam₀ • Ω)
    (hsymm : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y))
    (hnn : ∀ x : H, 0 ≤ inner ℝ x (T x))
    (hquad : ∀ ψ : H, inner ℝ ψ Ω = 0 →
      inner ℝ ψ (T ψ) ≤ lam₀ * Real.exp (-a_time * m) * ‖ψ‖ ^ 2) :
    TransferGap T Ω lam₀ a_time m := by
  refine TransferGap.of_opNorm_le hlam ha hm hΩ heig hsymm hnn ?_
  set R := normalizedRestriction T Ω lam₀ heig hsymm
  refine ContinuousLinearMap.opNorm_le_bound R (Real.exp_pos _).le fun x => ?_
  refine pos_selfAdj_opNorm_le R (Real.exp (-a_time * m)) (Real.exp_pos _).le
    (normalizedRestriction_symm T Ω lam₀ heig hsymm)
    (normalizedRestriction_nonneg T Ω lam₀ hlam heig hsymm hnn) ?_ x
  intro y
  have hy : inner ℝ y.1 Ω = 0 := (mem_vacOrth_iff Ω y.1).mp y.2
  have hq := hquad y.1 hy
  change inner ℝ y.1 (lam₀⁻¹ • T y.1) ≤ Real.exp (-a_time * m) * ‖y.1‖ ^ 2
  rw [real_inner_smul_right]
  have hmul := mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hlam.le)
  have hcancel : lam₀⁻¹ * (lam₀ * Real.exp (-a_time * m) * ‖y.1‖ ^ 2) =
      Real.exp (-a_time * m) * ‖y.1‖ ^ 2 := by
    field_simp [hlam.ne']
  linarith

/-- Quadratic bound on `Ω⊥` implied by `TransferGap`. -/
theorem TransferGap.quadratic {T : H →L[ℝ] H} {Ω : H} {lam₀ a_time m : ℝ}
    (h : TransferGap T Ω lam₀ a_time m) {ψ : H} (hψ : inner ℝ ψ Ω = 0) :
    inner ℝ ψ (T ψ) ≤ lam₀ * Real.exp (-a_time * m) * ‖ψ‖ ^ 2 := by
  set R := normalizedRestriction T Ω lam₀ h.vac_eig h.symm
  let x : vacOrth Ω := ⟨ψ, (mem_vacOrth_iff Ω ψ).mpr hψ⟩
  have h1 : inner ℝ x (R x) ≤ ‖x‖ * ‖R x‖ := real_inner_le_norm x (R x)
  have h2 : ‖R x‖ ≤ ‖R‖ * ‖x‖ := R.le_opNorm x
  have h3 : ‖R‖ ≤ Real.exp (-a_time * m) := h.opNorm_le
  have h4 : inner ℝ x (R x) ≤ Real.exp (-a_time * m) * ‖x‖ ^ 2 := by
    calc inner ℝ x (R x) ≤ ‖x‖ * ‖R x‖ := h1
      _ ≤ ‖x‖ * (‖R‖ * ‖x‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg x)
      _ ≤ ‖x‖ * (Real.exp (-a_time * m) * ‖x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (norm_nonneg x)) (norm_nonneg x)
      _ = Real.exp (-a_time * m) * ‖x‖ ^ 2 := by ring
  change inner ℝ ψ (lam₀⁻¹ • T ψ) ≤ Real.exp (-a_time * m) * ‖ψ‖ ^ 2 at h4
  rw [real_inner_smul_right] at h4
  have hmul := mul_le_mul_of_nonneg_left h4 h.lam₀_pos.le
  have hcancel : lam₀ * (lam₀⁻¹ * inner ℝ ψ (T ψ)) = inner ℝ ψ (T ψ) := by
    field_simp [h.lam₀_pos.ne']
  linarith

/-- Exact equivalence between `TransferGap` and the quadratic Rayleigh bound on `Ω⊥`. -/
theorem transferGap_iff_quadratic {T : H →L[ℝ] H} {Ω : H} {lam₀ a_time m : ℝ} :
    TransferGap T Ω lam₀ a_time m ↔
      0 < lam₀ ∧ 0 < a_time ∧ 0 < m ∧ ‖Ω‖ = 1 ∧ T Ω = lam₀ • Ω ∧
      (∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y)) ∧
      (∀ x : H, 0 ≤ inner ℝ x (T x)) ∧
      ∀ ψ : H, inner ℝ ψ Ω = 0 → inner ℝ ψ (T ψ) ≤ lam₀ * Real.exp (-a_time * m) * ‖ψ‖ ^ 2 :=
  ⟨fun h => ⟨h.lam₀_pos, h.a_pos, h.m_pos, h.vac_norm, h.vac_eig, h.symm, h.nonneg,
      fun _ hψ => h.quadratic hψ⟩,
   fun ⟨hlam, ha, hm, hΩ, heig, hsymm, hnn, hq⟩ =>
      TransferGap.of_quadratic hlam ha hm hΩ heig hsymm hnn hq⟩

/-- Every `TransferGap` induces `YMMassGap.HasTransferGap` on the vacuum-normalized operator
`lam₀⁻¹ • T` at dimensionless lattice gap `a_time * m`. -/
theorem TransferGap.toHasTransferGap [CompleteSpace H] {T : H →L[ℝ] H} {Ω : H} {lam₀ a_time m : ℝ}
    (h : TransferGap T Ω lam₀ a_time m) :
    HasTransferGap (lam₀⁻¹ • T) Ω (a_time * m) := by
  have hΔ : 0 < a_time * m := mul_pos h.a_pos h.m_pos
  have hΩ_eig : (lam₀⁻¹ • T) Ω = Ω := by
    change lam₀⁻¹ • T Ω = Ω
    rw [h.vac_eig, smul_smul, inv_mul_cancel₀ h.lam₀_pos.ne', one_smul]
  have hsymm : ∀ x y : H, inner ℝ ((lam₀⁻¹ • T) x) y = inner ℝ x ((lam₀⁻¹ • T) y) := fun x y => by
    change inner ℝ (lam₀⁻¹ • T x) y = inner ℝ x (lam₀⁻¹ • T y)
    rw [real_inner_smul_left, real_inner_smul_right, h.symm]
  have hnn : ∀ x : H, 0 ≤ inner ℝ x ((lam₀⁻¹ • T) x) := fun x => by
    change 0 ≤ inner ℝ x (lam₀⁻¹ • T x)
    rw [real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr h.lam₀_pos.le) (h.nonneg x)
  have hperp : ∀ ψ : H, inner ℝ ψ Ω = 0 →
      inner ℝ ψ ((lam₀⁻¹ • T) ψ) ≤ Real.exp (-(a_time * m)) * ‖ψ‖ ^ 2 := fun ψ hψ => by
    change inner ℝ ψ (lam₀⁻¹ • T ψ) ≤ Real.exp (-(a_time * m)) * ‖ψ‖ ^ 2
    rw [real_inner_smul_right, ← neg_mul]
    have hq := h.quadratic hψ
    have hmul := mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr h.lam₀_pos.le)
    have hc : lam₀⁻¹ * (lam₀ * Real.exp (-a_time * m) * ‖ψ‖ ^ 2) =
        Real.exp (-a_time * m) * ‖ψ‖ ^ 2 := by field_simp [h.lam₀_pos.ne']
    linarith
  have hle_one : ∀ x : H, inner ℝ x ((lam₀⁻¹ • T) x) ≤ ‖x‖ ^ 2 := by
    intro x
    set c : ℝ := inner ℝ x Ω
    set ψ : H := x - c • Ω
    have hψΩ : inner ℝ ψ Ω = 0 := by
      simp only [ψ, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        h.vac_norm, one_pow, mul_one, c, sub_self]
    have hx : x = c • Ω + ψ := by simp [ψ]
    have hnorm_sq : ‖x‖ ^ 2 = c ^ 2 + ‖ψ‖ ^ 2 := by
      rw [hx, norm_add_sq_real, norm_smul, Real.norm_eq_abs, h.vac_norm, mul_one,
        sq_abs, real_inner_smul_left, real_inner_comm, hψΩ, mul_zero, mul_zero, add_zero]
    have hquad_split : inner ℝ x ((lam₀⁻¹ • T) x) = c ^ 2 + inner ℝ ψ ((lam₀⁻¹ • T) ψ) := by
      conv_lhs => rw [hx]
      rw [map_add, map_smul, hΩ_eig, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, h.vac_norm,
        one_pow, mul_one, real_inner_smul_left, real_inner_smul_right]
      have h1 : inner ℝ Ω ((lam₀⁻¹ • T) ψ) = 0 := by
        rw [← hsymm, hΩ_eig, real_inner_comm, hψΩ]
      have h2 : inner ℝ ψ Ω = 0 := hψΩ
      rw [h1, h2]
      ring
    have hexp_le : Real.exp (-(a_time * m)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hΔ.le)
    have hψ_le : inner ℝ ψ ((lam₀⁻¹ • T) ψ) ≤ ‖ψ‖ ^ 2 :=
      (hperp ψ hψΩ).trans (mul_le_of_le_one_left (sq_nonneg _) hexp_le)
    linarith
  exact ⟨hΔ, h.vac_norm, hΩ_eig, hsymm, hnn, hle_one, hperp⟩

/-- Rank-one transfer operators (zero restriction on `Ω⊥`, e.g. `β = 0`) satisfy `TransferGap`
at every positive `m > 0`. -/
theorem TransferGap.of_zero_restriction {T : H →L[ℝ] H} {Ω : H} {lam₀ a_time m : ℝ}
    (hlam : 0 < lam₀) (ha : 0 < a_time) (hm : 0 < m)
    (hΩ : ‖Ω‖ = 1) (heig : T Ω = lam₀ • Ω)
    (hsymm : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y))
    (hnn : ∀ x : H, 0 ≤ inner ℝ x (T x))
    (hzero : ∀ ψ : H, inner ℝ ψ Ω = 0 → T ψ = 0) :
    TransferGap T Ω lam₀ a_time m := by
  refine ⟨hlam, ha, hm, hΩ, heig, hsymm, hnn, Or.inl ?_⟩
  refine le_antisymm ?_ (ContinuousLinearMap.opNorm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun ⟨ψ, hψ⟩ => ?_
  have h0 : (normalizedRestriction T Ω lam₀ heig hsymm ⟨ψ, hψ⟩ : H) = 0 := by
    change lam₀⁻¹ • T ψ = 0
    rw [hzero ψ ((mem_vacOrth_iff Ω ψ).mp hψ), smul_zero]
  have h1 : normalizedRestriction T Ω lam₀ heig hsymm ⟨ψ, hψ⟩ = 0 := Subtype.ext h0
  rw [h1, norm_zero, zero_mul]

/-- **Selected-sector gap**: restriction of `T / lam₀` to a single invariant closed subspace `W`
(such as a single electric-flux sector `ℋ_e` with `e ≠ 0`, or the neutral sector `ℋ_0 ∩ Ω⊥`).
Explicitly distinct from the full `Ω⊥` gap. -/
def SelectedSectorGap (T : H →L[ℝ] H) (W : Submodule ℝ H) (lam₀ a_time m : ℝ) : Prop :=
  0 < lam₀ ∧ 0 < a_time ∧ 0 < m ∧
  (∀ ψ ∈ W, T ψ ∈ W) ∧
  (∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y)) ∧
  (∀ x : H, 0 ≤ inner ℝ x (T x)) ∧
  ∀ ψ ∈ W, inner ℝ ψ (T ψ) ≤ lam₀ * Real.exp (-a_time * m) * ‖ψ‖ ^ 2

theorem TransferGap.toSelectedSectorGap {T : H →L[ℝ] H} {Ω : H} {lam₀ a_time m : ℝ}
    (h : TransferGap T Ω lam₀ a_time m) {W : Submodule ℝ H}
    (hW_inv : ∀ ψ ∈ W, T ψ ∈ W) (hW_orth : ∀ ψ ∈ W, inner ℝ ψ Ω = 0) :
    SelectedSectorGap T W lam₀ a_time m :=
  ⟨h.lam₀_pos, h.a_pos, h.m_pos, hW_inv, h.symm, h.nonneg,
   fun _ hψ => h.quadratic (hW_orth _ hψ)⟩

end TransferOperator

/-! ### 2. Post-Regulator Finite-Volume Milestone (Jaffe–Witten pp. 6–7 & 12) -/

section FiniteVolumeMilestone

/-- Post-regulator finite-volume quantum theory on a physical spatial torus of side `L > 0`.
`semigroup t` represents `exp(-t (H_L - E₀(L)))` on the gauge-invariant physical Hilbert space `H`
with normalized vacuum `Ω`. `vacMultiplicity` records the multiplicity of `E₀(L)` (equals `1` on
any finite periodic lattice with strictly positive transfer kernel). -/
structure FiniteVolumeTheory (L : ℝ) where
  H : Type
  [normed : NormedAddCommGroup H]
  [hilbert : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  Ω : H
  E₀ : ℝ
  semigroup : ℝ → (H →L[ℝ] H)
  vacMultiplicity : ℕ

attribute [instance] FiniteVolumeTheory.normed FiniteVolumeTheory.hilbert
  FiniteVolumeTheory.complete

/-- Single-box post-regulator gap `H_L - E₀(L) ≥ m` on `Ω⊥` (expressed via the positive
self-adjoint contraction semigroup `exp(-t(H_L - E₀(L)))`). -/
def SingleBoxGap (L : ℝ) (F : FiniteVolumeTheory L) (m : ℝ) : Prop :=
  0 < L ∧ HasContinuousGap F.semigroup F.Ω m

/-- **Historical finite-volume milestone (Jaffe–Witten, pp. 6–7 & 12)**:
after removal of the regulator at each physical torus side `L ≥ L₀`, there exists a single
`m > 0` bounding `H_L - E₀(L)` below on `Ω_L⊥` uniformly for all `L ≥ L₀`. -/
def VolumeUniformMilestone (L₀ : ℝ) (F : ∀ L : ℝ, L₀ ≤ L → FiniteVolumeTheory L) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∀ L (hL : L₀ ≤ L), SingleBoxGap L (F L hL) m

/-- Cofinal subsequence version of the post-regulator finite-volume gap (strictly weaker than
`VolumeUniformMilestone` when only a subsequence of physical box sizes is controlled). -/
def SubsequenceVolumeGap (L : ℕ → ℝ) (F : ∀ k, FiniteVolumeTheory (L k)) : Prop :=
  Tendsto L atTop atTop ∧ ∃ m : ℝ, 0 < m ∧ ∀ k, SingleBoxGap (L k) (F k) m

/-- Independently specified running trajectory: lattice spacings `a_space`, `a_time` and bare
coupling `β` are prescribed BEFORE any spectral gap or thermal test is evaluated. -/
structure RunningTrajectory where
  a_space : ℕ → ℝ
  a_time : ℕ → ℝ
  β : ℕ → ℝ
  a_space_pos : ∀ N, 0 < a_space N
  a_time_pos : ∀ N, 0 < a_time N
  β_nonneg : ∀ N, 0 ≤ β N
  a_space_zero : Tendsto a_space atTop (nhds 0)
  a_time_zero : Tendsto a_time atTop (nhds 0)

end FiniteVolumeMilestone

/-! ### 3. Passage to the Limiting Theory (Ordered Regulator and Volume Limits) -/

section LimitPassage

/-- **Stage 1 (Regulator removal `a → 0` at fixed physical box `L`)**:
if lattice approximants `S k` at temporal spacings `a k → 0` satisfy `TransferGap` with common
physical rate `m > 0` (via `osTransfer (S k)`), and their rescaled Euclidean correlations converge
at fixed `L` to a continuous-time finite-volume OS system `S_L`, then the post-regulator
finite-volume semigroup has mass gap `m`. -/
theorem regulator_limit_preserves_transfer_gap
    (S_L : ContinuousOSSystem)
    (S : ℕ → DiscreteOSSystem)
    (ι : ∀ k, S_L.Obs → (S k).Obs)
    (hι_vac : ∀ k, ι k S_L.vac = (S k).vac)
    (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (m : ℝ)
    (hgap : ∀ k, TransferGap (osTransfer (S k)) (osVac (S k)) 1 (a k) m)
    (hconv : ∀ (F G : S_L.Obs) {t : ℝ}, 0 ≤ t →
      Tendsto (fun k => (S k).osForm (ι k F) ((S k).shift^[Nat.floor (t / a k)] (ι k G)))
        atTop (nhds (S_L.osForm F (S_L.shift t G)))) :
    HasContinuousGap (osContSemigroup S_L) (osContVac S_L) m := by
  have hm : 0 < m := (hgap 0).m_pos
  have htg : ∀ k, HasTransferGap (osTransfer (S k)) (osVac (S k)) (a k * m) := fun k => by
    have h := (hgap k).toHasTransferGap
    simpa only [inv_one, one_smul] using h
  exact os_scaling_limit_transfer_gap_preserves_mass_gap S_L S ι hι_vac a ha_pos ha_zero
    (fun k => a k * m) m hm (fun k => by rw [mul_comm]) htg hconv

/-- **Stage 2 (Large-volume limit `L → ∞` after regulator removal)**:
given post-regulator finite-volume OS forms `B k` on a common observable algebra with uniform
mass gap `m > 0`, converging pointwise to an infinite-volume OS form `B_lim`, the limiting
infinite-volume semigroup inherits the exact same mass gap `m`. -/
theorem large_volume_limit_preserves_gap
    {Obs : Type} [AddCommGroup Obs] [Module ℝ Obs]
    (vac : Obs) (shift : ℝ → (Obs →ₗ[ℝ] Obs))
    (B : ℕ → ContinuousOSForm vac shift)
    (B_lim : Obs → Obs → ℝ)
    (hlim : ∀ F G, Tendsto (fun k => (B k).osForm F G) atTop (nhds (B_lim F G)))
    (m : ℝ)
    (hgap : ∀ k, HasContinuousGap (osContSemigroup (B k).toContinuousOSSystem)
      (osContVac (B k).toContinuousOSSystem) m) :
    HasContinuousGap
      (osContSemigroup (ContinuousOSForm.limit B B_lim hlim).toContinuousOSSystem)
      (osContVac (ContinuousOSForm.limit B B_lim hlim).toContinuousOSSystem) m :=
  os_continuous_limit_preserves_mass_gap vac shift B B_lim hlim m
    (fun k => (os_continuous_mass_gap_iff_exp_decay (B k).toContinuousOSSystem m).mp (hgap k))

/-- **Passage to `ContinuumTarget.Sector.OpenGap`**:
if finite-volume theories with uniform gap `m > 0` reproduce the centered Euclidean
autocorrelations of a limiting `ContinuumTarget.Sector S` on a total family `P` (with bounded
prefactors `C y` per probe `y ∈ P`), then `S.OpenGap m`. -/
theorem continuum_sector_gap_of_uniform_volume_decay
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ContinuumTarget.Sector H) {P : Set H}
    (hd : Dense (Submodule.span ℂ P : Set H))
    {m : ℝ} (hm : 0 < m)
    (hconv : ∀ y ∈ P, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ∃ seq : ℕ → ℝ, Tendsto seq atTop (nhds (inner ℂ (S.center y) (S.T t (S.center y))).re) ∧
        ∀ k, seq k ≤ C * Real.exp (-m * t)) :
    S.OpenGap m := by
  apply S.gap_iff_open.mp
  apply (S.gap_iff_total hd).mpr
  refine ⟨hm, fun y hy => ?_⟩
  obtain ⟨C, hC⟩ := hconv y hy
  refine ⟨C, fun r => ?_⟩
  let t : ℝ := max r 0
  have ht0 : 0 ≤ t := le_max_right r 0
  have htr : r ≤ t := le_max_left r 0
  obtain ⟨seq, hlim, hle⟩ := hC t ht0
  refine ⟨t, htr, ?_⟩
  have hbound : (inner ℂ (S.center y) (S.T t (S.center y))).re ≤ C * Real.exp (-m * t) :=
    le_of_tendsto hlim (Eventually.of_forall hle)
  linarith

end LimitPassage

end YMMassGap.VolumeGap
end
