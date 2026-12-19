module

public import ym_mass_gap.torus.ladder
public import ym_mass_gap.clay_track.polymer_cluster
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Universal General-Group Finite-Box Rigidity & Generalized Ladder Theorem

Extends the strong-coupling finite-box and critical-element ladder machinery of
`YMMassGap.Torus` from `SU(2)` to **every compact gauge group `G`** (covering every
Clay group `SU(N), SO(N), Sp(N), G₂, F₄, E₆, E₇, E₈`, including centerless groups):

1. **Universal Strong-Coupling Finite-Box Rigidity (`§1`)**:
   - **`strong_coupling_test_passes`**: For EVERY compact gauge group `G`, EVERY probability
     measure `ν`, and EVERY bounded action `D : Action G` (`D.Bound M`, `0 < M`), at explicit
     coupling `|b| ≤ 1 / (2 * 10^9 * M)`, the `t = 3` finite box passes
     `RigidityStep.Test (table (D.at b) ν) 3` (`defect ≤ 1 / 1000`).
   - **`strong_coupling_uniform_gap_all_groups`**: Unconditional uniform-in-volume transfer
     gap (`Torus.Rigid.gap`) on EVERY larger even torus for EVERY compact gauge group `G`.
   - **`strong_coupling_bulk_limit`**: Supplies the exact rigid starting interval `[0, a₀(M)]`
     with `Test (table (D.at b) ν) 3` AND exponential convergence
     `Tendsto (remainder (D.at b) ν f) atTop (𝓝 0)` needed by `Torus.Family`
     (`torus/continuation.lean`) and `Torus.Path` (`torus/zeros.lean`).

2. **Exact Parametric Differentiation on Arbitrary Compact Gauge Groups (`§2`)**:
   - **`hasDerivAt_torus_at`** & **`hasDerivAt_log_torus_at`**: Differentiates the compact
     Haar integral `torus (D.at b) ν a₁ a₂ a₃ t` with respect to the coupling `b` for EVERY
     compact gauge group `G` and EVERY bounded `Action G`:
     `(d/db) log (torus (D.at b) ν a₁ a₂ a₃ t) = -actionMean D ν a₁ a₂ a₃ t b`.
   - **`hasDerivAt_reading_general`**: For every rung `k : ℕ`,
     `(d/db) reading D ν k b = groupResponse D ν k b`, where
     `groupResponse D ν k b := actionMean D ν (6*rung k) ... b - 81 * actionMean D ν (2*rung k) ... b`.

3. **Universal General-`G` Ladder Theorems (`§3`)**:
   - **`general_group_no_soft`**: Generalizes `torus/ladder.lean`'s `su2_no_soft` from `SU(2)`
     to **EVERY compact gauge group `G`**: any logarithmic response bound
     `groupResponse D ν k z ≤ C * (k + 1)` where `reading D ν k z ≤ 3 / 2000` forces EVERY
     coupling `b ∈ [0, B]` to pass a finite box and have a uniform-in-volume transfer gap!
   - **`general_group_length_bound`**: Any constant response bound `groupResponse D ν k z ≤ C`
     forces rung `m > 1000 * b * C` to pass at coupling `b` (giving exponential mass-gap scaling
     `m_lat(b) ≥ c · 3^{-1000 C b}` matching asymptotic freedom for EVERY compact simple `G`!).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Real Topology Filter Metric
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.ClayTrack

section GeneralGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-! ## 1. Universal Strong-Coupling Finite-Box Rigidity for Every Compact Group `G` -/

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
/-- At zero coupling, `table (D.at 0) ν` vanishes identically on every box. -/
lemma table_at_zero (D : Action G) (ν : Measure G) [IsProbabilityMeasure ν] (a b c t : ℕ) :
    table (D.at 0) ν a b c t = 0 := by
  unfold table torus part
  have h0 : ∀ U, energy (D.at 0) (shift (2 * a) (2 * b) (2 * c) (2 * t)) U = 0 := fun U => by
    rw [energy_at, zero_mul]
  simp [h0]

/-- Explicit strong-coupling threshold `a₀(M) = 1 / (2 * 10^9 * M)` inside which the `t = 3`
finite box passes unconditionally for EVERY compact gauge group `G`. -/
def strongCouplingRadius (M : ℝ) : ℝ := 1 / (2000000000 * M)

lemma strongCouplingRadius_pos {M : ℝ} (hM : 0 < M) : 0 < strongCouplingRadius M := by
  unfold strongCouplingRadius; positivity

/-- **Universal Strong-Coupling Finite-Box Rigidity (`t = 3`, Every Compact Group `G`)**:
For EVERY compact gauge group `G`, EVERY probability measure `ν`, EVERY bounded `Action G`
(`D.Bound M`, `0 < M`), and EVERY coupling `b` with `|b| ≤ 1 / (2 * 10^9 * M)`, the `t = 3`
box passes `RigidityStep.Test (table (D.at b) ν) 3` (`defect ≤ 1 / 1000`). -/
theorem strong_coupling_test_passes (D : Action G) {M : ℝ} (hM_pos : 0 < M) (hM : D.Bound M)
    (ν : Measure G) [IsProbabilityMeasure ν] {b : ℝ} (hb : |b| ≤ strongCouplingRadius M) :
    Test (table (D.at b) ν) 3 := by
  unfold Test table
  have hlip1 := torus_lipschitz (ν := ν) (Action.none G) D hM b 0
    (2 * (3 * 3)) (2 * (3 * 3)) (2 * (3 * 3)) (2 * 3)
  have hlip2 := torus_lipschitz (ν := ν) (Action.none G) D hM b 0
    (2 * (3 * 3)) (2 * (3 * 3)) (2 * (3 * 3)) (2 * (2 * 3))
  have hz1 : log (torus ((Action.none G).along D 0) ν
      (2 * (3 * 3)) (2 * (3 * 3)) (2 * (3 * 3)) (2 * 3)) = 0 :=
    table_at_zero D ν (3 * 3) (3 * 3) (3 * 3) 3
  have hz2 : log (torus ((Action.none G).along D 0) ν
      (2 * (3 * 3)) (2 * (3 * 3)) (2 * (3 * 3)) (2 * (2 * 3))) = 0 :=
    table_at_zero D ν (3 * 3) (3 * 3) (3 * 3) (2 * 3)
  rw [hz1, sub_zero, sub_zero] at hlip1
  rw [hz2, sub_zero, sub_zero] at hlip2
  have h1 : log (torus (D.at b) ν (2 * (3 * 3)) (2 * (3 * 3)) (2 * (3 * 3)) (2 * 3)) ≤
      |b| * (12 * M * ((2 * (3 * 3)) * (2 * (3 * 3)) * (2 * (3 * 3)) * (2 * 3) : ℕ)) :=
    (le_abs_self _).trans hlip1
  have h2 : -(log (torus (D.at b) ν (2 * (3 * 3)) (2 * (3 * 3)) (2 * (3 * 3)) (2 * (2 * 3)))) ≤
      |b| * (12 * M * ((2 * (3 * 3)) * (2 * (3 * 3)) * (2 * (3 * 3)) * (2 * (2 * 3)) : ℕ)) :=
    (neg_le_abs _).trans hlip2
  have hbm : |b| * M ≤ 1 / 2000000000 := by
    have hmul := mul_le_mul_of_nonneg_right hb hM_pos.le
    unfold strongCouplingRadius at hmul
    rwa [show 1 / (2000000000 * M) * M = 1 / 2000000000 by field_simp [hM_pos.ne']] at hmul
  have hnum1 : ((2 * (3 * 3)) * (2 * (3 * 3)) * (2 * (3 * 3)) * (2 * 3) : ℕ) = 34992 := by
    norm_num
  have hnum2 : ((2 * (3 * 3)) * (2 * (3 * 3)) * (2 * (3 * 3)) * (2 * (2 * 3)) : ℕ) = 69984 := by
    norm_num
  rw [hnum1] at h1
  rw [hnum2] at h2
  push_cast at h1 h2
  linarith

/-- **Unconditional Strong-Coupling Uniform Transfer Gap for Every Compact Group `G`**:
At every coupling `|b| ≤ 1 / (2 * 10^9 * M)`, every compact gauge group `G` (including
centerless `G₂, F₄, E₈`) has a uniform-in-volume transfer gap on every even cube of side `2n`
(`n ≥ 9`). -/
theorem strong_coupling_uniform_gap_all_groups [T2Space G]
    (D : Action G) {M : ℝ} (hM_pos : 0 < M) (hM : D.Bound M)
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    {b : ℝ} (hb : |b| ≤ strongCouplingRadius M) :
    Rigid (D.at b) ν ∧
    (∀ n : ℕ, 9 ≤ n →
      ∃ w L, Level (links ν (Cube (2 * n) (2 * n) (2 * n) × Fin 3))
        (slab (D.at b) ν (shift₃ (2 * n) (2 * n) (2 * n)) 6) w L ∧
        ∀ u, Continuous u → Gromov.Quantum.ThermalScale.dot (links ν _) w u = 0 →
          Growth (signal (links ν _)
            (slab (D.at b) ν (shift₃ (2 * n) (2 * n) (2 * n)) 6) L u) gain) := by
  have hpass : Test (table (D.at b) ν) 3 := strong_coupling_test_passes D hM_pos hM ν hb
  refine ⟨⟨3, le_rfl, hpass⟩, fun n hn => ?_⟩
  exact one_box (D.at b) (le_rfl : 3 ≤ 3) (by omega : 3 * 3 ≤ n) hpass

/-- **Strong-Coupling Bulk Limit & Exponential Remainder Start (Every Compact Group `G`)**:
Supplies the exact starting interval `[0, strongCouplingRadius M]` with `Test (table (D.at b) ν) 3`
AND a bulk volume density `f` with `Tendsto (remainder (D.at b) ν f) atTop (𝓝 0)` and
`|remainder (D.at b) ν f n| ≤ (27/2) * fade 3 n` for all `n ≥ 9`, directly matching the
`start` field of `Torus.Family` (`torus/continuation.lean`). -/
theorem strong_coupling_rigid_start [T2Space G]
    (D : Action G) {M : ℝ} (hM_pos : 0 < M) (hM : D.Bound M)
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] :
    ∀ b : ℝ, 0 ≤ b → b ≤ strongCouplingRadius M →
      Test (table (D.at b) ν) 3 ∧
      ∃ f : ℝ, Tendsto (remainder (D.at b) ν f) atTop (𝓝 0) ∧
        ∀ n : ℕ, 9 ≤ n → |remainder (D.at b) ν f n| ≤ 27 / 2 * ThermalBridge.fade 3 n := by
  intro b hb0 hble
  have hpass : Test (table (D.at b) ν) 3 :=
    strong_coupling_test_passes D hM_pos hM ν (by rwa [abs_of_nonneg hb0])
  obtain ⟨f, hf⟩ := (rigid_iff (D.at b)).mp ⟨3, le_rfl, hpass⟩
  exact ⟨hpass, f, hf, fun n hn => remainder_bound (D.at b) le_rfl hpass hf (by omega)⟩

/-! ## 2. Exact Parametric Differentiation of `log (torus (D.at b))` on Any Compact Group `G` -/

/-- Expected total action `⟨energy D⟩_b` on the `(a₁, a₂, a₃, t)` periodic 4-torus at coupling `b`. -/
def actionMean (D : Action G) (ν : Measure G) (a₁ a₂ a₃ t : ℕ) (b : ℝ) : ℝ :=
  (∫ U, energy D (shift a₁ a₂ a₃ t) U *
      Real.exp (-(b * energy D (shift a₁ a₂ a₃ t) U)) ∂links ν (Sites a₁ a₂ a₃ t × Fin 4)) /
    torus (D.at b) ν a₁ a₂ a₃ t

/-- Universal general-`G` pressure response on rung `k`:
`groupResponse D ν k b = ⟨energy D⟩_{3L} - 81 ⟨energy D⟩_L` (where `L = 2 * rung k`). -/
def groupResponse (D : Action G) (ν : Measure G) (k : ℕ) (b : ℝ) : ℝ :=
  let L := 2 * rung k
  actionMean D ν (3 * L) (3 * L) (3 * L) (3 * L) b -
    81 * actionMean D ν L L L L b

/-- Exact derivative of the finite-volume partition function `torus (D.at b) ν a₁ a₂ a₃ t`
with respect to coupling `b` for EVERY compact gauge group `G` and EVERY bounded `Action G`. -/
theorem hasDerivAt_torus_at (D : Action G) (ν : Measure G) [IsProbabilityMeasure ν]
    (a₁ a₂ a₃ t : ℕ) (b₀ : ℝ) :
    HasDerivAt (fun b => torus (D.at b) ν a₁ a₂ a₃ t)
      (-(∫ U, energy D (shift a₁ a₂ a₃ t) U *
          Real.exp (-(b₀ * energy D (shift a₁ a₂ a₃ t) U)) ∂links ν (Sites a₁ a₂ a₃ t × Fin 4)))
      b₀ := by
  obtain ⟨M, _, hM⟩ := D.bounded
  let μ := links ν (Sites a₁ a₂ a₃ t × Fin 4)
  let E : (Sites a₁ a₂ a₃ t × Fin 4 → G) → ℝ := fun U => energy D (shift a₁ a₂ a₃ t) U
  have hE_cont : Continuous E := energy_cont D _
  let B : ℝ := 12 * M * Fintype.card (Sites a₁ a₂ a₃ t)
  have hE_bd : ∀ U, |E U| ≤ B := fun U => energy_abs D hM (shift a₁ a₂ a₃ t) U
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hE_bd (fun _ => 1))
  let F : ℝ → (Sites a₁ a₂ a₃ t × Fin 4 → G) → ℝ := fun b U => Real.exp (-(b * E U))
  let F' : ℝ → (Sites a₁ a₂ a₃ t × Fin 4 → G) → ℝ := fun b U => -(E U * Real.exp (-(b * E U)))
  have hF_eq : (fun b => torus (D.at b) ν a₁ a₂ a₃ t) = fun b => ∫ U, F b U ∂μ := by
    funext b
    unfold torus part
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only [F, E]
    rw [energy_at]
  rw [hF_eq]
  have hgoal_eq : -(∫ U, E U * Real.exp (-(b₀ * E U)) ∂μ) = ∫ U, F' b₀ U ∂μ := by
    dsimp only [F']
    rw [integral_neg]
  rw [hgoal_eq]
  let bound : (Sites a₁ a₂ a₃ t × Fin 4 → G) → ℝ :=
    fun _ => B * Real.exp ((|b₀| + 1) * B)
  have hmeas : ∀ᶠ b in nhds b₀, AEStronglyMeasurable (F b) μ :=
    Eventually.of_forall fun b =>
      ((continuous_const.mul hE_cont).neg.rexp).aestronglyMeasurable
  have hint0 : Integrable (F b₀) μ :=
    ((continuous_const.mul hE_cont).neg.rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmeas' : AEStronglyMeasurable (F' b₀) μ :=
    ((hE_cont.mul ((continuous_const.mul hE_cont).neg.rexp)).neg).aestronglyMeasurable
  have hbd : ∀ᵐ U ∂μ, ∀ b ∈ Metric.ball b₀ 1, ‖F' b U‖ ≤ bound U := by
    refine Eventually.of_forall fun U b hb => ?_
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb_le : |b| ≤ |b₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hb
      have htri := abs_sub_abs_le_abs_sub b b₀
      linarith
    have hexp_arg : -(b * E U) ≤ (|b₀| + 1) * B := by
      calc -(b * E U) ≤ |-(b * E U)| := le_abs_self _
        _ = |b| * |E U| := by rw [abs_neg, abs_mul]
        _ ≤ (|b₀| + 1) * B := mul_le_mul hb_le (hE_bd U) (abs_nonneg _) (by positivity)
    exact mul_le_mul (hE_bd U) (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le hB_nn
  have hbound_int : Integrable bound μ := integrable_const _
  have hderiv_pt : ∀ᵐ U ∂μ, ∀ b ∈ Metric.ball b₀ 1, HasDerivAt (fun s => F s U) (F' b U) b := by
    refine Eventually.of_forall fun U b _ => ?_
    dsimp only [F, F']
    have d1 : HasDerivAt (fun s => -(s * E U)) (-E U) b := by
      convert ((hasDerivAt_id' b).mul_const (E U)).neg using 1; ring
    convert d1.exp using 1; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds b₀ one_pos)
    hmeas hint0 hmeas' hbd hbound_int hderiv_pt).2

/-- Exact derivative of `log (torus (D.at b) ν a₁ a₂ a₃ t)` with respect to `b` for EVERY
compact gauge group `G`: equals `-actionMean D ν a₁ a₂ a₃ t b`. -/
theorem hasDerivAt_log_torus_at (D : Action G) (ν : Measure G) [IsProbabilityMeasure ν]
    (a₁ a₂ a₃ t : ℕ) (b₀ : ℝ) :
    HasDerivAt (fun b => log (torus (D.at b) ν a₁ a₂ a₃ t))
      (-actionMean D ν a₁ a₂ a₃ t b₀) b₀ := by
  have hpos : torus (D.at b₀) ν a₁ a₂ a₃ t ≠ 0 := (torus_pos (ν := ν) (D.at b₀) a₁ a₂ a₃ t).ne'
  have h := (hasDerivAt_torus_at D ν a₁ a₂ a₃ t b₀).log hpos
  convert h using 1
  unfold actionMean
  ring

/-- Exact derivative of the rung-`k` pressure `Torus.reading D ν k b` with respect to coupling `b`
for EVERY compact gauge group `G`: equals `groupResponse D ν k b`. -/
theorem hasDerivAt_reading_general (D : Action G) (ν : Measure G) [IsProbabilityMeasure ν]
    (k : ℕ) (b₀ : ℝ) :
    HasDerivAt (Torus.reading D ν k) (groupResponse D ν k b₀) b₀ := by
  have hr : Torus.reading D ν k = fun b =>
      81 * log (torus (D.at b) ν (2 * rung k) (2 * rung k) (2 * rung k) (2 * rung k)) -
      log (torus (D.at b) ν (3 * (2 * rung k)) (3 * (2 * rung k))
        (3 * (2 * rung k)) (3 * (2 * rung k))) := by
    funext b
    unfold Torus.reading ThermalBridge.pressure ThermalBridge.cube table
    rw [show 2 * (3 * rung k) = 3 * (2 * rung k) by ring]
  rw [hr]
  have d1 := (hasDerivAt_log_torus_at D ν (2 * rung k) (2 * rung k) (2 * rung k) (2 * rung k) b₀).const_mul 81
  have d2 := hasDerivAt_log_torus_at D ν
    (3 * (2 * rung k)) (3 * (2 * rung k)) (3 * (2 * rung k)) (3 * (2 * rung k)) b₀
  convert d1.sub d2 using 1
  unfold groupResponse
  ring

/-! ## 3. Universal General-`G` Ladder Theorems (`general_group_no_soft` & `general_group_length_bound`) -/

/-- **Universal General-`G` Critical-Element Ladder Theorem (Generalizing `su2_no_soft` to
EVERY Compact Gauge Group `G`)**:
For EVERY compact gauge group `G` (`SU(N), SO(N), Sp(N), G₂, F₄, E₆, E₇, E₈`), EVERY bounded
action `D : Action G`, and ANY positive constant `C > 0`:
if `groupResponse D ν k z ≤ C * (k + 1)` at every coupling `z ∈ [0, B]` where the rung-`k`
pressure is at most `3 / 2000`, then EVERY coupling `b ∈ [0, B]` passes a finite box (`Passes D ν`)
and has a uniform-in-volume transfer gap (`Rigid.gap`)! -/
theorem general_group_no_soft [T2Space G]
    (D : Action G) {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    {B C : ℝ} (hC : 0 < C)
    (marginal : ∀ k : ℕ, ∀ z ∈ Icc 0 B, Torus.reading D ν k z ≤ 3 / 2000 →
      groupResponse D ν k z ≤ C * ((k : ℝ) + 1))
    {b : ℝ} (hb : b ∈ Icc 0 B) :
    b ∈ Passes D ν ∧
    ∃ t : ℕ, 3 ≤ t ∧ ∀ n : ℕ, 3 * t ≤ n →
      ∃ w L, Level (links ν (Cube (2 * n) (2 * n) (2 * n) × Fin 3))
        (slab (D.at b) ν (shift₃ (2 * n) (2 * n) (2 * n)) (2 * t)) w L ∧
        ∀ u, Continuous u → Gromov.Quantum.ThermalScale.dot (links ν _) w u = 0 →
          Growth (signal (links ν _)
            (slab (D.at b) ν (shift₃ (2 * n) (2 * n) (2 * n)) (2 * t)) L u) gain := by
  have hresp : Response D ν B (fun k => C * ((k : ℝ) + 1)) := by
    intro k x y hx hxy hy low
    refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc x y)
      (fun z _ => (hasDerivAt_reading_general D ν k z).continuousAt.continuousWithinAt)
      (fun z _ => (hasDerivAt_reading_general D ν k z).differentiableAt.differentiableWithinAt)
      (fun z hz => ?_)
      x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy) hxy
    rw [interior_Icc] at hz
    rw [(hasDerivAt_reading_general D ν k z).deriv]
    exact marginal k z ⟨hx.trans hz.1.le, hz.2.le.trans hy⟩ (low z (Ioo_subset_Icc_self hz))
  have hpass : b ∈ Passes D ν := no_soft_log D hC hresp hb
  exact ⟨hpass, Rigid.gap hpass⟩

/-- **Universal General-`G` Constant-Response Exponential Length Bound**:
For EVERY compact gauge group `G`, if the pressure response is bounded by a uniform constant `C`
wherever `reading D ν k z ≤ 3 / 2000`, then rung `m > 1000 * b * C` passes at coupling `b`,
yielding an explicit exponential-in-`b` mass-gap scale `m_lat(b) ≥ log(125/98) / (2 * 3^(m+1))`
matching asymptotic freedom! -/
theorem general_group_length_bound [T2Space G]
    (D : Action G) {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    {B C : ℝ} (hC : 0 < C)
    (marginal : ∀ k : ℕ, ∀ z ∈ Icc 0 B, Torus.reading D ν k z ≤ 3 / 2000 →
      groupResponse D ν k z ≤ C)
    {b : ℝ} (hb : b ∈ Icc 0 B) {m : ℕ} (hm : 1000 * b * C < m) :
    Test (table (D.at b) ν) (rung m) := by
  have hresp : Response D ν B (fun _ => C) := by
    intro k x y hx hxy hy low
    refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc x y)
      (fun z _ => (hasDerivAt_reading_general D ν k z).continuousAt.continuousWithinAt)
      (fun z _ => (hasDerivAt_reading_general D ν k z).differentiableAt.differentiableWithinAt)
      (fun z hz => ?_)
      x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy) hxy
    rw [interior_Icc] at hz
    rw [(hasDerivAt_reading_general D ν k z).deriv]
    exact marginal k z ⟨hx.trans hz.1.le, hz.2.le.trans hy⟩ (low z (Ioo_subset_Icc_self hz))
  exact length_bound D hC hresp hb hm

end GeneralGroup

end YMMassGap.ClayTrack
