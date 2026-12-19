module

public import gromov.quantum.thermal
public import gromov.quantum.thermal_sharp
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Response of the thermal weights under a change in the action

The Hilbert space argument removes a component of the centered action
insertion invisible on the thermal and vacuum directions. The second
argument combines a bound on the resulting speed with time doubling.
The application to the Wilson integral is on paper. In particular we
do not assume that smallness has been proved in the weak regime.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Real Set Gromov.Quantum.Thermal
open scoped RealInnerProductSpace
namespace Gromov.Quantum.ThermalResponse

/-- Optimal subtraction using the middle, first and second offsets.
The zero denominator case gives the original middle covariance. -/
def filtered (c₀ c₁ c₂ : ℝ) : ℝ :=
  c₀ - (c₁-c₀)^2 / ((c₂-4*c₁+3*c₀)/2)

section Projection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {c₀ c₁ c₂ : ℝ} {S D : H}

theorem projection (h₀ : ⟪S,S⟫ = c₀) (h₁ : ⟪S,D⟫ = c₁-c₀)
    (h₂ : ⟪D,D⟫ = (c₂-4*c₁+3*c₀)/2) (a : ℝ) :
    ⟪S-a • D,S-a • D⟫ = filtered c₀ c₁ c₂ +
    ⟪D,D⟫ * (a - ⟪S,D⟫ / ⟪D,D⟫)^2 := by
  unfold filtered
  rw [← h₁, ← h₂, ← h₀, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm S D]
  by_cases hn : ⟪D,D⟫ = 0
  · have hd : D = 0 := inner_self_eq_zero.mp hn
    simp [hd]
  · field_simp
    ring

theorem range (h₀ : ⟪S,S⟫ = c₀) (h₁ : ⟪S,D⟫ = c₁-c₀)
    (h₂ : ⟪D,D⟫ = (c₂-4*c₁+3*c₀)/2) :
    0 ≤ filtered c₀ c₁ c₂ ∧ filtered c₀ c₁ c₂ ≤ c₀ := by
  have he := projection h₀ h₁ h₂ (⟪S,D⟫ / ⟪D,D⟫)
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, real_inner_self_eq_norm_sq] at he
  refine ⟨he ▸ sq_nonneg _, ?_⟩
  unfold filtered
  rw [← h₂, real_inner_self_eq_norm_sq]
  exact sub_le_self _ (by positivity)

/-- U is the normalized half-period kernel, P the rank-one top projector.
S is the centered action insertion and D its symmetric time difference. -/
theorem speed {U P : H} {w d v t : ℝ}
    (hu : ⟪U,U⟫ = 1) (hp : ⟪P,P⟫ = 1) (hd : ⟪P,U⟫ = d)
    (hus : ⟪U,S⟫ = 0) (hud : ⟪U,D⟫ = 0) (hpd : ⟪P,D⟫ = 0)
    (h₀ : ⟪S,S⟫ = c₀) (h₁ : ⟪S,D⟫ = c₁-c₀)
    (h₂ : ⟪D,D⟫ = (c₂-4*c₁+3*c₀)/2)
    (hw : 0 < w) (unit : w^2 + d^2 = 1)
    (response : 2*w*v = -t*d*⟪P,S⟫) :
    4*v^2 ≤ t^2 * filtered c₀ c₁ c₂ := by
  let a := ⟪S,D⟫ / ⟪D,D⟫
  have e := projection h₀ h₁ h₂ a
  change _ = _ + _ * (a-a)^2 at e
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at e
  have norm : ⟪P-d • U,P-d • U⟫ = w^2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm P U, hd, hu, hp]
    linarith
  have pair : ⟪P-d • U,S-a • D⟫ = ⟪P,S⟫ := by
    simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hus, hud, hpd]
  have h := real_inner_mul_inner_self_le (P-d • U) (S-a • D)
  rw [pair, norm, e, ← sq] at h
  have h' : d^2 * ⟪P,S⟫^2 ≤ w^2 * filtered c₀ c₁ c₂ :=
    (mul_le_of_le_one_left (sq_nonneg _) (by linarith [sq_nonneg w] : d^2 ≤ 1)).trans h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hw)
  linarith only [congrArg (fun x : ℝ => x^2) response,
    mul_le_mul_of_nonneg_left h' (sq_nonneg t)]
end Projection

/-- Square root of the total probability outside the top eigenvector. -/
def weight (x : ℝ) := √(1-exp (-x))

theorem small_seed {x : ℝ} (h : weight x ≤ 1/55) : x ≤ 1/3024 := by
  have he : 3024/3025 ≤ exp (-x) := by
    have hu : 1 - exp (-x) ≤ (1/55 : ℝ)^2 := (Real.sqrt_le_iff.mp h).2
    linarith
  have h' := mul_le_mul_of_nonneg_left he (exp_pos x).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h'
  linarith [add_one_le_exp x]

variable {X : ℕ → ℕ → ℕ → ℕ → ℝ} {t : ℕ}

theorem doubling (hb : Box X) (ht : 3 ≤ t) (h : weight (seed X t) ≤ 1/55) :
    weight (seed X (2*t)) ≤ 1/111 := by
  let n := 3 * (2*t)
  have hn : 3 ≤ n := by unfold n; omega
  have hx : X n n n t ≤ 1/112 :=
    (hb.window ht (by unfold n; omega) (by unfold n; omega)).trans
      (by linarith only [small_seed h])
  have hu : exp (X n n n t) - 1 ≤ 1/111 := by
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(X n n n t))) (exp_pos (X n n n t)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at he
    linarith only [he, mul_le_mul_of_nonneg_left hx (exp_pos (X n n n t)).le]
  have hl := sub_nonneg.mpr (one_le_exp_iff.mpr ((hb.first n n hn hn).pos n t hn ht))
  have hs : seed X (2*t) ≤ (1/111:ℝ)^2 := by
    unfold seed
    change X n n n (2*t) ≤ _
    linarith only [hb.square n t hn ht, pow_le_pow_left₀ hl hu 2, add_one_le_exp (X n n n (2*t))]
  unfold weight
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by norm_num, by linarith [add_one_le_exp (-(seed X (2*t)))]⟩

/-- A scale step of coupling width b-a. The speed estimate only has to
hold in the interior, allowing a rank-one transfer at the left endpoint. -/
theorem move (w v C : ℝ → ℝ) {a b T : ℝ} (ab : a < b)
    (hw : ContinuousOn w (Icc a b))
    (hv : ∀ x ∈ Ioo a b, HasDerivAt w (v x) x)
    (hs : ∀ x ∈ Ioo a b, 4*(v x)^2 ≤ T^2 * C x)
    (hc : ∀ x ∈ Ioo a b, (b-a)^2 * T^2 * C x ≤ 1/3025) :
    w b ≤ w a + 1/110 := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope w v ab hw hv
  have hm := mul_le_mul_of_nonneg_left (hs x hx) (sq_nonneg (b-a))
  rw [he, div_pow] at hm
  have h₀ : 0 < (b-a)^2 := by exact sq_pos_of_pos (sub_pos.mpr ab)
  have eq : (b-a)^2 * (4 * ((w b - w a)^2 / (b-a)^2)) = 4*(w b-w a)^2 := by
    field_simp
  rw [eq, ← mul_assoc] at hm
  have hh := hm.trans (hc x hx)
  by_contra! h
  have hz : (1/110 : ℝ)^2 < (w b-w a)^2 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  linarith

/-- At each step time and every spatial side double at the old action.
Only the weight recovered by changing the coupling is charged. -/
theorem refinement (Y : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ)
    (box : ∀ j, Box (Y j)) (times : ℕ → ℕ)
    (ht : ∀ j, 3 ≤ times j) (twice : ∀ j, times (j+1) = 2*times j)
    (start : weight (seed (Y 0) (times 0)) ≤ 1/55)
    (rise : ∀ j, weight (seed (Y (j+1)) (times (j+1))) ≤
      weight (seed (Y j) (times (j+1))) + 1/110) (j : ℕ) :
    seed (Y j) (times j) ≤ 1/3024 ∧ weight (seed (Y j) (times j)) ≤ 1/55 := by
  suffices weight (seed (Y j) (times j)) ≤ 1/55 from ⟨small_seed this, this⟩
  induction j with
  | zero => exact start
  | succ j ih =>
    have h := rise j
    rw [twice] at h ⊢
    linarith only [h, doubling (box j) (ht j) ih]

theorem physical (hb : Box X) (ht : 3 ≤ t) (hs : seed X t ≤ 1/3024)
    {n : ℕ} (hn : 3*t ≤ n) {a τ E : ℝ} (ha : 0 < a) (hτ : t * a ≤ τ) (hE : 0 ≤ E)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * E)^s ≤ exp (X n n n s) - 1) :
    log (27/7) / τ ≤ E := by
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hτ' : 0 < τ := lt_of_lt_of_le (mul_pos ht0 ha) hτ
  have hg := hb.gap ht (by linarith) hn (exp_pos _).le htrace
  have hl : exp (t * (-a * E)) ≤ exp (-log (27/7)) := by
    rw [exp_natCast_mul, exp_neg, exp_log (by norm_num)]
    linarith only [hs,hg]
  rw [div_le_iff₀ hτ']
  linarith only [exp_le_exp.mp hl, mul_le_mul_of_nonneg_right hτ hE]

/-- The response at a coupling point, expressed as Gram identities.
W is the square root of the total excited probability and v its slope. -/
structure Response {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U P S D : H) (W v T c₀ c₁ c₂ : ℝ) : Prop where
  thermal : ⟪U,U⟫ = 1
  top : ⟪P,P⟫ = 1
  centered : ⟪U,S⟫ = 0
  orth : ⟪U,D⟫ = 0
  blind : ⟪P,D⟫ = 0
  first : ⟪S,S⟫ = c₀
  second : ⟪S,D⟫ = c₁-c₀
  third : ⟪D,D⟫ = (c₂-4*c₁+3*c₀)/2
  pos : 0 < W
  unit : W^2 + ⟪P,U⟫^2 = 1
  change : 2*W*v = -T*⟪P,U⟫*⟪P,S⟫

/-- Compose the single-action thermal theorem, Gram projection and
mean-value theorem along a sequence of different actions. The hypothesis
on the three covariances is a separate dynamical estimate. -/
theorem along_actions {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (box : ∀ j, Box (Y j))
    (times : ℕ → ℕ) (ht : ∀ j, 3 ≤ times j) (twice : ∀ j, times (j+1) = 2*times j)
    (start : weight (seed (Y 0) (times 0)) ≤ 1/55)
    (b : ℕ → ℝ) (inc : ∀ j, b j < b (j+1))
    (w v c₀ c₁ c₂ : ℕ → ℝ → ℝ)
    (left : ∀ j, w j (b j) = weight (seed (Y j) (times (j+1))))
    (right : ∀ j, w j (b (j+1)) = weight (seed (Y (j+1)) (times (j+1))))
    (cont : ∀ j, ContinuousOn (w j) (Icc (b j) (b (j+1))))
    (diff : ∀ j, ∀ x ∈ Ioo (b j) (b (j+1)), HasDerivAt (w j) (v j x) x)
    (gram : ∀ j, ∀ x ∈ Ioo (b j) (b (j+1)), ∃ U P S D : H,
      Response U P S D (w j x) (v j x) (times (j+1)) (c₀ j x) (c₁ j x) (c₂ j x))
    (bound : ∀ j, ∀ x ∈ Ioo (b j) (b (j+1)),
      (b (j+1)-b j)^2 * (times (j+1) : ℝ)^2 *
        filtered (c₀ j x) (c₁ j x) (c₂ j x) ≤ 1/3025)
    (j n : ℕ) (hn : 3*times j ≤ n) {a τ E : ℝ}
    (ha : 0 < a) (hτ : times j * a ≤ τ) (hE : 0 ≤ E)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * E)^s ≤ exp (Y j n n n s) - 1) :
    log (27/7) / τ ≤ E := by
  apply physical (box j) (ht j) _ hn ha hτ hE htrace
  refine (refinement Y box times ht twice start ?_ j).1
  intro i
  rw [← left, ← right]
  refine move (w i) (v i) (fun x => filtered (c₀ i x) (c₁ i x) (c₂ i x))
    (T := times (i+1)) (inc i) (cont i) (diff i) ?_ (bound i)
  intro x hx
  obtain ⟨U,P,S,D,h⟩ := gram i x hx
  exact speed h.thermal h.top rfl h.centered h.orth h.blind h.first h.second h.third
    h.pos h.unit h.change

/-! ### Sharp log-convex upgrades (`ConvexBox`)

For any `ConvexBox X` (automatic for every `Thermal.Tori Z` via `Tori.convexBox`),
the spatial doubling cost drops from `27` to `125/8`, simultaneously giving:
- a **2.86× wider** coupling-step variance tolerance (`1/3025 → 1/1057`),
- a **2.78× wider** initial seed threshold (`weight ≤ 1/55 → 1/33`, `seed ≤ 1/3024 → 1/1088`),
- a strictly stronger physical mass gap (`log (17/4) / τ` at the wider threshold, and
  `log (189/16) / τ` — 1.83× sharper — at the standard `1/3024` threshold). -/

theorem small_seed_wide {x : ℝ} (h : weight x ≤ 1/33) : x ≤ 1/1088 := by
  have he : 1088/1089 ≤ exp (-x) := by
    have hu : 1 - exp (-x) ≤ (1/33 : ℝ)^2 := (Real.sqrt_le_iff.mp h).2
    linarith
  have h' := mul_le_mul_of_nonneg_left he (exp_pos x).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h'
  linarith [add_one_le_exp x]

theorem doubling_convex (hb : ConvexBox X) (ht : 3 ≤ t) (h : weight (seed X t) ≤ 1/33) :
    weight (seed X (2*t)) ≤ 1/68 := by
  let n := 3 * (2*t)
  have hn : 3 ≤ n := by unfold n; omega
  have hx : X n n n t ≤ 1/69 :=
    (hb.window ht (by unfold n; omega) (by unfold n; omega)).trans
      (by linarith only [small_seed_wide h])
  have hu : exp (X n n n t) - 1 ≤ 1/68 := by
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(X n n n t))) (exp_pos (X n n n t)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at he
    linarith only [he, mul_le_mul_of_nonneg_left hx (exp_pos (X n n n t)).le]
  have hl := sub_nonneg.mpr (one_le_exp_iff.mpr ((hb.first n n hn hn).pos n t hn ht))
  have hs : seed X (2*t) ≤ (1/68 : ℝ)^2 := by
    unfold seed
    change X n n n (2*t) ≤ _
    linarith only [hb.square n t hn ht, pow_le_pow_left₀ hl hu 2, add_one_le_exp (X n n n (2*t))]
  unfold weight
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by norm_num, by linarith [add_one_le_exp (-(seed X (2*t)))]⟩

/-- Widened scale step: `(b-a)² T² C ≤ 1/1057` (2.86× wider than `1/3025`) bounds the weight rise
by `1/65`. -/
theorem move_wide (w v C : ℝ → ℝ) {a b T : ℝ} (ab : a < b)
    (hw : ContinuousOn w (Icc a b))
    (hv : ∀ x ∈ Ioo a b, HasDerivAt w (v x) x)
    (hs : ∀ x ∈ Ioo a b, 4 * (v x)^2 ≤ T^2 * C x)
    (hc : ∀ x ∈ Ioo a b, (b - a)^2 * T^2 * C x ≤ 1/1057) :
    w b ≤ w a + 1/65 := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope w v ab hw hv
  have hm := mul_le_mul_of_nonneg_left (hs x hx) (sq_nonneg (b - a))
  rw [he, div_pow] at hm
  have h₀ : 0 < (b - a)^2 := sq_pos_of_pos (sub_pos.mpr ab)
  have eq : (b - a)^2 * (4 * ((w b - w a)^2 / (b - a)^2)) = 4 * (w b - w a)^2 := by
    field_simp
  rw [eq, ← mul_assoc] at hm
  have hh := hm.trans (hc x hx)
  by_contra! h
  have hz : (1/65 : ℝ)^2 < (w b - w a)^2 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  linarith

theorem refinement_convex (Y : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ)
    (box : ∀ j, ConvexBox (Y j)) (times : ℕ → ℕ)
    (ht : ∀ j, 3 ≤ times j) (twice : ∀ j, times (j+1) = 2 * times j)
    (start : weight (seed (Y 0) (times 0)) ≤ 1/33)
    (rise : ∀ j, weight (seed (Y (j+1)) (times (j+1))) ≤
      weight (seed (Y j) (times (j+1))) + 1/65) (j : ℕ) :
    seed (Y j) (times j) ≤ 1/1088 ∧ weight (seed (Y j) (times j)) ≤ 1/33 := by
  suffices weight (seed (Y j) (times j)) ≤ 1/33 from ⟨small_seed_wide this, this⟩
  induction j with
  | zero => exact start
  | succ j ih =>
    have h := rise j
    rw [twice] at h ⊢
    linarith only [h, doubling_convex (box j) (ht j) ih]

/-- Physical mass floor from a `ConvexBox` at the widened threshold `seed ≤ 1/1088`:
`log (17/4) / τ ≤ E` (strictly stronger than `log (27/7) / τ` at a 2.78× looser seed). -/
theorem physical_convex_wide (hb : ConvexBox X) (ht : 3 ≤ t) (hs : seed X t ≤ 1/1088)
    {n : ℕ} (hn : 3 * t ≤ n) {a τ E : ℝ} (ha : 0 < a) (hτ : t * a ≤ τ) (hE : 0 ≤ E)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * E)^s ≤ exp (X n n n s) - 1) :
    log (17/4) / τ ≤ E := by
  simpa only [show (4 / 17 : ℝ)⁻¹ = 17 / 4 by norm_num] using
    hb.physical_of (s₀ := 1/1088) (K := 16) (q := 4/17)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ht hs hn ha hτ hE htrace

/-- **1.83× sharper physical mass floor** from a `ConvexBox` at the standard `seed ≤ 1/3024`
threshold: `log (189/16) / τ ≤ E` (vs. `log (27/7) / τ`). -/
theorem physical_convex_sharp (hb : ConvexBox X) (ht : 3 ≤ t) (hs : seed X t ≤ 1/3024)
    {n : ℕ} (hn : 3 * t ≤ n) {a τ E : ℝ} (ha : 0 < a) (hτ : t * a ≤ τ) (hE : 0 ≤ E)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * E)^s ≤ exp (X n n n s) - 1) :
    log (189/16) / τ ≤ E := by
  simpa only [show (16 / 189 : ℝ)⁻¹ = 189 / 16 by norm_num] using
    hb.physical_of (s₀ := 1/3024) (K := 16) (q := 16/189)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ht hs hn ha hτ hE htrace

/-- Log-convex action-refinement composition with 2.86× wider covariance tolerance (`1/1057`),
2.78× wider initial seed (`1/33`), and strictly stronger mass gap `log (17/4) / τ ≤ E`. -/
theorem along_actions_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (box : ∀ j, ConvexBox (Y j))
    (times : ℕ → ℕ) (ht : ∀ j, 3 ≤ times j) (twice : ∀ j, times (j+1) = 2 * times j)
    (start : weight (seed (Y 0) (times 0)) ≤ 1/33)
    (b : ℕ → ℝ) (inc : ∀ j, b j < b (j+1))
    (w v c₀ c₁ c₂ : ℕ → ℝ → ℝ)
    (left : ∀ j, w j (b j) = weight (seed (Y j) (times (j+1))))
    (right : ∀ j, w j (b (j+1)) = weight (seed (Y (j+1)) (times (j+1))))
    (cont : ∀ j, ContinuousOn (w j) (Icc (b j) (b (j+1))))
    (diff : ∀ j, ∀ x ∈ Ioo (b j) (b (j+1)), HasDerivAt (w j) (v j x) x)
    (gram : ∀ j, ∀ x ∈ Ioo (b j) (b (j+1)), ∃ U P S D : H,
      Response U P S D (w j x) (v j x) (times (j+1)) (c₀ j x) (c₁ j x) (c₂ j x))
    (bound : ∀ j, ∀ x ∈ Ioo (b j) (b (j+1)),
      (b (j+1) - b j)^2 * (times (j+1) : ℝ)^2 *
        filtered (c₀ j x) (c₁ j x) (c₂ j x) ≤ 1/1057)
    (j n : ℕ) (hn : 3 * times j ≤ n) {a τ E : ℝ}
    (ha : 0 < a) (hτ : times j * a ≤ τ) (hE : 0 ≤ E)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * E)^s ≤ exp (Y j n n n s) - 1) :
    log (17/4) / τ ≤ E := by
  apply physical_convex_wide (box j) (ht j) _ hn ha hτ hE htrace
  refine (refinement_convex Y box times ht twice start ?_ j).1
  intro i
  rw [← left, ← right]
  refine move_wide (w i) (v i) (fun x => filtered (c₀ i x) (c₁ i x) (c₂ i x))
    (T := times (i+1)) (inc i) (cont i) (diff i) ?_ (bound i)
  intro x hx
  obtain ⟨U, P, S, D, h⟩ := gram i x hx
  exact speed h.thermal h.top rfl h.centered h.orth h.blind h.first h.second h.third
    h.pos h.unit h.change

end Gromov.Quantum.ThermalResponse
