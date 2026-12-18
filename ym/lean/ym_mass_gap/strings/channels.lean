module

public import ym_mass_gap.final
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Channel Independence Counterexample and Total-Family Continuum Mass Gap Corollaries

This file establishes two complementary continuum results for the Yang–Mills mass gap program:

1. **Counterexample to Single-Channel Sufficiency (`single_channel_gap_leaves_other_channels_open`)**:
   > **Important scope note**: This construction is a **counterexample to the proposed comparison**
   > ("a positive fundamental string tension `σ > 0` and/or a positive lightest scalar glueball
   > mass `m₀ > 0` alone implies a global spectral mass gap"), **NOT** a counterexample to 4D
   > quantum Yang–Mills theory!

   We construct an explicit, completely verified `ContinuumTarget.Sector` on `ChannelHilbert := ℓ²(ℕ, ℂ)`
   with vacuum `Ω = e₀`, an isolated scalar glueball channel `ψ_scalar = e₁` whose canonical
   `Vacuum.detector` spectral measure is a pure Dirac atom at any prescribed `m₀ > 0`, and an
   orthogonal gapless neutral tower `{e_{n+2}}` at energies `1 / (n + 1) → 0`. Paired with an
   independent area-law Wilson-loop functional `W R T = exp (-σ * R * T)` of any prescribed exact
   string tension `σ > 0`, the sector nevertheless has **no global mass gap** (`∀ δ, ¬ S.HasGap δ`).
   This proves rigorously why any continuum mass-gap proof must control a **total** probe family
   (such as `Final.probes Q`), rather than a single scalar channel or Wilson area law alone.

2. **Positive Continuum Corollaries via `ym_mass_gap.final` on a Total Probe Family**:
   - `continuum_gap_of_total_return_decay`: If every vector `y` in a total family `P` has sparse
     centered Euclidean return decay at a common rate `Δ > 0`, then the theory has a sharp physical
     mass `m ≥ Δ` (`∃ m, Final.AtMass Q m ∧ Δ ≤ m`).
   - `periods_linked_closed`: Sequential closedness of `Periods.Linked` via diagonal sample extraction.
   - `continuum_gap_of_flux_matched_periods`: Direct corollary of `Final.from_periods` showing that
     if approximating neutral return amplitudes `G n y t` (such as periodic `μ_∅` or flux-projected
     `μ_+` correlations whose difference vanishes via the flux-defect bound) converge at `s, s + h,
     s + 2h` to `(inner ℂ y (Q.sector.T t y)).re` for every `y ∈ Final.probes Q` and are eventually
     `Periods.Linked`, then `∃ m, Final.AtMass Q m ∧ Real.log (125 / 98) / h ≤ m`.
   - `continuum_gap_of_vanishing_flux_defect`: Direct application when periodic and flux-projected
     return amplitudes differ by a vanishing defect at `s, s + h, s + 2h`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open YMMassGap.ContinuumTarget

namespace YMMassGap.Strings

/-! ## 1. Discrete Multi-Channel Hilbert Space and Bounded Diagonal Operators -/

/-- Separable Hilbert space `ℓ²(ℕ, ℂ)` hosting the vacuum, an isolated scalar channel,
and an orthogonal tower of additional neutral channels. -/
abbrev ChannelHilbert : Type := lp (fun _ : ℕ => ℂ) 2

lemma channelHilbert_summable_norm_sq (x : ChannelHilbert) :
    Summable (fun k : ℕ => ‖x k‖ ^ 2) := by
  have h := x.2.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa using h

lemma channelHilbert_norm_sq_eq_tsum (x : ChannelHilbert) :
    ‖x‖ ^ 2 = ∑' k : ℕ, ‖x k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  simpa using h

lemma channelHilbert_memℓp_diag (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) (x : ChannelHilbert) :
    Memℓp (fun k => c k * x k) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (channelHilbert_summable_norm_sq x).of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
  have h1 : ‖c k * x k‖ ≤ ‖x k‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc k)
  have h2 : ‖c k * x k‖ ^ 2 ≤ ‖x k‖ ^ 2 := by
    gcongr
  simpa using h2

/-- Bounded diagonal multiplier on `ChannelHilbert` for any sequence `c : ℕ → ℂ` with `‖c k‖ ≤ 1`. -/
def diagMul (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) (x : ChannelHilbert) : ChannelHilbert :=
  ⟨fun k => c k * x k, channelHilbert_memℓp_diag c hc x⟩

@[simp]
lemma diagMul_apply (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) (x : ChannelHilbert) (k : ℕ) :
    diagMul c hc x k = c k * x k := rfl

lemma norm_diagMul_le (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) (x : ChannelHilbert) :
    ‖diagMul c hc x‖ ≤ ‖x‖ := by
  have hsq : ‖diagMul c hc x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [channelHilbert_norm_sq_eq_tsum, channelHilbert_norm_sq_eq_tsum]
    refine Summable.tsum_le_tsum (fun k => ?_)
      (channelHilbert_summable_norm_sq (diagMul c hc x))
      (channelHilbert_summable_norm_sq x)
    simp only [diagMul_apply, norm_mul]
    have h1 : ‖c k‖ * ‖x k‖ ≤ ‖x k‖ := mul_le_of_le_one_left (norm_nonneg _) (hc k)
    gcongr
  nlinarith [norm_nonneg (diagMul c hc x), norm_nonneg x]

lemma norm_diagMul_eq_of_unit (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ = 1) (x : ChannelHilbert) :
    ‖diagMul c (fun k => (hc k).le) x‖ = ‖x‖ := by
  have hsq : ‖diagMul c (fun k => (hc k).le) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [channelHilbert_norm_sq_eq_tsum, channelHilbert_norm_sq_eq_tsum]
    refine tsum_congr fun k => ?_
    simp [diagMul_apply, hc k]
  nlinarith [norm_nonneg (diagMul c (fun k => (hc k).le) x), norm_nonneg x]

/-- Linear map version of `diagMul`. -/
def diagMulLinear (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) : ChannelHilbert →ₗ[ℂ] ChannelHilbert where
  toFun := diagMul c hc
  map_add' x y := by
    ext k
    simp [diagMul_apply, mul_add]
  map_smul' a x := by
    ext k
    simp [diagMul_apply]
    ring

/-- Continuous linear map version of `diagMul` (a contraction). -/
def diagMulCLM (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) : ChannelHilbert →L[ℂ] ChannelHilbert :=
  (diagMulLinear c hc).mkContinuous 1 fun x => by
    simpa [diagMulLinear] using norm_diagMul_le c hc x

@[simp]
lemma diagMulCLM_apply (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) (x : ChannelHilbert) (k : ℕ) :
    diagMulCLM c hc x k = c k * x k := rfl

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hjs ih =>
    have hj : Continuous (f j) := hf j (Finset.mem_insert_self j s)
    have hs : Continuous (fun a => ∑ i ∈ s, f i a) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hjs]
    exact continuous_add.comp (hj.prodMk hs)

/-- Strong continuity of any uniformly contractive diagonal multiplier family via
finite truncation and uniform tail domination on `ℓ²(ℕ, ℂ)`. -/
lemma continuous_diagMul {α : Type*} [TopologicalSpace α]
    (c : α → ℕ → ℂ) (hc : ∀ a k, ‖c a k‖ ≤ 1)
    (hcont : ∀ k, Continuous (fun a => c a k)) (x : ChannelHilbert) :
    Continuous (fun a => diagMul (c a) (hc a) x) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun a => ‖diagMul (c a) (hc a) x - diagMul (c a₀) (hc a₀) x‖ ^ 2)
      (𝓝 a₀) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hdom : Summable (fun k : ℕ => 4 * ‖x k‖ ^ 2) :=
      (channelHilbert_summable_norm_sq x).mul_left 4
    have hpt : ∀ a k, ‖(c a k - c a₀ k) * x k‖ ^ 2 ≤ 4 * ‖x k‖ ^ 2 := by
      intro a k
      rw [norm_mul, mul_pow]
      have hdiff : ‖c a k - c a₀ k‖ ≤ 2 := by
        calc ‖c a k - c a₀ k‖ ≤ ‖c a k‖ + ‖c a₀ k‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hc a k) (hc a₀ k)
          _ = 2 := by norm_num
      have hdiff2 : ‖c a k - c a₀ k‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (c a k - c a₀ k)]
      exact mul_le_mul_of_nonneg_right hdiff2 (sq_nonneg _)
    have htail_lim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, 4 * ‖x k‖ ^ 2)
        atTop (𝓝 (∑' k : ℕ, 4 * ‖x k‖ ^ 2)) :=
      hdom.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 2) (half_pos hε)
    have htail_lt : (∑' k : ℕ, 4 * ‖x (k + N)‖ ^ 2) < ε / 2 := by
      have hsplit := hdom.sum_add_tsum_nat_add N
      have hdist := hN N le_rfl
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have hfin_cont : Continuous (fun a => ∑ k ∈ Finset.range N, ‖(c a k - c a₀ k) * x k‖ ^ 2) := by
      refine continuous_sum_finset (Finset.range N) (fun k a => ‖(c a k - c a₀ k) * x k‖ ^ 2) ?_
      intro k _
      have hk := hcont k
      fun_prop
    have hfin_zero : (∑ k ∈ Finset.range N, ‖(c a₀ k - c a₀ k) * x k‖ ^ 2) = 0 := by simp
    have hfin_ev : ∀ᶠ a in 𝓝 a₀,
        (∑ k ∈ Finset.range N, ‖(c a k - c a₀ k) * x k‖ ^ 2) < ε / 2 := by
      have ht : Tendsto (fun a => ∑ k ∈ Finset.range N, ‖(c a k - c a₀ k) * x k‖ ^ 2)
          (𝓝 a₀) (𝓝 0) := by
        simpa [hfin_zero] using hfin_cont.tendsto a₀
      exact ht.eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [hfin_ev] with a ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), channelHilbert_norm_sq_eq_tsum]
    have hsum_a : Summable (fun k : ℕ => ‖(c a k - c a₀ k) * x k‖ ^ 2) :=
      hdom.of_nonneg_of_le (fun _ => sq_nonneg _) (hpt a)
    have heq : (∑' k : ℕ, ‖(diagMul (c a) (hc a) x - diagMul (c a₀) (hc a₀) x) k‖ ^ 2) =
        ∑' k : ℕ, ‖(c a k - c a₀ k) * x k‖ ^ 2 := by
      refine tsum_congr fun k => ?_
      change ‖c a k * x k - c a₀ k * x k‖ ^ 2 = ‖(c a k - c a₀ k) * x k‖ ^ 2
      rw [sub_mul]
    rw [heq, ← hsum_a.sum_add_tsum_nat_add N]
    have htail_le : (∑' k : ℕ, ‖(c a (k + N) - c a₀ (k + N)) * x (k + N)‖ ^ 2) ≤
        ∑' k : ℕ, 4 * ‖x (k + N)‖ ^ 2 :=
      Summable.tsum_le_tsum (fun k => hpt a (k + N))
        ((summable_nat_add_iff N).mpr hsum_a)
        ((summable_nat_add_iff N).mpr hdom)
    linarith
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-! ## 2. Explicit Multi-Channel Continuum Sector `multiChannelSector` -/

/-- Discrete energy spectrum on `ℕ`:
- `0 ↦ 0` (unique vacuum),
- `1 ↦ m₀` (isolated scalar glueball channel with prescribed mass `m₀ > 0`),
- `n + 2 ↦ 1 / (n + 1)` (orthogonal gapless neutral tower accumulating at `0`). -/
def channelEnergy (m₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => m₀
  | n + 2 => 1 / ((n : ℝ) + 1)

lemma channelEnergy_nonneg {m₀ : ℝ} (hm₀ : 0 < m₀) (k : ℕ) : 0 ≤ channelEnergy m₀ k := by
  cases k with
  | zero => simp [channelEnergy]
  | succ k =>
    cases k with
    | zero => exact hm₀.le
    | succ n => simp [channelEnergy]; positivity

lemma channelEnergy_pos_of_ne_zero {m₀ : ℝ} (hm₀ : 0 < m₀) {k : ℕ} (hk : k ≠ 0) :
    0 < channelEnergy m₀ k := by
  cases k with
  | zero => exact (hk rfl).elim
  | succ k =>
    cases k with
    | zero => exact hm₀
    | succ n => simp [channelEnergy]; positivity

lemma channelEnergy_eq_zero_iff {m₀ : ℝ} (hm₀ : 0 < m₀) (k : ℕ) :
    channelEnergy m₀ k = 0 ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk
    exact (channelEnergy_pos_of_ne_zero hm₀ hk).ne' h
  · rintro rfl; rfl

/-- Zero-spatial-momentum four-vector `(E, 0, 0, 0) ∈ ℝ⁴`. -/
def energyVec (E : ℝ) : ContinuumTarget.X := fun i => if i = 0 then E else 0

@[simp]
lemma energyVec_zero (E : ℝ) : energyVec E 0 = E := by simp [energyVec]

lemma mink_energyVec (E : ℝ) (a : ContinuumTarget.X) :
    ContinuumTarget.mink (energyVec E) a = E * a 0 := by
  unfold ContinuumTarget.mink ContinuumTarget.sign energyVec
  rw [Finset.sum_eq_single (0 : ContinuumTarget.Index)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma forward_energyVec {E : ℝ} (hE : 0 ≤ E) : ContinuumTarget.Forward (energyVec E) := by
  refine ⟨by simp [energyVec, hE], ?_⟩
  rw [mink_energyVec, energyVec_zero]
  exact mul_self_nonneg E

/-- Vacuum unit vector `e₀ ∈ ChannelHilbert`. -/
def channelVac : ChannelHilbert := lp.single 2 (0 : ℕ) (1 : ℂ)

lemma channelVac_norm : ‖channelVac‖ = 1 := by
  simp [channelVac, lp.norm_single]

lemma inner_channelVac (x : ChannelHilbert) : inner ℂ channelVac x = x 0 := by
  simp [channelVac, lp.inner_single_left]

/-- Diagonal phase factor for real-time translation by `a : X`. -/
def channelPhase (m₀ : ℝ) (a : ContinuumTarget.X) (k : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((channelEnergy m₀ k * a 0 : ℝ) : ℂ))

lemma norm_channelPhase (m₀ : ℝ) (a : ContinuumTarget.X) (k : ℕ) :
    ‖channelPhase m₀ a k‖ = 1 := by
  unfold channelPhase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Unitary spacetime translation representation `U(a)` acting diagonally on `ChannelHilbert`. -/
def channelU (m₀ : ℝ) (a : ContinuumTarget.X) : ChannelHilbert ≃ₗᵢ[ℂ] ChannelHilbert where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap
      (diagMulLinear (channelPhase m₀ a) (fun k => (norm_channelPhase m₀ a k).le))
      (diagMulLinear (channelPhase m₀ (-a)) (fun k => (norm_channelPhase m₀ (-a) k).le))
      (by
        ext x k
        simp only [LinearMap.comp_apply, LinearMap.id_apply, diagMulLinear, LinearMap.coe_mk,
          AddHom.coe_mk, diagMul_apply, channelPhase, Pi.neg_apply]
        rw [← mul_assoc, ← Complex.exp_add]
        have h0 : Complex.I * ((channelEnergy m₀ k * a 0 : ℝ) : ℂ) +
            Complex.I * ((channelEnergy m₀ k * -a 0 : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero, one_mul])
      (by
        ext x k
        simp only [LinearMap.comp_apply, LinearMap.id_apply, diagMulLinear, LinearMap.coe_mk,
          AddHom.coe_mk, diagMul_apply, channelPhase, Pi.neg_apply]
        rw [← mul_assoc, ← Complex.exp_add]
        have h0 : Complex.I * ((channelEnergy m₀ k * -a 0 : ℝ) : ℂ) +
            Complex.I * ((channelEnergy m₀ k * a 0 : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero, one_mul])
  norm_map' x := norm_diagMul_eq_of_unit (channelPhase m₀ a) (norm_channelPhase m₀ a) x

@[simp]
lemma channelU_apply (m₀ : ℝ) (a : ContinuumTarget.X) (x : ChannelHilbert) (k : ℕ) :
    channelU m₀ a x k = channelPhase m₀ a k * x k := rfl

/-- Diagonal Euclidean damping factor `exp (-E_k * max t 0)` (bounded by `1` for all `t : ℝ`). -/
def channelDecay (m₀ : ℝ) (t : ℝ) (k : ℕ) : ℂ :=
  ((Real.exp (-channelEnergy m₀ k * max t 0) : ℝ) : ℂ)

lemma norm_channelDecay_le_one {m₀ : ℝ} (hm₀ : 0 < m₀) (t : ℝ) (k : ℕ) :
    ‖channelDecay m₀ t k‖ ≤ 1 := by
  unfold channelDecay
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (channelEnergy_nonneg hm₀ k)) (le_max_right _ _)

/-- Euclidean contraction semigroup `T(t)` on `ChannelHilbert`. -/
def channelT (m₀ : ℝ) (hm₀ : 0 < m₀) (t : ℝ) : ChannelHilbert →L[ℂ] ChannelHilbert :=
  diagMulCLM (channelDecay m₀ t) (norm_channelDecay_le_one hm₀ t)

@[simp]
lemma channelT_apply (m₀ : ℝ) (hm₀ : 0 < m₀) (t : ℝ) (x : ChannelHilbert) (k : ℕ) :
    channelT m₀ hm₀ t x k = channelDecay m₀ t k * x k := rfl

/-- Discrete joint energy-momentum spectral measure `law x` on `ℝ⁴`. -/
def channelLaw (m₀ : ℝ) (x : ChannelHilbert) : Measure ContinuumTarget.X :=
  Measure.sum fun k : ℕ =>
    ENNReal.ofReal (‖x k‖ ^ 2) • Measure.dirac (energyVec (channelEnergy m₀ k))

/-- Fully verified `ContinuumTarget.Sector` on `ChannelHilbert` with vacuum `e₀`,
isolated scalar glueball channel `e₁` at prescribed mass `m₀ > 0`, and an orthogonal
gapless neutral tower `{e_{n+2}}` at energies `1 / (n + 1) → 0`. -/
def multiChannelSector (m₀ : ℝ) (hm₀ : 0 < m₀) : ContinuumTarget.Sector ChannelHilbert where
  Ω := channelVac
  unit := channelVac_norm
  U := channelU m₀
  u_zero x := by
    ext k
    simp [channelU_apply, channelPhase]
  u_add a b x := by
    ext k
    simp only [channelU_apply, channelPhase, Pi.add_apply]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  u_cont x := by
    have hcont : ∀ k : ℕ, Continuous (fun a : ContinuumTarget.X => channelPhase m₀ a k) := fun k => by
      unfold channelPhase
      have h0 : Continuous (fun a : ContinuumTarget.X => a 0) := continuous_apply 0
      fun_prop
    exact continuous_diagMul (channelPhase m₀) (fun a k => (norm_channelPhase m₀ a k).le) hcont x
  u_vac a := by
    ext k
    simp only [channelU_apply, channelVac, lp.coeFn_single]
    by_cases hk : k = 0
    · subst hk
      simp [channelPhase, channelEnergy]
    · simp [Pi.single_eq_of_ne hk]
  law := channelLaw m₀
  finite x := by
    constructor
    unfold channelLaw
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) (channelHilbert_summable_norm_sq x)]
    exact ENNReal.ofReal_lt_top
  cone x := by
    have hmeas_fwd : MeasurableSet {p : ContinuumTarget.X | ContinuumTarget.Forward p} := by
      have h1 : Continuous (fun p : ContinuumTarget.X => p 0) := continuous_apply 0
      have h2 : Continuous (fun p : ContinuumTarget.X => ContinuumTarget.mink p p) := by
        unfold ContinuumTarget.mink
        refine continuous_sum_finset Finset.univ
          (fun i (p : ContinuumTarget.X) => ContinuumTarget.sign i * p i * p i) ?_
        intro i _
        have hi : Continuous (fun p : ContinuumTarget.X => p i) := continuous_apply i
        fun_prop
      exact (isClosed_le continuous_const h1).measurableSet.inter
        (isClosed_le continuous_const h2).measurableSet
    have hmeas_not : MeasurableSet {p : ContinuumTarget.X | ¬ ContinuumTarget.Forward p} :=
      hmeas_fwd.compl
    rw [ae_iff]
    unfold channelLaw
    rw [Measure.sum_apply _ hmeas_not]
    refine tsum_eq_zero_iff.mpr fun k => ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas_not]
    have hf : energyVec (channelEnergy m₀ k) ∉ {p : ContinuumTarget.X | ¬ ContinuumTarget.Forward p} := by
      simp [forward_energyVec (channelEnergy_nonneg hm₀ k)]
    simp [hf]
  atom x := by
    have hmeas : MeasurableSet {p : ContinuumTarget.X | p 0 = 0} :=
      (isClosed_eq (continuous_apply 0) continuous_const).measurableSet
    unfold Measure.real channelLaw
    rw [Measure.sum_apply _ hmeas, tsum_eq_single (0 : ℕ)]
    · simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas,
        mem_ofPred_eq, energyVec_zero, channelEnergy, indicator_of_mem, Pi.one_apply, mul_one,
        ENNReal.toReal_ofReal (sq_nonneg _), inner_channelVac]
    · intro k hk
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas]
      have hne : energyVec (channelEnergy m₀ k) ∉ {p : ContinuumTarget.X | p 0 = 0} := by
        simp [energyVec_zero, (channelEnergy_pos_of_ne_zero hm₀ hk).ne']
      simp [hne]
  fourier x a := by
    unfold channelLaw
    rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun k => ?_
    rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mink_energyVec]
    simp only [channelU_apply, channelPhase, RCLike.inner_apply, Complex.ofReal_pow]
    rw [mul_assoc, Complex.mul_conj', mul_comm]
  T := channelT m₀ hm₀
  t_zero := by
    ext x k
    simp [channelT_apply, channelDecay]
  t_add {s t} hs ht := by
    ext x k
    simp only [ContinuousLinearMap.comp_apply, channelT_apply, channelDecay,
      max_eq_left (add_nonneg hs ht), max_eq_left hs, max_eq_left ht]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, mul_add]
  t_cont x := by
    have hcont : ∀ k : ℕ, Continuous (fun t : ℝ => channelDecay m₀ t k) := fun k => by
      unfold channelDecay
      fun_prop
    exact (continuous_diagMul (channelDecay m₀) (norm_channelDecay_le_one hm₀) hcont x).continuousOn
  t_vac {t} _ := by
    ext k
    simp only [channelT_apply, channelVac, lp.coeFn_single]
    by_cases hk : k = 0
    · subst hk
      simp [channelDecay, channelEnergy]
    · simp [Pi.single_eq_of_ne hk]
  t_symm {t} _ x y := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun k => ?_
    simp only [channelT_apply, channelDecay, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  laplace x {t} ht := by
    unfold channelLaw
    rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
    rw [lp.inner_eq_tsum]
    have hsum : Summable (fun k : ℕ => inner ℂ (x k) (channelT m₀ hm₀ t x k)) :=
      lp.summable_inner x (channelT m₀ hm₀ t x)
    have hre : (∑' k : ℕ, inner ℂ (x k) (channelT m₀ hm₀ t x k)).re =
        ∑' k : ℕ, (inner ℂ (x k) (channelT m₀ hm₀ t x k)).re :=
      Complex.reCLM.map_tsum hsum
    rw [hre]
    refine tsum_congr fun k => ?_
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, energyVec_zero]
    simp only [channelT_apply, channelDecay, max_eq_left ht, RCLike.inner_apply]
    have hterm : ((Real.exp (-channelEnergy m₀ k * t) : ℝ) : ℂ) * x k * starRingEnd ℂ (x k) =
        ((‖x k‖ ^ 2 * Real.exp (-channelEnergy m₀ k * t) : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
    rw [hterm, Complex.ofReal_re]

lemma multiChannelSector_inner_vac (m₀ : ℝ) (hm₀ : 0 < m₀) (x : ChannelHilbert) :
    inner ℂ (multiChannelSector m₀ hm₀).Ω x = x 0 :=
  inner_channelVac x

lemma multiChannelSector_law_single (m₀ : ℝ) (hm₀ : 0 < m₀) (k : ℕ) :
    (multiChannelSector m₀ hm₀).law (lp.single 2 k (1 : ℂ)) =
      Measure.dirac (energyVec (channelEnergy m₀ k)) := by
  ext s hs
  change channelLaw m₀ (lp.single 2 k (1 : ℂ)) s = _
  unfold channelLaw
  rw [Measure.sum_apply _ hs, tsum_eq_single k]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

/-! ## 3. Counterexample to Single-Channel and String-Tension Sufficiency -/

/-- Exact sharp area-law string tension `σ > 0` for a rectangular Wilson-loop functional
`W : ℝ → ℝ → ℝ`: `W` satisfies the exact log-area identity `-log (W R T) / (R * T) = σ` on all
positive rectangles `(R, T)`, and `σ` is the exact least upper bound (`IsLUB`) of all area-law
decay rates over integer rectangles `(R, T) ∈ ℕ × ℕ` with `R, T ≥ 1`. -/
def HasExactAreaLaw (W : ℝ → ℝ → ℝ) (σ : ℝ) : Prop :=
  0 < σ ∧
  (∀ R T : ℝ, 0 < R → 0 < T → -Real.log (W R T) / (R * T) = σ) ∧
  IsLUB {c : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ R T : ℕ, 1 ≤ R → 1 ≤ T →
    |W (R : ℝ) (T : ℝ)| ≤ C * Real.exp (-c * (R : ℝ) * (T : ℝ))} σ

/-- The pure area-law Wilson-loop functional `W R T = exp (-σ * R * T)` has exact sharp
string tension `σ > 0`. -/
theorem exp_area_hasExactAreaLaw {σ : ℝ} (hσ : 0 < σ) :
    HasExactAreaLaw (fun R T => Real.exp (-σ * R * T)) σ := by
  refine ⟨hσ, ?_, ?_⟩
  · intro R T hR hT
    rw [Real.log_exp]
    have hRT : R * T ≠ 0 := (mul_pos hR hT).ne'
    field_simp
  · refine IsGreatest.isLUB ⟨⟨1, one_pos, fun R T _ _ => ?_⟩, ?_⟩
    · rw [abs_of_pos (Real.exp_pos _), one_mul]
    · rintro c ⟨C, hC, hbound⟩
      by_contra hlt
      push Not at hlt
      have hdiff : 0 < c - σ := sub_pos.mpr hlt
      obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (C / (c - σ)))
      have hN1 : 1 ≤ N := by
        have h1 : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
        exact_mod_cast h1.le
      have hNC : C < (c - σ) * (N : ℝ) := by
        have h2 : C / (c - σ) < (N : ℝ) := (le_max_right _ _).trans_lt hN
        rwa [div_lt_iff₀ hdiff, mul_comm] at h2
      have hb := hbound 1 N le_rfl hN1
      rw [abs_of_pos (Real.exp_pos _)] at hb
      have hexp : Real.exp ((c - σ) * (N : ℝ)) ≤ C := by
        have hpos : 0 < Real.exp (-c * ((1 : ℕ) : ℝ) * (N : ℝ)) := Real.exp_pos _
        have hdiv := (div_le_iff₀ hpos).mpr hb
        rw [← Real.exp_sub] at hdiv
        have harg : -σ * ((1 : ℕ) : ℝ) * (N : ℝ) - -c * ((1 : ℕ) : ℝ) * (N : ℝ) =
            (c - σ) * (N : ℝ) := by
          push_cast; ring
        rwa [harg] at hdiv
      have hgrow : (c - σ) * (N : ℝ) + 1 ≤ Real.exp ((c - σ) * (N : ℝ)) :=
        Real.add_one_le_exp _
      linarith

/-- Despite the isolated scalar glueball mass `m₀ > 0`, `multiChannelSector m₀ hm₀` has no global
mass gap at any threshold `δ : ℝ`. -/
theorem multiChannelSector_no_gap {m₀ : ℝ} (hm₀ : 0 < m₀) :
    ∀ δ : ℝ, ¬ (multiChannelSector m₀ hm₀).HasGap δ := by
  intro δ hgap
  obtain ⟨hδ, hspec⟩ := hgap
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let φ : ChannelHilbert := lp.single 2 (n + 2) (1 : ℂ)
  have horth : inner ℂ (multiChannelSector m₀ hm₀).Ω φ = 0 := by
    rw [multiChannelSector_inner_vac]
    simp [φ]
  have hae := hspec φ horth
  rw [multiChannelSector_law_single m₀ hm₀ (n + 2),
    ae_dirac_iff (isClosed_le continuous_const (continuous_apply 0)).measurableSet] at hae
  simp only [energyVec_zero, channelEnergy] at hae
  linarith

/-- Equivalently, `multiChannelSector m₀ hm₀` has no open spectral gap `(0, δ)`. -/
theorem multiChannelSector_no_openGap {m₀ : ℝ} (hm₀ : 0 < m₀) :
    ∀ δ : ℝ, ¬ (multiChannelSector m₀ hm₀).OpenGap δ := fun δ h =>
  multiChannelSector_no_gap hm₀ δ (((multiChannelSector m₀ hm₀).gap_iff_open).mpr h)

/-- **Counterexample to Single-Channel Sufficiency (NOT a counterexample to 4D Yang–Mills!)**:

This theorem refutes the proposed comparison claim that a positive fundamental string tension
`σ > 0` and/or a positive lightest scalar glueball mass `m₀ > 0` in a single channel alone suffices
to imply a global mass gap in a continuum `ContinuumTarget.Sector`. It does **not** contradict 4D
Yang–Mills having a mass gap; rather, it demonstrates why any rigorous continuum mass-gap proof
must bound a **total** family of probes across all neutral channels.

For every prescribed scalar mass `m₀ > 0` and every prescribed string tension `σ > 0`:
1. The scalar state `ψ_scalar = e₁` in `S := multiChannelSector m₀ hm₀` is already vacuum-centered
   (`S.center ψ_scalar = ψ_scalar`) and nonzero (`hψ : S.center ψ_scalar ≠ 0`).
2. Its canonical `Vacuum.detector S hψ` has exact isolated particle mass `m₀ > 0`, with spectral
   measure equal to a pure unit Dirac atom at `m₀` (`μ {m₀} = 1`, `μ (Iio m₀) = 0`, `μ (Ioi m₀) = 0`).
3. Independently, the Wilson-loop functional `W R T = exp (-σ * R * T)` has exact sharp string
   tension `σ > 0`.
4. Yet `S` has **no global mass gap** at any threshold `δ : ℝ` (`∀ δ, ¬ S.HasGap δ`). -/
theorem single_channel_gap_leaves_other_channels_open
    {m₀ σ : ℝ} (hm₀ : 0 < m₀) (hσ : 0 < σ) :
    let S := multiChannelSector m₀ hm₀
    let ψ_scalar : ChannelHilbert := lp.single 2 (1 : ℕ) (1 : ℂ)
    let W : ℝ → ℝ → ℝ := fun R T => Real.exp (-σ * R * T)
    S.center ψ_scalar = ψ_scalar ∧
    (∃ hψ : S.center ψ_scalar ≠ 0,
      (Vacuum.detector S hψ).edge = m₀ ∧
      (Vacuum.detector S hψ).μ {m₀} = 1 ∧
      (Vacuum.detector S hψ).μ (Set.Iio m₀) = 0 ∧
      (Vacuum.detector S hψ).μ (Set.Ioi m₀) = 0) ∧
    HasExactAreaLaw W σ ∧
    (∀ δ : ℝ, ¬ S.HasGap δ) := by
  intro S ψ_scalar W
  have horth : inner ℂ S.Ω ψ_scalar = 0 := by
    rw [multiChannelSector_inner_vac]
    simp [ψ_scalar]
  have hcenter : S.center ψ_scalar = ψ_scalar := by
    simp [ContinuumTarget.Sector.center, horth]
  have hψ : S.center ψ_scalar ≠ 0 := by
    rw [hcenter]
    intro h0
    have h1 := congrArg (fun v : ChannelHilbert => v 1) h0
    simp [ψ_scalar] at h1
  have hlaw : S.law (S.center ψ_scalar) = Measure.dirac (energyVec m₀) := by
    rw [hcenter]
    simpa [channelEnergy] using multiChannelSector_law_single m₀ hm₀ 1
  have hμ : (Vacuum.detector S hψ).μ = Measure.dirac m₀ := by
    change (S.law (S.center ψ_scalar)).map (fun p : ContinuumTarget.X => p 0) = Measure.dirac m₀
    rw [hlaw]
    ext s hs
    rw [Measure.map_apply (measurable_pi_apply 0) hs, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ ((measurable_pi_apply 0) hs)]
    classical
    simp only [Set.indicator_apply, Set.mem_preimage, energyVec_zero, Pi.one_apply]
  have hbounds : Vacuum.bounds S ψ_scalar = Set.Iic m₀ := by
    ext r
    simp only [Vacuum.bounds, hlaw, mem_ofPred_eq, mem_Iic]
    rw [ae_dirac_iff (isClosed_le continuous_const (continuous_apply 0)).measurableSet]
    simp [energyVec_zero]
  have hedge : (Vacuum.detector S hψ).edge = m₀ := by
    change sSup (Vacuum.bounds S ψ_scalar) = m₀
    rw [hbounds, csSup_Iic]
  refine ⟨hcenter, ⟨hψ, hedge, ?_, ?_, ?_⟩, exp_area_hasExactAreaLaw hσ,
    multiChannelSector_no_gap hm₀⟩
  · rw [hμ, Measure.dirac_apply' _ (measurableSet_singleton m₀)]
    simp
  · rw [hμ, Measure.dirac_apply' _ measurableSet_Iio]
    simp
  · rw [hμ, Measure.dirac_apply' _ measurableSet_Ioi]
    simp

/-! ## 4. Positive Continuum Corollaries on a Total Probe Family -/

/-- **Positive Continuum Mass Gap from Total-Family Sparse Return Decay**:
Given any continuum theory `Q : ContinuumTarget.Theory R`, any **total** family `P : Set Q.H`
(`Dense (Submodule.span ℂ P : Set Q.H)`), and a common rate `Δ > 0`, if every `y ∈ P` exhibits
sparse centered Euclidean return decay at rate `Δ` (`Q.sector.Sparse (Q.sector.center y) Δ`),
then `Q` has a sharp physical mass `m` bounded below by `Δ`. -/
theorem continuum_gap_of_total_return_decay {g : Gauge} {R : Reference g}
    (Q : ContinuumTarget.Theory R) {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H)) {Δ : ℝ} (hΔ : 0 < Δ)
    (hdecay : ∀ y ∈ P, ∃ C : ℝ, ∀ R₀ : ℝ, ∃ t : ℝ, R₀ ≤ t ∧
      (inner ℂ (Q.sector.center y) (Q.sector.T t (Q.sector.center y))).re ≤
        Real.exp (-Δ * t) * C) :
    ∃ m : ℝ, Final.AtMass Q m ∧ Δ ≤ m := by
  have hgap : Q.sector.HasGap Δ := (Q.sector.gap_iff_total hd).mpr ⟨hΔ, hdecay⟩
  exact Final.lower_bound Q (Q.sector.gap_iff_open.mp hgap)

/-- Sequential closedness of `Periods.Linked`: if `(a_n, b_n) → (a, b)` and eventually
`Periods.Linked (a_n) (b_n)`, then `Periods.Linked a b` (by diagonal extraction of
`Periods.Sample`). -/
theorem periods_linked_closed {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hlink : ∀ᶠ n in atTop, Periods.Linked (a n) (b n)) :
    Periods.Linked a₀ b₀ := by
  rw [Filter.eventually_atTop] at hlink
  obtain ⟨N₀, hN₀⟩ := hlink
  have hpick : ∀ m : ℕ, ∃ S : Periods.Sample,
      |(S.A 0 - S.A 1) - a (m + N₀)| < 1 / ((m : ℝ) + 1) ∧
      |(S.A 1 - S.A 2) - b (m + N₀)| < 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨P, hP0, hP1⟩ := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
    have hε : 0 < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hP0 (1 / ((m : ℝ) + 1)) hε
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hP1 (1 / ((m : ℝ) + 1)) hε
    refine ⟨P (max K₀ K₁), ?_, ?_⟩
    · simpa only [Real.dist_eq] using hK₀ (max K₀ K₁) (le_max_left _ _)
    · simpa only [Real.dist_eq] using hK₁ (max K₀ K₁) (le_max_right _ _)
  choose Q hQ0 hQ1 using hpick
  refine ⟨Q, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have ha_shift : Tendsto (fun m : ℕ => a (m + N₀)) atTop (𝓝 a₀) :=
      ha.comp (tendsto_add_atTop_nat N₀)
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp ha_shift (ε / 2) (half_pos hε)
    obtain ⟨M₂, hM₂⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨max M₁ M₂, fun m hm => ?_⟩
    rw [Real.dist_eq]
    have h1 : |((Q m).A 0 - (Q m).A 1) - a (m + N₀)| < ε / 2 := by
      have hm2 : (M₂ : ℝ) + 1 ≤ (m : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (le_of_max_le_right hm) 1
      have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / ((M₂ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hm2
      exact (hQ0 m).trans (hdiv.trans_lt hM₂)
    have h2 : |a (m + N₀) - a₀| < ε / 2 := by
      simpa [Real.dist_eq] using hM₁ m (le_of_max_le_left hm)
    calc |((Q m).A 0 - (Q m).A 1) - a₀|
        = |(((Q m).A 0 - (Q m).A 1) - a (m + N₀)) + (a (m + N₀) - a₀)| := by congr 1; ring
      _ ≤ |((Q m).A 0 - (Q m).A 1) - a (m + N₀)| + |a (m + N₀) - a₀| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hb_shift : Tendsto (fun m : ℕ => b (m + N₀)) atTop (𝓝 b₀) :=
      hb.comp (tendsto_add_atTop_nat N₀)
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hb_shift (ε / 2) (half_pos hε)
    obtain ⟨M₂, hM₂⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨max M₁ M₂, fun m hm => ?_⟩
    rw [Real.dist_eq]
    have h1 : |((Q m).A 1 - (Q m).A 2) - b (m + N₀)| < ε / 2 := by
      have hm2 : (M₂ : ℝ) + 1 ≤ (m : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (le_of_max_le_right hm) 1
      have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / ((M₂ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hm2
      exact (hQ1 m).trans (hdiv.trans_lt hM₂)
    have h2 : |b (m + N₀) - b₀| < ε / 2 := by
      simpa [Real.dist_eq] using hM₁ m (le_of_max_le_left hm)
    calc |((Q m).A 1 - (Q m).A 2) - b₀|
        = |(((Q m).A 1 - (Q m).A 2) - b (m + N₀)) + (b (m + N₀) - b₀)| := by congr 1; ring
      _ ≤ |((Q m).A 1 - (Q m).A 2) - b (m + N₀)| + |b (m + N₀) - b₀| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

/-- **Positive Continuum Mass Gap from Flux-Matched Approximating Three-Period Amplitudes**:
Direct corollary of `Final.from_periods` (`ym_mass_gap.final`).

Given a continuum theory `Q`, starting separation `s ≥ 0`, positive step `h > 0`, and approximating
neutral return amplitudes `G : ℕ → Q.H → ℝ → ℝ` (for instance, periodic `μ_∅` or flux-projected
`μ_+` lattice correlations whose difference vanishes via `|μ_∅ - μ_+| ≤ 3 √Q_∅ √(Z_- / Z_+)`):
if for every `y ∈ Final.probes Q`, `G n y t` converges at `t ∈ {s, s + h, s + 2 * h}` to
`(inner ℂ y (Q.sector.T t y)).re` and the discrete differences are eventually `Periods.Linked`,
then `Q` has a sharp physical mass `m ≥ Real.log (125 / 98) / h`. -/
theorem continuum_gap_of_flux_matched_periods {g : Gauge} {R : Reference g}
    (Q : ContinuumTarget.Theory R) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (G : ℕ → Q.H → ℝ → ℝ)
    (h0 : ∀ y ∈ Final.probes Q,
      Tendsto (fun n => G n y s) atTop (𝓝 (inner ℂ y (Q.sector.T s y)).re))
    (h1 : ∀ y ∈ Final.probes Q,
      Tendsto (fun n => G n y (s + h)) atTop (𝓝 (inner ℂ y (Q.sector.T (s + h) y)).re))
    (h2 : ∀ y ∈ Final.probes Q,
      Tendsto (fun n => G n y (s + 2 * h)) atTop (𝓝 (inner ℂ y (Q.sector.T (s + 2 * h) y)).re))
    (hlink : ∀ y ∈ Final.probes Q, ∀ᶠ n in atTop,
      Periods.Linked (G n y s - G n y (s + h)) (G n y (s + h) - G n y (s + 2 * h))) :
    ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125 / 98) / h ≤ m := by
  refine Final.from_periods Q hs hh fun y hy => ?_
  have hloss0 : Tendsto (fun n => G n y s - G n y (s + h)) atTop
      (𝓝 (Periods.loss Q.sector y h s)) :=
    (h0 y hy).sub (h1 y hy)
  have hloss1 : Tendsto (fun n => G n y (s + h) - G n y (s + 2 * h)) atTop
      (𝓝 (Periods.loss Q.sector y h (s + h))) := by
    have heq : s + h + h = s + 2 * h := by ring
    simpa only [Periods.loss, SelfRotor.diag, heq] using (h1 y hy).sub (h2 y hy)
  exact periods_linked_closed hloss0 hloss1 (hlink y hy)

/-- Companion corollary for a flux-projected correlation family `G_proj` (e.g. `μ_+`) matched to
periodic transfer amplitudes `G_per` (e.g. `μ_∅`) whose flux defect `|G_per - G_proj|` vanishes
at `s, s + h, s + 2 * h`. -/
theorem continuum_gap_of_vanishing_flux_defect {g : Gauge} {R : Reference g}
    (Q : ContinuumTarget.Theory R) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (G_per G_proj : ℕ → Q.H → ℝ → ℝ)
    (hproj0 : ∀ y ∈ Final.probes Q,
      Tendsto (fun n => G_proj n y s) atTop (𝓝 (inner ℂ y (Q.sector.T s y)).re))
    (hproj1 : ∀ y ∈ Final.probes Q,
      Tendsto (fun n => G_proj n y (s + h)) atTop (𝓝 (inner ℂ y (Q.sector.T (s + h) y)).re))
    (hproj2 : ∀ y ∈ Final.probes Q,
      Tendsto (fun n => G_proj n y (s + 2 * h)) atTop
        (𝓝 (inner ℂ y (Q.sector.T (s + 2 * h) y)).re))
    (hdef : ∀ y ∈ Final.probes Q, ∀ t ∈ ({s, s + h, s + 2 * h} : Set ℝ),
      Tendsto (fun n => |G_per n y t - G_proj n y t|) atTop (𝓝 0))
    (hlink : ∀ y ∈ Final.probes Q, ∀ᶠ n in atTop,
      Periods.Linked (G_per n y s - G_per n y (s + h))
        (G_per n y (s + h) - G_per n y (s + 2 * h))) :
    ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125 / 98) / h ≤ m := by
  have transfer : ∀ y ∈ Final.probes Q, ∀ t ∈ ({s, s + h, s + 2 * h} : Set ℝ), ∀ L : ℝ,
      Tendsto (fun n => G_proj n y t) atTop (𝓝 L) →
      Tendsto (fun n => G_per n y t) atTop (𝓝 L) := by
    intro y hy t ht L hL
    have hdiff : Tendsto (fun n => G_per n y t - G_proj n y t) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdef y hy t ht)
    simpa using hdiff.add hL
  exact continuum_gap_of_flux_matched_periods Q hs hh G_per
    (fun y hy => transfer y hy s (by simp) _ (hproj0 y hy))
    (fun y hy => transfer y hy (s + h) (by simp) _ (hproj1 y hy))
    (fun y hy => transfer y hy (s + 2 * h) (by simp) _ (hproj2 y hy))
    hlink

end YMMassGap.Strings
end
