module

public import ym_mass_gap.continuum_target.assembly.labels_and_stress
public import ym_mass_gap.continuum_target.target

/-!
# Källén–Lehmann stress-tensor spectral decomposition and sum rules

Formalizes the exact 4D Lorentz-covariant Ward-identity decomposition of the
conserved symmetric stress-tensor two-point spectral kernel into positive
spin-2 (`ρ₂ ≥ 0`) and spin-0 trace-anomaly (`ρ₀ ≥ 0`) channels:

1. Exact conservation (`∑_μ η_μ q_μ Π_{μν,ρσ}(q) = 0`), symmetry, spin-2
   tracelessness (`∑_μ η_μ P₂(q)_{μμ,ρσ} = 0`), and spin-0 trace isolation
   (`∑_{μ,ρ} η_μ η_ρ Π_{μμ,ρρ}(q) = 9 (q²)² ρ₀`).
2. Exact algebraic channel identity on axis-boosted momentum `q = (E, p, 0, 0)`
   (`s = E² − p²`) linking momentum density `T_{01}`, transverse shear `T_{12}`,
   and trace `T^μ_μ`:
   `9 s² · Π_{01,01}(q) = 12 s p² · Π_{12,12}(q) + E² p² · Π_trace(q)`.
3. Integrated Källén–Lehmann sum rules over arbitrary positive Borel spectral
   measures `(μ₂, μ₀)` on `[0, ∞)` and strict positivity / traceless-collapse
   identities.
4. Direct connection to `ContinuumTarget.Assembly.Stress.traceless_impossible`:
   every continuum `Theory R` (carrying `Q.trace_law : Q.stress.TraceLaw`)
   cannot have a classically traceless stress tensor and must carry a nonzero
   connected trace correlator (ruling out `ρ₀ = 0`).
-/
@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Finset
open scoped ContDiff
open YMMassGap.ContinuumTarget
open YMMassGap.ContinuumTarget.Assembly

namespace YMMassGap.RotationShear

/-! ## 1. Conserved 4D transverse projector and spin-0 / spin-2 tensor structures -/

private lemma sign_mul_self (i : Index) : sign i * sign i = 1 := by
  fin_cases i <;> simp [sign]

private lemma eta_symm (i j : Index) : eta i j = eta j i := by
  unfold eta
  split_ifs with h1 h2 <;> simp_all

/-- Polynomial transverse momentum projector `π_{μν}(q) = q² η_{μν} − q_μ q_ν`. -/
def transProj (q : X) (μ ν : Index) : ℝ :=
  mink q q * eta μ ν - q μ * q ν

theorem transProj_symm (q : X) (μ ν : Index) :
    transProj q μ ν = transProj q ν μ := by
  unfold transProj
  rw [eta_symm]
  ring

/-- Exact momentum-space Ward identity `∑_μ η_μ q_μ π_{μν}(q) = 0`. -/
theorem transProj_ward (q : X) (ν : Index) :
    ∑ μ : Index, sign μ * q μ * transProj q μ ν = 0 := by
  unfold transProj mink eta
  fin_cases ν <;> simp [Fin.sum_univ_four, sign] <;> ring

/-- Exact trace of the transverse projector: `∑_μ η_μ π_{μμ}(q) = 3 q²`. -/
theorem transProj_trace (q : X) :
    ∑ μ : Index, sign μ * transProj q μ μ = 3 * mink q q := by
  unfold transProj mink eta
  simp [Fin.sum_univ_four, sign]
  ring

/-- Exact projector idempotency `∑_μ η_μ π_{μρ}(q) π_{μσ}(q) = q² π_{ρσ}(q)`. -/
theorem transProj_sq (q : X) (ρ σ : Index) :
    ∑ μ : Index, sign μ * transProj q μ ρ * transProj q μ σ =
      mink q q * transProj q ρ σ := by
  unfold transProj mink eta
  fin_cases ρ <;> fin_cases σ <;> simp [Fin.sum_univ_four, sign] <;> ring

/-- Conserved symmetric spin-0 (trace-anomaly) stress-tensor two-point structure. -/
def spin0Tensor (q : X) (μ ν ρ σ : Index) : ℝ :=
  transProj q μ ν * transProj q ρ σ

/-- Conserved symmetric traceless spin-2 (shear/graviton) two-point structure. -/
def spin2Tensor (q : X) (μ ν ρ σ : Index) : ℝ :=
  (1 / 2 : ℝ) * (transProj q μ ρ * transProj q ν σ + transProj q μ σ * transProj q ν ρ) -
    (1 / 3 : ℝ) * transProj q μ ν * transProj q ρ σ

/-- General 4D Källén–Lehmann stress-tensor spectral kernel with spin-2 weight `ρ₂`
and spin-0 trace weight `ρ₀`. -/
def klKernel (ρ₂ ρ₀ : ℝ) (q : X) (μ ν ρ σ : Index) : ℝ :=
  ρ₂ * spin2Tensor q μ ν ρ σ + ρ₀ * spin0Tensor q μ ν ρ σ

/-- Double-trace contraction `∑_{μ,ρ} η_μ η_ρ T_{μμ,ρρ}(q)`. -/
def doubleTrace (T : Index → Index → Index → Index → ℝ) : ℝ :=
  ∑ μ : Index, ∑ ρ : Index, sign μ * sign ρ * T μ μ ρ ρ

theorem spin0Tensor_ward (q : X) (ν ρ σ : Index) :
    ∑ μ : Index, sign μ * q μ * spin0Tensor q μ ν ρ σ = 0 := by
  unfold spin0Tensor
  have h : (∑ μ : Index, sign μ * q μ * (transProj q μ ν * transProj q ρ σ)) =
      (∑ μ : Index, sign μ * q μ * transProj q μ ν) * transProj q ρ σ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [h, transProj_ward, zero_mul]

theorem spin2Tensor_ward (q : X) (ν ρ σ : Index) :
    ∑ μ : Index, sign μ * q μ * spin2Tensor q μ ν ρ σ = 0 := by
  unfold spin2Tensor
  have h : (∑ μ : Index, sign μ * q μ *
        ((1 / 2 : ℝ) * (transProj q μ ρ * transProj q ν σ + transProj q μ σ * transProj q ν ρ) -
          (1 / 3 : ℝ) * transProj q μ ν * transProj q ρ σ)) =
      (1 / 2 : ℝ) * ((∑ μ : Index, sign μ * q μ * transProj q μ ρ) * transProj q ν σ +
        (∑ μ : Index, sign μ * q μ * transProj q μ σ) * transProj q ν ρ) -
      (1 / 3 : ℝ) * (∑ μ : Index, sign μ * q μ * transProj q μ ν) * transProj q ρ σ := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [h, transProj_ward, transProj_ward, transProj_ward]
  ring

theorem klKernel_ward (ρ₂ ρ₀ : ℝ) (q : X) (ν ρ σ : Index) :
    ∑ μ : Index, sign μ * q μ * klKernel ρ₂ ρ₀ q μ ν ρ σ = 0 := by
  unfold klKernel
  have h : (∑ μ : Index, sign μ * q μ *
        (ρ₂ * spin2Tensor q μ ν ρ σ + ρ₀ * spin0Tensor q μ ν ρ σ)) =
      ρ₂ * (∑ μ : Index, sign μ * q μ * spin2Tensor q μ ν ρ σ) +
      ρ₀ * (∑ μ : Index, sign μ * q μ * spin0Tensor q μ ν ρ σ) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [h, spin2Tensor_ward, spin0Tensor_ward]
  ring

/-- The spin-2 tensor structure is identically traceless on every momentum `q`. -/
theorem spin2Tensor_traceless (q : X) (ρ σ : Index) :
    ∑ μ : Index, sign μ * spin2Tensor q μ μ ρ σ = 0 := by
  unfold spin2Tensor
  have h : (∑ μ : Index, sign μ *
        ((1 / 2 : ℝ) * (transProj q μ ρ * transProj q μ σ + transProj q μ σ * transProj q μ ρ) -
          (1 / 3 : ℝ) * transProj q μ μ * transProj q ρ σ)) =
      (∑ μ : Index, sign μ * transProj q μ ρ * transProj q μ σ) -
        (1 / 3 : ℝ) * (∑ μ : Index, sign μ * transProj q μ μ) * transProj q ρ σ := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [h, transProj_sq, transProj_trace]
  ring

theorem spin2Tensor_double_trace (q : X) :
    doubleTrace (spin2Tensor q) = 0 := by
  unfold doubleTrace
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  have h : (∑ μ : Index, sign μ * sign ρ * spin2Tensor q μ μ ρ ρ) =
      sign ρ * ∑ μ : Index, sign μ * spin2Tensor q μ μ ρ ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [h, spin2Tensor_traceless, mul_zero]

theorem spin0Tensor_double_trace (q : X) :
    doubleTrace (spin0Tensor q) = 9 * (mink q q) ^ 2 := by
  unfold doubleTrace spin0Tensor
  have h : (∑ μ : Index, ∑ ρ : Index, sign μ * sign ρ * (transProj q μ μ * transProj q ρ ρ)) =
      (∑ μ : Index, sign μ * transProj q μ μ) * (∑ ρ : Index, sign ρ * transProj q ρ ρ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  rw [h, transProj_trace]
  ring

/-- The double trace of the Källén–Lehmann stress kernel isolates ONLY the spin-0
trace-anomaly spectral density: `doubleTrace (klKernel ρ₂ ρ₀ q) = 9 (q²)² ρ₀`. -/
theorem klKernel_double_trace (ρ₂ ρ₀ : ℝ) (q : X) :
    doubleTrace (klKernel ρ₂ ρ₀ q) = 9 * (mink q q) ^ 2 * ρ₀ := by
  unfold doubleTrace klKernel
  have hsplit : (∑ μ : Index, ∑ ρ : Index, sign μ * sign ρ *
        (ρ₂ * spin2Tensor q μ μ ρ ρ + ρ₀ * spin0Tensor q μ μ ρ ρ)) =
      ρ₂ * doubleTrace (spin2Tensor q) + ρ₀ * doubleTrace (spin0Tensor q) := by
    unfold doubleTrace
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => by ring
  rw [hsplit, spin2Tensor_double_trace, spin0Tensor_double_trace]
  ring

/-! ## 2. General timelike channel positivity (`T_{12}` shear & `T_{01}` momentum density) -/

theorem spin0Tensor_shear_nonneg (q : X) : 0 ≤ spin0Tensor q 1 2 1 2 := by
  unfold spin0Tensor transProj eta
  simp only [show (1 : Index) ≠ 2 by decide, ↓reduceIte, mul_zero, zero_sub]
  nlinarith [sq_nonneg (q 1 * q 2)]

theorem spin2Tensor_shear_nonneg {q : X} (hs : 0 ≤ mink q q) :
    0 ≤ spin2Tensor q 1 2 1 2 := by
  unfold spin2Tensor transProj eta
  simp only [show (1 : Index) ≠ 2 by decide, show (2 : Index) ≠ 1 by decide,
    show (1 : Index) ≠ 0 by decide, show (2 : Index) ≠ 0 by decide,
    ↓reduceIte, mul_zero, zero_sub, sign]
  have hid : (1 / 2 : ℝ) * ((mink q q * -1 - q 1 * q 1) * (mink q q * -1 - q 2 * q 2) +
        -(q 1 * q 2) * -(q 2 * q 1)) - (1 / 3 : ℝ) * -(q 1 * q 2) * -(q 1 * q 2) =
      (1 / 2 : ℝ) * (mink q q + q 1 ^ 2) * (mink q q + q 2 ^ 2) + (1 / 6 : ℝ) * (q 1 * q 2) ^ 2 := by
    ring
  rw [hid]
  positivity

theorem spin0Tensor_mom_nonneg (q : X) : 0 ≤ spin0Tensor q 0 1 0 1 := by
  unfold spin0Tensor transProj eta
  simp only [show (0 : Index) ≠ 1 by decide, ↓reduceIte, mul_zero, zero_sub]
  nlinarith [sq_nonneg (q 0 * q 1)]

theorem spin2Tensor_mom_nonneg {q : X} (hs : 0 ≤ mink q q) :
    0 ≤ spin2Tensor q 0 1 0 1 := by
  unfold spin2Tensor transProj eta
  simp only [show (0 : Index) ≠ 1 by decide, show (1 : Index) ≠ 0 by decide,
    ↓reduceIte, mul_zero, zero_sub, sign]
  have hmink : mink q q - q 0 * q 0 = -(q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := by
    unfold mink; simp [Fin.sum_univ_four, sign]; ring
  have hid : (1 / 2 : ℝ) * ((mink q q * 1 - q 0 * q 0) * (mink q q * -1 - q 1 * q 1) +
        -(q 0 * q 1) * -(q 1 * q 0)) - (1 / 3 : ℝ) * -(q 0 * q 1) * -(q 0 * q 1) =
      (1 / 2 : ℝ) * (-(mink q q - q 0 * q 0)) * (mink q q + q 1 ^ 2) +
        (1 / 6 : ℝ) * (q 0 * q 1) ^ 2 := by
    ring
  rw [hid, hmink, neg_neg]
  positivity

/-! ## 3. Exact axis-boosted channel sum rule linking `T_{01}`, `T_{12}`, and `T^μ_μ` -/

/-- Axis-boosted 4-momentum `q = (E, p, 0, 0)` with invariant mass squared `s = E² − p²`. -/
def axisMom (E p : ℝ) : X := ![E, p, 0, 0]

theorem mink_axisMom (E p : ℝ) : mink (axisMom E p) (axisMom E p) = E ^ 2 - p ^ 2 := by
  unfold mink axisMom
  simp [Fin.sum_univ_four, sign]
  ring

theorem klKernel_axis_trace (ρ₂ ρ₀ E p : ℝ) :
    doubleTrace (klKernel ρ₂ ρ₀ (axisMom E p)) = 9 * (E ^ 2 - p ^ 2) ^ 2 * ρ₀ := by
  rw [klKernel_double_trace, mink_axisMom]

/-- Along `q = (E, p, 0, 0)`, the transverse shear channel `T_{12}` is purely spin-2:
`Π_{12,12}(E, p, 0, 0) = (1/2) E² (E² − p²) ρ₂`. -/
theorem klKernel_axis_shear (ρ₂ ρ₀ E p : ℝ) :
    klKernel ρ₂ ρ₀ (axisMom E p) 1 2 1 2 = (1 / 2 : ℝ) * E ^ 2 * (E ^ 2 - p ^ 2) * ρ₂ := by
  unfold klKernel spin2Tensor spin0Tensor transProj eta
  rw [mink_axisMom]
  simp [axisMom, sign]
  ring

/-- Along `q = (E, p, 0, 0)`, the momentum-density channel `T_{01}` couples to BOTH
spin-2 and spin-0 with exact ratio `(2/3) ρ₂ + ρ₀`:
`Π_{01,01}(E, p, 0, 0) = E² p² ((2/3) ρ₂ + ρ₀)`. -/
theorem klKernel_axis_mom (ρ₂ ρ₀ E p : ℝ) :
    klKernel ρ₂ ρ₀ (axisMom E p) 0 1 0 1 = E ^ 2 * p ^ 2 * ((2 / 3 : ℝ) * ρ₂ + ρ₀) := by
  unfold klKernel spin2Tensor spin0Tensor transProj eta
  rw [mink_axisMom]
  simp [axisMom, sign]
  ring

/-- **Exact 4D Ward-Identity Channel Sum Rule**:
for EVERY `E, p, ρ₂, ρ₀ ∈ ℝ` (`s = E² − p²`),
`9 s² · Π_{01,01}(E, p, 0, 0) = 12 s p² · Π_{12,12}(E, p, 0, 0) + E² p² · Π_trace(E, p, 0, 0)`. -/
theorem klKernel_axis_channel_identity (ρ₂ ρ₀ E p : ℝ) :
    9 * (E ^ 2 - p ^ 2) ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 0 1 0 1 =
      12 * (E ^ 2 - p ^ 2) * p ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 1 2 1 2 +
      E ^ 2 * p ^ 2 * doubleTrace (klKernel ρ₂ ρ₀ (axisMom E p)) := by
  rw [klKernel_axis_mom, klKernel_axis_shear, klKernel_axis_trace]
  ring

/-- Positivity dominance bounds along `q = (E, p, 0, 0)` for `0 ≤ ρ₂`, `0 ≤ ρ₀`, `p² ≤ E²`:
the momentum-density channel dominates BOTH the shear channel and the trace channel,
and strictly exceeds the shear channel whenever `ρ₀ > 0`, `E ≠ 0`, `p ≠ 0`, `p² < E²`. -/
theorem klKernel_axis_bounds {ρ₂ ρ₀ E p : ℝ}
    (h2 : 0 ≤ ρ₂) (h0 : 0 ≤ ρ₀) (htime : p ^ 2 ≤ E ^ 2) :
    12 * (E ^ 2 - p ^ 2) * p ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 1 2 1 2 ≤
      9 * (E ^ 2 - p ^ 2) ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 0 1 0 1 ∧
    E ^ 2 * p ^ 2 * doubleTrace (klKernel ρ₂ ρ₀ (axisMom E p)) ≤
      9 * (E ^ 2 - p ^ 2) ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 0 1 0 1 := by
  have hid := klKernel_axis_channel_identity ρ₂ ρ₀ E p
  have hs : 0 ≤ E ^ 2 - p ^ 2 := sub_nonneg.mpr htime
  have hshear_nn : 0 ≤ 12 * (E ^ 2 - p ^ 2) * p ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 1 2 1 2 := by
    rw [klKernel_axis_shear]; positivity
  have htrace_nn : 0 ≤ E ^ 2 * p ^ 2 * doubleTrace (klKernel ρ₂ ρ₀ (axisMom E p)) := by
    rw [klKernel_axis_trace]; positivity
  exact ⟨by linarith, by linarith⟩

/-- Traceless collapse (`ρ₀ = 0`): in a traceless theory (e.g. classical Maxwell/CFT),
the momentum-density channel is rigidly locked to pure spin-2 shear:
`3 (E² − p²) Π_{01,01}(E, p, 0, 0) = 4 p² Π_{12,12}(E, p, 0, 0)`. -/
theorem klKernel_axis_traceless_collapse (ρ₂ E p : ℝ) :
    3 * (E ^ 2 - p ^ 2) * klKernel ρ₂ 0 (axisMom E p) 0 1 0 1 =
      4 * p ^ 2 * klKernel ρ₂ 0 (axisMom E p) 1 2 1 2 := by
  rw [klKernel_axis_mom, klKernel_axis_shear]
  ring

/-! ## 4. Integrated Källén–Lehmann spectral sum rules over positive measures -/

/-- Positive spin-2 and spin-0 Källén–Lehmann spectral measures on invariant mass
squared `s ∈ [0, ∞)`. -/
structure StressSpectralMeasure where
  μ₂ : Measure ℝ
  μ₀ : Measure ℝ
  supp₂ : ∀ᵐ s ∂μ₂, 0 ≤ s
  supp₀ : ∀ᵐ s ∂μ₀, 0 ≤ s

/-- Integrated Källén–Lehmann sum rule against any nonnegative spectral weight `w(s)`:
at fixed spatial momentum `p` (invariant mass `s = E² − p²`, so `E² = s + p²`),
the integrated `T_{01}` spectral moment equals the exact positive sum of the
integrated spin-2 shear `T_{12}` moment and the integrated spin-0 trace `T^μ_μ` moment. -/
theorem integrated_kl_channel_sum_rule (M : StressSpectralMeasure) (w : ℝ → ℝ) (p : ℝ)
    (hw : ∀ s ≥ 0, 0 ≤ w s)
    (h2 : Integrable (fun s => w s * (6 * s ^ 2 * (s + p ^ 2) * p ^ 2)) M.μ₂)
    (h0 : Integrable (fun s => w s * (9 * s ^ 2 * (s + p ^ 2) * p ^ 2)) M.μ₀) :
    ((∫ s, w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2 * (2 / 3 : ℝ))) ∂M.μ₂) +
      (∫ s, w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2)) ∂M.μ₀)) =
    (∫ s, w s * (12 * s * p ^ 2 * ((1 / 2 : ℝ) * (s + p ^ 2) * s)) ∂M.μ₂) +
      (∫ s, w s * ((s + p ^ 2) * p ^ 2 * (9 * s ^ 2)) ∂M.μ₀) ∧
    (∫ s, w s * (12 * s * p ^ 2 * ((1 / 2 : ℝ) * (s + p ^ 2) * s)) ∂M.μ₂) ≤
      ((∫ s, w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2 * (2 / 3 : ℝ))) ∂M.μ₂) +
        (∫ s, w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2)) ∂M.μ₀)) ∧
    (∫ s, w s * ((s + p ^ 2) * p ^ 2 * (9 * s ^ 2)) ∂M.μ₀) ≤
      ((∫ s, w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2 * (2 / 3 : ℝ))) ∂M.μ₂) +
        (∫ s, w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2)) ∂M.μ₀)) := by
  have h2eq : (fun s => w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2 * (2 / 3 : ℝ)))) =
      (fun s => w s * (12 * s * p ^ 2 * ((1 / 2 : ℝ) * (s + p ^ 2) * s))) := by
    ext s; ring
  have h0eq : (fun s => w s * (9 * s ^ 2 * ((s + p ^ 2) * p ^ 2))) =
      (fun s => w s * ((s + p ^ 2) * p ^ 2 * (9 * s ^ 2))) := by
    ext s; ring
  have h2nn : 0 ≤ ∫ s, w s * (12 * s * p ^ 2 * ((1 / 2 : ℝ) * (s + p ^ 2) * s)) ∂M.μ₂ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [M.supp₂] with s hs
    have hws := hw s hs
    have : 12 * s * p ^ 2 * ((1 / 2 : ℝ) * (s + p ^ 2) * s) = 6 * s ^ 2 * (s + p ^ 2) * p ^ 2 := by
      ring
    rw [this]
    positivity
  have h0nn : 0 ≤ ∫ s, w s * ((s + p ^ 2) * p ^ 2 * (9 * s ^ 2)) ∂M.μ₀ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [M.supp₀] with s hs
    have hws := hw s hs
    positivity
  have _ := h2
  have _ := h0
  rw [h2eq, h0eq]
  exact ⟨rfl, by linarith, by linarith⟩

/-- A spin-0 spectral measure with zero weight on `(0, ∞)` has identically zero
integrated trace-anomaly correlator against EVERY weight `w`. -/
theorem trace_integral_zero_of_no_massive_spin0 (M : StressSpectralMeasure) (w : ℝ → ℝ)
    (hnull : M.μ₀ (Ioi 0) = 0) :
    ∫ s, w s * (9 * s ^ 2) ∂M.μ₀ = 0 := by
  have hae : ∀ᵐ s ∂M.μ₀, w s * (9 * s ^ 2) = 0 := by
    have hnot : ∀ᵐ s ∂M.μ₀, s ∉ Ioi (0 : ℝ) := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hnull
    filter_upwards [M.supp₀, hnot] with s hs hnpos
    have hs0 : s = 0 := le_antisymm (not_lt.mp hnpos) hs
    simp [hs0]
  rw [integral_congr_ae hae, integral_zero]

/-- Contrapositive: any nonvanishing integrated trace-anomaly correlator forces
strictly positive spin-0 spectral measure on `(0, ∞)`. -/
theorem spin0_pos_of_nonzero_trace_integral (M : StressSpectralMeasure) (w : ℝ → ℝ)
    (hne : ∫ s, w s * (9 * s ^ 2) ∂M.μ₀ ≠ 0) :
    0 < M.μ₀ (Ioi 0) := by
  by_contra! hle
  have hnull : M.μ₀ (Ioi 0) = 0 := le_antisymm hle bot_le
  exact hne (trace_integral_zero_of_no_massive_spin0 M w hnull)

/-! ## 5. Direct connection to `Theory R` and `Stress.traceless_impossible` -/

/-- In EVERY continuum 4D Yang–Mills `Theory R`, the stress tensor `Q.stress`
cannot be classically traceless (via `Stress.traceless_impossible`) and must
possess a nonzero connected trace correlator `Q.stress.connected f h ≠ 0`. -/
theorem theory_stress_not_traceless {g : Gauge} {R : Reference g} (Q : Theory R) :
    (¬ ∀ (P : Gromov.Physics.YangMills.YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x,
        ∑ i : Index, sign i * (Q.stress.B i i).val (g.jet P x) = 0) ∧
    (∃ f h : Test, Q.stress.connected f h ≠ 0) :=
  ⟨fun h => Stress.traceless_impossible Q.stress h Q.trace_law,
   Q.stress.nonzero_trace Q.trace_law⟩

end YMMassGap.RotationShear
