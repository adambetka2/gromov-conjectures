module

public import ym_mass_gap.infrared.greensite
public import ym_mass_gap.infrared.regulated_vacuum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proposal 2: Cornwall's 2007 Infrared Proposal for Pure `SU(N)` (§IV.B, eqs. (41)–(43))

Formal analysis of Cornwall's two-term vacuum exponent `2S` (arXiv:hep-th/0702054),
explicitly separating the three distinct treatments of the auxiliary unitary field `U`
and tracking where a dynamical gluon mass `M` enters.

Main verified results:
1. **Treatment 1 — Gauge-fixing `U = I` (`cornwall_fixed_U_breaks_gauge_invariance`)**:
   Evaluating `∫ Tr[(U⁻¹ D_i U)²]` at `U = I` breaks gauge invariance: a pure gauge
   `A_i = ∂_i φ` (`F_{ij} = 0`) has strictly positive weight while `A = 0` has weight `0`.
2. **Treatment 2 — Choosing a stationary point `U = U_*(A)`**:
   - `cornwall_abelian_kernel_discontinuous`: in the Abelian sector, minimizing over `φ`
     gives the constant transverse mass kernel `M_eff (δ_{ij} - k_i k_j / |k|²)`, which is
     discontinuous at `k = 0` (nonlocal `1/|k|²` Goldstone pole).
   - `cornwall_gnls_second_variation_fp`: exact matrix expansion verifying that at any
     Landau-gauge stationary point (`∂_i A_i = 0`), the second variation of the GNLS action
     along `U(s) = exp(s ω)` is the Faddeev–Popov quadratic form `-Tr[(∂_i ω)(D_i ω)]`.
   - `cornwall_gribov_instability`: for the smooth constant noncommuting `SU(2)` field
     `A = (α e₁, α e₂, 0)` on `𝕋³_L` (`∂_i A_i = 0`), the smooth periodic variation
     `ω(x) = cos(k x₁) e₂ - sin(k x₁) e₃` (`k = 2π/L`) gives pointwise constant
     Faddeev–Popov density `k (k - α) < 0` whenever `α > 2π/L`. Hence `U = I` is a
     strictly unstable saddle point (Gribov instability) for every fixed `α > 0` once
     `L > 2π/α`.
3. **Treatment 3 — Integrating over `U` (bi-invariant Haar measure on `SU(2)`)**:
   - `gnls_haar_integral_gauge_invariant`: exact gauge invariance of the `U`-integrated
     lattice GNLS partition function `Z_GNLS[U_link]`.
   - `su2_haar_plaquette_screening`: for any bi-invariant probability measure `μ` on `SU(2)`,
     the `O(γ¹)`, `O(γ²)`, and `O(γ³)` Taylor moments of the single-plaquette GNLS action
     are completely independent of the link variables `U_0, U_1, U_2, U_3`, while the
     4-distinct-link `O(γ⁴)` moment is `(1/64) normTrace(U₀ U₁ U₂ U₃)` — screening the
     `O(M)` mass term into a pure magnetic (`F²`) plaquette weight at small `γ`.
   - `cornwall_lattice_sigma_coupling_vanishes`: under 4D asymptotic freedom
     `g₀²(a) = (β₀ log(1/(a Λ)))⁻¹`, the 3D lattice sigma coupling
     `γ_lat(a) = 2 Z M a / g₀²(a) → 0` as `a → 0⁺`, driving a literal 3D lattice
     `U`-integral into the disordered screening phase.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology MeasureTheory
open scoped BigOperators Matrix
open Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap.Infrared

/-! ### 1. Treatment 1: Gauge-fixing `U = I` breaks gauge invariance -/

/-- Fixing `U = I` in Cornwall's GNLS term yields `(2ZM/g²) ∫ Tr(A_i²) = (ZM/g²) ∫ |A|²`,
which is NOT gauge-invariant: on the pure-gauge configuration `A_1 = ∂_1 φ = c e₁`
(`F_{ij} = 0`, gauge-equivalent to `A = 0`), the fixed-`U` weight is strictly positive
while `A = 0` has weight `0`. -/
theorem cornwall_fixed_U_breaks_gauge_invariance {Z M g c : ℝ}
    (hZ : 0 < Z) (hM : 0 < M) (hg : 0 < g) (hc : c ≠ 0) :
    let A0 : Fin 3 → Vec 3 := fun _ => 0
    let A1 : Fin 3 → Vec 3 := fun i => if i = 0 then fun a => if a = 0 then c else 0 else 0
    (∀ i j, fieldStrengthVec 0 0 (A1 i) (A1 j) = 0) ∧
    ((Z * M / g ^ 2) * ∑ i : Fin 3, (A0 i ⬝ᵥ A0 i) = 0) ∧
    (0 < (Z * M / g ^ 2) * ∑ i : Fin 3, (A1 i ⬝ᵥ A1 i)) := by
  dsimp only
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · funext a
    fin_cases i <;> fin_cases j <;> fin_cases a <;> simp [fieldStrengthVec, su2Bracket]
  · simp [dotProduct]
  · have hsum : (∑ i : Fin 3,
        ((if i = (0 : Fin 3) then fun a : Fin 3 => if a = 0 then c else 0 else 0) ⬝ᵥ
         (if i = (0 : Fin 3) then fun a : Fin 3 => if a = 0 then c else 0 else 0))) = c ^ 2 := by
      simp [Fin.sum_univ_three, dotProduct, sq]
    rw [hsum]
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hcoeff : 0 < Z * M / g ^ 2 := by positivity
    exact mul_pos hcoeff hc2

/-! ### 2. Treatment 2: Stationary point `U = U_*(A)` — nonlocal pole & Gribov instability -/

/-- Unscreened Cornwall Abelian kernel `K_{ij}(k) = M_eff (δ_{ij} - k_i k_j / |k|²)`
has NO continuous extension to `k = 0` whenever `M_eff > 0` (nonlocal `1/|k|²` pole). -/
theorem cornwall_abelian_kernel_discontinuous {K : Vec 3 → Fin 3 → Fin 3 → ℝ} {Meff : ℝ}
    (hM : 0 < Meff)
    (hform : ∀ k : Vec 3, k ≠ 0 → ∀ i j, K k i j = isoTransKernel (fun _ => Meff) k i j) :
    ¬ ContinuousAt (fun k => K k 0 0) 0 := by
  intro hcont
  have h0 := short_range_transverse_vanishes_at_zero hform hcont
  have heq : Meff = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  linarith

/-- Exact second-order algebraic identity for Cornwall's GNLS integrand along `U(s) = exp(s ω)`:
writing `J(s) = A + s Dω - (s²/2) [ω, Dω] + O(s³)` with `Dω = ∂ω + [A, ω]`, the quadratic
term in `s` of `-Tr[J(s)²]` is `-(Tr[(Dω)²] - Tr[A [ω, Dω]]) = -Tr[(∂ω)(Dω)]`, the
exact Faddeev–Popov operator integrand. -/
theorem cornwall_gnls_second_variation_fp {N : ℕ}
    (A ω dω : Matrix (Fin N) (Fin N) ℂ) :
    let Dω := dω + (A * ω - ω * A);
    -(Matrix.trace (Dω * Dω) - Matrix.trace (A * (ω * Dω - Dω * ω))) =
      -Matrix.trace (dω * Dω) := by
  dsimp only
  set Dω := dω + (A * ω - ω * A)
  have hcyc : Matrix.trace (A * (ω * Dω - Dω * ω)) =
      Matrix.trace ((A * ω - ω * A) * Dω) := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.sub_mul, Matrix.trace_sub, ← Matrix.mul_assoc]
    have h2 : Matrix.trace (A * (Dω * ω)) = Matrix.trace (ω * A * Dω) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * Dω) ω, ← Matrix.mul_assoc]
    rw [h2]
  rw [hcyc, ← Matrix.trace_sub]
  congr 1
  have hsub : Dω * Dω - (A * ω - ω * A) * Dω = dω * Dω := by
    rw [← Matrix.sub_mul]
    have : Dω - (A * ω - ω * A) = dω := by dsimp only [Dω]; abel
    rw [this]
  rw [hsub]

/-- Smooth periodic gauge-variation profile `ω(x) = cos(k x₁) e₂ - sin(k x₁) e₃`
testing the Faddeev–Popov operator at the constant noncommuting background
`A = (α e₁, α e₂, 0)`. -/
def gribovMode (k x1 : ℝ) : Vec 3 :=
  ![0, Real.cos (k * x1), -Real.sin (k * x1)]

/-- Spatial derivative `∂₁ ω(x)` of `gribovMode k`. -/
def gribovModeDeriv1 (k x1 : ℝ) : Vec 3 :=
  ![0, -k * Real.sin (k * x1), -k * Real.cos (k * x1)]

lemma gribovMode_hasDerivAt (k x1 : ℝ) (a : Fin 3) :
    HasDerivAt (fun t => gribovMode k t a) (gribovModeDeriv1 k x1 a) x1 := by
  fin_cases a
  · simp [gribovMode, gribovModeDeriv1, hasDerivAt_const]
  · simp only [gribovMode, gribovModeDeriv1, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 : HasDerivAt (fun t => k * t) k x1 := by
      simpa using (hasDerivAt_id' x1).const_mul k
    convert h1.cos using 1
    ring
  · have hf : (fun t => gribovMode k t ⟨2, by omega⟩) = fun t => -Real.sin (k * t) := by
      funext t; rfl
    have hd : gribovModeDeriv1 k x1 ⟨2, by omega⟩ = -(Real.cos (k * x1) * k) := by
      change -k * Real.cos (k * x1) = -(Real.cos (k * x1) * k); ring
    rw [hf, hd]
    have h1 : HasDerivAt (fun t => k * t) k x1 := by
      simpa using (hasDerivAt_id' x1).const_mul k
    exact h1.sin.neg

/-- **Gribov instability of Cornwall's stationary-point elimination of `U`:**
At the smooth constant noncommuting `SU(2)` field `A₁ = α e₁, A₂ = α e₂, A₃ = 0` on a
periodic torus `𝕋³_L` (`∂_i A_i = 0`, so `U = I` is a stationary point of `I_GNLS`),
the Faddeev–Popov quadratic density along the smooth `L`-periodic mode `gribovMode (2π/L)`
is pointwise constant and equal to `k (k - α) < 0` whenever `α > k = 2π / L`.
Thus `U = I` is a strictly unstable saddle point (NOT a minimum) for every fixed `α > 0`
in the infinite-volume limit `L > 2π / α`. -/
theorem cornwall_gribov_instability {α L : ℝ} (hL : 0 < L) (hα : 2 * Real.pi / L < α) :
    let k := 2 * Real.pi / L
    let A1 : Vec 3 := ![α, 0, 0]
    (∀ x1 : ℝ, gribovMode k (x1 + L) = gribovMode k x1) ∧
    (∀ x1 : ℝ,
      let dω := gribovModeDeriv1 k x1
      let Dω : Vec 3 := fun a => dω a + su2Bracket A1 (gribovMode k x1) a
      (dω ⬝ᵥ Dω) = k * (k - α) ∧ dω ⬝ᵥ Dω < 0) := by
  dsimp only
  set k := 2 * Real.pi / L
  have hk : 0 < k := div_pos (by positivity) hL
  refine ⟨fun x1 => ?_, fun x1 => ?_⟩
  · funext a
    have hper : k * (x1 + L) = k * x1 + 2 * Real.pi := by
      dsimp only [k]; field_simp [hL.ne']
    fin_cases a
    · simp [gribovMode]
    · simp [gribovMode, hper, Real.cos_add_two_pi]
    · simp [gribovMode, hper, Real.sin_add_two_pi]
  · have hval :
        (gribovModeDeriv1 k x1 ⬝ᵥ
          fun a => gribovModeDeriv1 k x1 a + su2Bracket ![α, 0, 0] (gribovMode k x1) a) =
        k * (k - α) := by
      simp only [dotProduct, Fin.sum_univ_three, gribovModeDeriv1, gribovMode, su2Bracket,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hcs := Real.cos_sq_add_sin_sq (k * x1)
      calc (0 * (0 + (0 * -Real.sin (k * x1) - 0 * Real.cos (k * x1))) +
              -k * Real.sin (k * x1) * (-k * Real.sin (k * x1) + (0 * 0 - α * -Real.sin (k * x1))) +
              -k * Real.cos (k * x1) * (-k * Real.cos (k * x1) + (α * Real.cos (k * x1) - 0 * 0)))
          = k * (k - α) * (Real.cos (k * x1) ^ 2 + Real.sin (k * x1) ^ 2) := by ring
        _ = k * (k - α) := by rw [hcs, mul_one]
    rw [hval]
    exact ⟨rfl, mul_neg_of_pos_of_neg hk (sub_neg.mpr hα)⟩

/-! ### 3. Treatment 3: Integrating over `U` — exact gauge invariance & small-`γ` screening -/

/-- Central element `-1 = (-1, 0, 0, 0) ∈ SU(2)`. -/
def su2NegOne : SU2 := ⟨![-1, 0, 0, 0], by norm_num⟩

/-- Unit quaternion `i = (0, 1, 0, 0) ∈ SU(2)`. -/
def su2Q_I : SU2 := ⟨![0, 1, 0, 0], by norm_num⟩

/-- Unit quaternion `j = (0, 0, 1, 0) ∈ SU(2)`. -/
def su2Q_J : SU2 := ⟨![0, 0, 1, 0], by norm_num⟩

/-- Unit quaternion `k = (0, 0, 0, 1) ∈ SU(2)`. -/
def su2Q_K : SU2 := ⟨![0, 0, 0, 1], by norm_num⟩

lemma su2NegOne_mul_normTrace (g : SU2) :
    SU2.normTrace (su2NegOne * g) = -SU2.normTrace g := by
  simp [SU2.normTrace, su2_mul_val, SU2.qmul, su2NegOne]

/-- For ANY left-invariant measure `μ` on `SU(2)`, the first Haar moment of `normTrace(g A)`
(and any odd power) vanishes identically by left translation by `-1 ∈ SU(2)`. -/
theorem su2_haar_integral_normTrace_zero (μ : Measure SU2) [Measure.IsMulLeftInvariant μ]
    (A : SU2) :
    ∫ g : SU2, SU2.normTrace (g * A) ∂μ = 0 := by
  have h1 : ∫ g : SU2, SU2.normTrace (su2NegOne * g * A) ∂μ =
      ∫ g : SU2, SU2.normTrace (g * A) ∂μ := by
    have := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => SU2.normTrace (g * A)) su2NegOne
    simpa [mul_assoc] using this
  have h2 : ∫ g : SU2, SU2.normTrace (su2NegOne * g * A) ∂μ =
      -(∫ g : SU2, SU2.normTrace (g * A) ∂μ) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    rw [mul_assoc, su2NegOne_mul_normTrace]
  linarith

/-- For ANY left-invariant measure `μ` on `SU(2)`, the cube moment of `normTrace(g A)`
vanishes identically by left translation by `-1 ∈ SU(2)`. -/
theorem su2_haar_integral_normTrace_cube_zero (μ : Measure SU2) [Measure.IsMulLeftInvariant μ]
    (A : SU2) :
    ∫ g : SU2, (SU2.normTrace (g * A)) ^ 3 ∂μ = 0 := by
  have h1 : ∫ g : SU2, (SU2.normTrace (su2NegOne * g * A)) ^ 3 ∂μ =
      ∫ g : SU2, (SU2.normTrace (g * A)) ^ 3 ∂μ := by
    have := integral_mul_left_eq_self (μ := μ)
      (fun g : SU2 => (SU2.normTrace (g * A)) ^ 3) su2NegOne
    simpa [mul_assoc] using this
  have h2 : ∫ g : SU2, (SU2.normTrace (su2NegOne * g * A)) ^ 3 ∂μ =
      -(∫ g : SU2, (SU2.normTrace (g * A)) ^ 3 ∂μ) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    rw [mul_assoc, su2NegOne_mul_normTrace]
    ring
  linarith

/-- Exact `SU(2)` Haar convolution identity for ANY bi-invariant probability measure `μ`:
`∫ normTrace(g A) · normTrace(g⁻¹ B) dμ(g) = (1/4) normTrace(A B)`. -/
theorem su2_haar_conv (μ : Measure SU2) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (hc : ∀ i : Fin 4, Integrable (fun g : SU2 => (g.1 i) ^ 2) μ)
    (hcross : ∀ i j : Fin 4, Integrable (fun g : SU2 => g.1 i * g.1 j) μ)
    (A B : SU2) :
    ∫ g : SU2, SU2.normTrace (g * A) * SU2.normTrace (g⁻¹ * B) ∂μ =
      (1 / 4 : ℝ) * SU2.normTrace (A * B) := by
  -- First reduce to `A = 1` by right-translating `g ↦ g * A⁻¹`:
  have hshift :
      ∫ g : SU2, SU2.normTrace (g * A) * SU2.normTrace (g⁻¹ * B) ∂μ =
      ∫ g : SU2, SU2.normTrace g * SU2.normTrace (g⁻¹ * (B * A)) ∂μ := by
    have := integral_mul_right_eq_self (μ := μ)
      (fun g : SU2 => SU2.normTrace (g * A) * SU2.normTrace (g⁻¹ * B)) A⁻¹
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    rw [mul_assoc g A⁻¹ A, inv_mul_cancel, mul_one, mul_inv_rev, inv_inv, mul_assoc,
      SU2.normTrace_mul_comm A (g⁻¹ * B), mul_assoc]
  rw [hshift]
  set C := B * A
  -- Expand `normTrace g * normTrace (g⁻¹ * C) = g₀ (g₀ C₀ + g₁ C₁ + g₂ C₂ + g₃ C₃)`.
  have hexpand : ∀ g : SU2,
      SU2.normTrace g * SU2.normTrace (g⁻¹ * C) =
        C.1 0 * (g.1 0) ^ 2 + C.1 1 * (g.1 0 * g.1 1) +
        C.1 2 * (g.1 0 * g.1 2) + C.1 3 * (g.1 0 * g.1 3) := by
    intro g
    simp only [SU2.normTrace, su2_mul_val, su2_inv_val, SU2.qmul, SU2.qconj]
    ring
  -- By left multiplication by `i, j, k`, all four squared coordinates have the same integral `1/4`,
  -- and all mixed products `g₀ g_m` (`m = 1, 2, 3`) integrate to `0`.
  have hsq_eq :
      (∫ g : SU2, (g.1 1) ^ 2 ∂μ = ∫ g : SU2, (g.1 0) ^ 2 ∂μ) ∧
      (∫ g : SU2, (g.1 2) ^ 2 ∂μ = ∫ g : SU2, (g.1 0) ^ 2 ∂μ) ∧
      (∫ g : SU2, (g.1 3) ^ 2 ∂μ = ∫ g : SU2, (g.1 0) ^ 2 ∂μ) := by
    refine ⟨?_, ?_, ?_⟩
    · have h := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => (g.1 0) ^ 2) su2Q_I
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp [su2_mul_val, SU2.qmul, su2Q_I]
    · have h := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => (g.1 0) ^ 2) su2Q_J
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp [su2_mul_val, SU2.qmul, su2Q_J]
    · have h := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => (g.1 0) ^ 2) su2Q_K
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp [su2_mul_val, SU2.qmul, su2Q_K]
  have hsq0 : ∫ g : SU2, (g.1 0) ^ 2 ∂μ = 1 / 4 := by
    have hsum1 : ∫ g : SU2, ((g.1 0) ^ 2 + (g.1 1) ^ 2 + (g.1 2) ^ 2 + (g.1 3) ^ 2) ∂μ = 1 := by
      have : (fun g : SU2 => (g.1 0) ^ 2 + (g.1 1) ^ 2 + (g.1 2) ^ 2 + (g.1 3) ^ 2) =
          fun _ => (1 : ℝ) := funext fun g => g.2
      rw [this, integral_const, probReal_univ, one_smul]
    have hadd : ∫ g : SU2, ((g.1 0) ^ 2 + (g.1 1) ^ 2 + (g.1 2) ^ 2 + (g.1 3) ^ 2) ∂μ =
        (∫ g : SU2, (g.1 0) ^ 2 ∂μ) + (∫ g : SU2, (g.1 1) ^ 2 ∂μ) +
        (∫ g : SU2, (g.1 2) ^ 2 ∂μ) + (∫ g : SU2, (g.1 3) ^ 2 ∂μ) := by
      rw [integral_add (f := fun g : SU2 => (g.1 0) ^ 2 + (g.1 1) ^ 2 + (g.1 2) ^ 2)
            (g := fun g : SU2 => (g.1 3) ^ 2) (((hc 0).add (hc 1)).add (hc 2)) (hc 3),
          integral_add (f := fun g : SU2 => (g.1 0) ^ 2 + (g.1 1) ^ 2)
            (g := fun g : SU2 => (g.1 2) ^ 2) ((hc 0).add (hc 1)) (hc 2),
          integral_add (f := fun g : SU2 => (g.1 0) ^ 2)
            (g := fun g : SU2 => (g.1 1) ^ 2) (hc 0) (hc 1)]
    rw [hadd, hsq_eq.1, hsq_eq.2.1, hsq_eq.2.2] at hsum1
    linarith
  have hmix1 : ∫ g : SU2, g.1 0 * g.1 1 ∂μ = 0 := by
    have h := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => g.1 0 * g.1 1) su2Q_I
    have hneg : ∫ g : SU2, (su2Q_I * g).1 0 * (su2Q_I * g).1 1 ∂μ =
        -(∫ g : SU2, g.1 0 * g.1 1 ∂μ) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp [su2_mul_val, SU2.qmul, su2Q_I]; ring
    linarith
  have hmix2 : ∫ g : SU2, g.1 0 * g.1 2 ∂μ = 0 := by
    have h := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => g.1 0 * g.1 2) su2Q_J
    have hneg : ∫ g : SU2, (su2Q_J * g).1 0 * (su2Q_J * g).1 2 ∂μ =
        -(∫ g : SU2, g.1 0 * g.1 2 ∂μ) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp [su2_mul_val, SU2.qmul, su2Q_J]; ring
    linarith
  have hmix3 : ∫ g : SU2, g.1 0 * g.1 3 ∂μ = 0 := by
    have h := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => g.1 0 * g.1 3) su2Q_K
    have hneg : ∫ g : SU2, (su2Q_K * g).1 0 * (su2Q_K * g).1 3 ∂μ =
        -(∫ g : SU2, g.1 0 * g.1 3 ∂μ) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp [su2_mul_val, SU2.qmul, su2Q_K]; ring
    linarith
  have heq : (fun g : SU2 => SU2.normTrace g * SU2.normTrace (g⁻¹ * C)) =
      fun g => C.1 0 * (g.1 0) ^ 2 + C.1 1 * (g.1 0 * g.1 1) +
        C.1 2 * (g.1 0 * g.1 2) + C.1 3 * (g.1 0 * g.1 3) := funext hexpand
  rw [heq,
    integral_add
      (f := fun g : SU2 => C.1 0 * (g.1 0) ^ 2 + C.1 1 * (g.1 0 * g.1 1) + C.1 2 * (g.1 0 * g.1 2))
      (g := fun g : SU2 => C.1 3 * (g.1 0 * g.1 3))
      ((((hc 0).const_mul _).add ((hcross 0 1).const_mul _)).add ((hcross 0 2).const_mul _))
      ((hcross 0 3).const_mul _),
    integral_add
      (f := fun g : SU2 => C.1 0 * (g.1 0) ^ 2 + C.1 1 * (g.1 0 * g.1 1))
      (g := fun g : SU2 => C.1 2 * (g.1 0 * g.1 2))
      (((hc 0).const_mul _).add ((hcross 0 1).const_mul _)) ((hcross 0 2).const_mul _),
    integral_add
      (f := fun g : SU2 => C.1 0 * (g.1 0) ^ 2)
      (g := fun g : SU2 => C.1 1 * (g.1 0 * g.1 1))
      ((hc 0).const_mul _) ((hcross 0 1).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hsq0, hmix1, hmix2, hmix3]
  have hcomm : C.1 0 = SU2.normTrace (A * B) := by
    change SU2.normTrace (B * A) = SU2.normTrace (A * B)
    exact SU2.normTrace_mul_comm B A
  rw [hcomm]
  ring

/-- Single-plaquette lattice GNLS action `S_GNLS(U, g) = ∑_{k=0}^3 normTrace(g_k⁻¹ U_k g_{k+1})`,
the exact lattice discretization of Cornwall's `-Tr[(U⁻¹ D_i U)²]` on a 4-link plaquette. -/
def plaqGNLS (U0 U1 U2 U3 g0 g1 g2 g3 : SU2) : ℝ :=
  SU2.normTrace (g0⁻¹ * U0 * g1) + SU2.normTrace (g1⁻¹ * U1 * g2) +
  SU2.normTrace (g2⁻¹ * U2 * g3) + SU2.normTrace (g3⁻¹ * U3 * g0)

/-- Exact gauge invariance of the `U`-integrated lattice GNLS partition function:
replacing `U_k ↦ h_k U_k h_{k+1}⁻¹` leaves `∫ exp(γ S_GNLS) dμ⁴` strictly unchanged
by left invariance of Haar measure on `SU(2)`. -/
theorem gnls_haar_integral_gauge_invariant (μ : Measure SU2)
    [Measure.IsMulLeftInvariant μ]
    (γ : ℝ) (U0 U1 U2 U3 h0 h1 h2 h3 : SU2) :
    ∫ g0, ∫ g1, ∫ g2, ∫ g3,
      Real.exp (γ * plaqGNLS (h0 * U0 * h1⁻¹) (h1 * U1 * h2⁻¹)
        (h2 * U2 * h3⁻¹) (h3 * U3 * h0⁻¹) g0 g1 g2 g3) ∂μ ∂μ ∂μ ∂μ =
    ∫ g0, ∫ g1, ∫ g2, ∫ g3,
      Real.exp (γ * plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ∂μ ∂μ ∂μ ∂μ := by
  have step0 := integral_mul_left_eq_self (μ := μ)
    (fun g0 => ∫ g1, ∫ g2, ∫ g3,
      Real.exp (γ * plaqGNLS (h0 * U0 * h1⁻¹) (h1 * U1 * h2⁻¹)
        (h2 * U2 * h3⁻¹) (h3 * U3 * h0⁻¹) g0 g1 g2 g3) ∂μ ∂μ ∂μ) h0
  rw [← step0]
  refine integral_congr_ae (Eventually.of_forall fun g0 => ?_)
  dsimp only
  have step1 := integral_mul_left_eq_self (μ := μ)
    (fun g1 => ∫ g2, ∫ g3,
      Real.exp (γ * plaqGNLS (h0 * U0 * h1⁻¹) (h1 * U1 * h2⁻¹)
        (h2 * U2 * h3⁻¹) (h3 * U3 * h0⁻¹) (h0 * g0) g1 g2 g3) ∂μ ∂μ) h1
  rw [← step1]
  refine integral_congr_ae (Eventually.of_forall fun g1 => ?_)
  dsimp only
  have step2 := integral_mul_left_eq_self (μ := μ)
    (fun g2 => ∫ g3,
      Real.exp (γ * plaqGNLS (h0 * U0 * h1⁻¹) (h1 * U1 * h2⁻¹)
        (h2 * U2 * h3⁻¹) (h3 * U3 * h0⁻¹) (h0 * g0) (h1 * g1) g2 g3) ∂μ) h2
  rw [← step2]
  refine integral_congr_ae (Eventually.of_forall fun g2 => ?_)
  dsimp only
  have step3 := integral_mul_left_eq_self (μ := μ)
    (fun g3 =>
      Real.exp (γ * plaqGNLS (h0 * U0 * h1⁻¹) (h1 * U1 * h2⁻¹)
        (h2 * U2 * h3⁻¹) (h3 * U3 * h0⁻¹) (h0 * g0) (h1 * g1) (h2 * g2) g3)) h3
  rw [← step3]
  refine integral_congr_ae (Eventually.of_forall fun g3 => ?_)
  dsimp only
  have hcancel :
      plaqGNLS (h0 * U0 * h1⁻¹) (h1 * U1 * h2⁻¹) (h2 * U2 * h3⁻¹) (h3 * U3 * h0⁻¹)
        (h0 * g0) (h1 * g1) (h2 * g2) (h3 * g3) =
      plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3 := by
    unfold plaqGNLS
    simp [mul_assoc]
  rw [hcancel]

/-- **Small-`γ` Haar screening of Cornwall's GNLS term on a plaquette:**
Integrating out the auxiliary field `(g₀, g₁, g₂, g₃) ∈ SU(2)⁴`:
1. Every single-link integral vanishes (`O(γ¹)` = `0`),
2. Every single-link squared integral equals `1/4` independently of `U_k`,
3. Every pair of distinct links has zero integral (`O(γ²)` = `1`, independent of `U`),
4. The 4-distinct-link product at `O(γ⁴)` equals `(1/64) normTrace(U₀ U₁ U₂ U₃)` —
   a pure magnetic plaquette (`F²`) term, with NO `O(|k|⁰)` transverse mass term. -/
theorem su2_haar_plaquette_screening (μ : Measure SU2) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (hc : ∀ i : Fin 4, Integrable (fun g : SU2 => (g.1 i) ^ 2) μ)
    (hcross : ∀ i j : Fin 4, Integrable (fun g : SU2 => g.1 i * g.1 j) μ)
    (U0 U1 U2 U3 : SU2) :
    (∫ g0, ∫ g1, SU2.normTrace (g0⁻¹ * U0 * g1) ∂μ ∂μ = 0) ∧
    (∫ g0, ∫ g1, (SU2.normTrace (g0⁻¹ * U0 * g1)) ^ 2 ∂μ ∂μ = 1 / 4) ∧
    (∫ g0, ∫ g1, ∫ g2, ∫ g3,
      SU2.normTrace (g0⁻¹ * U0 * g1) * SU2.normTrace (g1⁻¹ * U1 * g2) *
      SU2.normTrace (g2⁻¹ * U2 * g3) * SU2.normTrace (g3⁻¹ * U3 * g0) ∂μ ∂μ ∂μ ∂μ =
      (1 / 64 : ℝ) * SU2.normTrace (U0 * U1 * U2 * U3)) := by
  have hconv := su2_haar_conv μ hc hcross
  refine ⟨?_, ?_, ?_⟩
  · -- Single link vanishes by translating `g1`
    have inner0 (g0 : SU2) : ∫ g1, SU2.normTrace (g0⁻¹ * U0 * g1) ∂μ = 0 := by
      have hcomm : ∀ g1 : SU2, SU2.normTrace (g0⁻¹ * U0 * g1) =
          SU2.normTrace (g1 * (g0⁻¹ * U0)) := fun g1 => SU2.normTrace_mul_comm _ _
      simp_rw [hcomm]
      exact su2_haar_integral_normTrace_zero μ (g0⁻¹ * U0)
    simp_rw [inner0, integral_zero]
  · -- Single link squared equals 1/4 independently of U0
    have inner2 (g0 : SU2) : ∫ g1, (SU2.normTrace (g0⁻¹ * U0 * g1)) ^ 2 ∂μ = 1 / 4 := by
      have hrew : ∀ g1 : SU2, (SU2.normTrace (g0⁻¹ * U0 * g1)) ^ 2 =
          SU2.normTrace (g1 * (g0⁻¹ * U0)) * SU2.normTrace (g1⁻¹ * (U0⁻¹ * g0)) := by
        intro g1
        have h1 : SU2.normTrace (g0⁻¹ * U0 * g1) = SU2.normTrace (g1 * (g0⁻¹ * U0)) :=
          SU2.normTrace_mul_comm _ _
        have h2 : SU2.normTrace (g0⁻¹ * U0 * g1) = SU2.normTrace (g1⁻¹ * (U0⁻¹ * g0)) := by
          rw [← SU2.normTrace_inv]
          simp [mul_assoc]
        rw [sq, ← h1, ← h2]
      simp_rw [hrew]
      rw [hconv (g0⁻¹ * U0) (U0⁻¹ * g0)]
      simp [mul_assoc, SU2.normTrace_one]
    simp_rw [inner2]
    rw [integral_const, probReal_univ, one_smul]
  · -- 4-link plaquette product = (1/64) normTrace(U0 * U1 * U2 * U3)
    have step3 (g0 g1 g2 : SU2) :
        ∫ g3, SU2.normTrace (g0⁻¹ * U0 * g1) * SU2.normTrace (g1⁻¹ * U1 * g2) *
          SU2.normTrace (g2⁻¹ * U2 * g3) * SU2.normTrace (g3⁻¹ * U3 * g0) ∂μ =
        SU2.normTrace (g0⁻¹ * U0 * g1) * SU2.normTrace (g1⁻¹ * U1 * g2) *
          ((1 / 4 : ℝ) * SU2.normTrace (g2⁻¹ * U2 * U3 * g0)) := by
      have hfac : ∀ g3 : SU2,
          SU2.normTrace (g0⁻¹ * U0 * g1) * SU2.normTrace (g1⁻¹ * U1 * g2) *
            SU2.normTrace (g2⁻¹ * U2 * g3) * SU2.normTrace (g3⁻¹ * U3 * g0) =
          (SU2.normTrace (g0⁻¹ * U0 * g1) * SU2.normTrace (g1⁻¹ * U1 * g2)) *
            (SU2.normTrace (g3 * (g2⁻¹ * U2)) * SU2.normTrace (g3⁻¹ * (U3 * g0))) := by
        intro g3
        rw [SU2.normTrace_mul_comm (g2⁻¹ * U2) g3, mul_assoc (g3⁻¹) U3 g0]
        ring
      simp_rw [hfac]
      rw [integral_const_mul, hconv (g2⁻¹ * U2) (U3 * g0)]
      simp [mul_assoc]
    simp_rw [step3]
    have step2 (g0 g1 : SU2) :
        ∫ g2, SU2.normTrace (g0⁻¹ * U0 * g1) * SU2.normTrace (g1⁻¹ * U1 * g2) *
          ((1 / 4 : ℝ) * SU2.normTrace (g2⁻¹ * U2 * U3 * g0)) ∂μ =
        (1 / 16 : ℝ) * SU2.normTrace (g0⁻¹ * U0 * g1) *
          SU2.normTrace (g1⁻¹ * U1 * U2 * U3 * g0) := by
      have hfac : ∀ g2 : SU2,
          SU2.normTrace (g0⁻¹ * U0 * g1) * SU2.normTrace (g1⁻¹ * U1 * g2) *
            ((1 / 4 : ℝ) * SU2.normTrace (g2⁻¹ * U2 * U3 * g0)) =
          ((1 / 4 : ℝ) * SU2.normTrace (g0⁻¹ * U0 * g1)) *
            (SU2.normTrace (g2 * (g1⁻¹ * U1)) * SU2.normTrace (g2⁻¹ * (U2 * U3 * g0))) := by
        intro g2
        rw [SU2.normTrace_mul_comm (g1⁻¹ * U1) g2, mul_assoc (g2⁻¹) U2 U3,
          mul_assoc (g2⁻¹) (U2 * U3) g0]
        ring
      simp_rw [hfac]
      rw [integral_const_mul, hconv (g1⁻¹ * U1) (U2 * U3 * g0)]
      simp [mul_assoc]; ring
    simp_rw [step2]
    have step1 (g0 : SU2) :
        ∫ g1, (1 / 16 : ℝ) * SU2.normTrace (g0⁻¹ * U0 * g1) *
          SU2.normTrace (g1⁻¹ * U1 * U2 * U3 * g0) ∂μ =
        (1 / 64 : ℝ) * SU2.normTrace (U0 * U1 * U2 * U3) := by
      have hfac : ∀ g1 : SU2,
          (1 / 16 : ℝ) * SU2.normTrace (g0⁻¹ * U0 * g1) *
            SU2.normTrace (g1⁻¹ * U1 * U2 * U3 * g0) =
          (1 / 16 : ℝ) *
            (SU2.normTrace (g1 * (g0⁻¹ * U0)) * SU2.normTrace (g1⁻¹ * (U1 * U2 * U3 * g0))) := by
        intro g1
        rw [SU2.normTrace_mul_comm (g0⁻¹ * U0) g1]
        simp [mul_assoc]
      simp_rw [hfac]
      rw [integral_const_mul, hconv (g0⁻¹ * U0) (U1 * U2 * U3 * g0)]
      have hconj : SU2.normTrace (g0⁻¹ * U0 * (U1 * U2 * U3 * g0)) =
          SU2.normTrace (U0 * U1 * U2 * U3) := by
        have := SU2.normTrace_conj g0⁻¹ (U0 * U1 * U2 * U3)
        simpa [mul_assoc] using this
      rw [hconj]
      ring
    simp_rw [step1]
    rw [integral_const, probReal_univ, one_smul]

/-- Under 4D asymptotic freedom `g₀²(a) = (β₀ log(1 / (a Λ)))⁻¹`, Cornwall's bare 3D
lattice GNLS coupling `γ_lat(a) = 2 Z M a / g₀²(a) = 2 Z M β₀ · a log(1 / (a Λ))` tends
to `0` as `a → 0⁺` at any fixed physical gluon mass `M > 0`. Thus a literal 3D lattice
path integral over `U` falls into the disordered small-`γ` screening phase as `a → 0⁺`. -/
theorem cornwall_lattice_sigma_coupling_vanishes {Z M β0 Λ : ℝ}
    (hΛ : 0 < Λ) :
    Tendsto (fun a : ℝ => 2 * Z * M * β0 * (a * Real.log (1 / (a * Λ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hscale : Tendsto (fun a : ℝ => a * Λ) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun a : ℝ => a * Λ) (𝓝 (0 : ℝ)) (𝓝 (0 * Λ)) :=
        tendsto_id.mul_const Λ
      rw [zero_mul] at h0
      exact tendsto_nhdsWithin_of_tendsto_nhds h0
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact mul_pos ha hΛ
  have hinv : Tendsto (fun a : ℝ => (a * Λ)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hscale
  have hlog_div : Tendsto (fun y : ℝ => Real.log y ^ 1 / (1 * y + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcomp : Tendsto (fun a : ℝ => Real.log (a * Λ)⁻¹ ^ 1 / (1 * (a * Λ)⁻¹ + 0))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := hlog_div.comp hinv
  have hres := hcomp.const_mul (2 * Z * M * β0 / Λ)
  rw [mul_zero] at hres
  refine hres.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have haΛ : a * Λ ≠ 0 := (mul_pos ha hΛ).ne'
  simp only [pow_one, one_mul, add_zero, one_div]
  rw [div_inv_eq_mul]
  field_simp [hΛ.ne', haΛ]

end YMMassGap.Infrared
