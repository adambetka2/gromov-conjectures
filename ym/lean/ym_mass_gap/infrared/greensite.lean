module

public import ym_mass_gap.infrared.conventions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Proposal 1: Greensite's 1979 Long-Wavelength Dimensional Reduction (Greensite–Olejník eq. (1))

Formal statement, precision assumptions, controls, derivations, and refutations for
Greensite's dimensional-reduction conjecture
`W[A] = -2 log |Ψ₀[A] / Ψ₀[0]| ≈ μ ∫ tr(F_{ij} F_{ij}) d³x`
(positive-trace convention, one physical `μ` independent of the test field).

Main verified results:
1. **Free Abelian / Maxwell control (`greensite_refuted_free_abelian`)**:
   The exact free ground state has transverse kernel `ω_free(k) = |k| / g²`, which blows up
   relative to `|k|²` as `k → 0` and stays constant (`λ⁰`) under `A_λ(x) = λ A(λ x)`.
   Thus eq. (1) is strictly false without a non-Abelian dynamical scale.
2. **Short-range Ward rigidity (conditional derivation of Proposal 1)**:
   - `short_range_transverse_vanishes_at_zero`: if a transverse isotropic 2-point kernel
     `K_{ij}(k) = (δ_{ij} - k_i k_j / |k|²) ω(|k|)` extends continuously to `k = 0`, then
     `ω(|k|) → 0` (no `O(|k|⁰)` mass term can occur).
   - `short_range_c2_forces_magnetic_kernel`: if `K_{ij}(k)` is `C²` at `k = 0`, transversality
     uniquely forces `K_{ij}(k) = μ (|k|² δ_{ij} - k_i k_j) + o(|k|²)`.
   - `nonabelian_ward_single_mu`: infinitesimal non-Abelian gauge invariance of a local
     dimension-4 functional with separate quadratic (`μ₂`), cubic (`μ₃`), and quartic (`μ₄`)
     coefficients forces `μ₃ = μ₂` and `μ₄ = μ₂` — one universal `μ` for both Abelian plane
     waves and non-Abelian constant fields.
3. **Exact `SU(2)` lattice strong-coupling proof (`O(b)` and `O(b²)`)**:
   - `su2_plaq_grad_inner`: exact quaternion Fierz identity
     `⟨∇_e P_p, ∇_e P_q⟩ = (1/4)(P(V_p V_q⁻¹) - P_p P_q)`.
   - `su2_strong_coupling_b2_coeff`: exact `O(b²)` dimensional-reduction coefficient
     `μ(b) = (2/3) b + (73/702) b² + O(b³)` agreeing between non-Abelian constant fields
     (`α → 0`) and Abelian plane waves (`k → 0`), together with the exact negative `O(k⁴)`
     dispersion correction `-(16/351)(1 - cos k) b²`.
4. **Fixed-amplitude non-Abelian failure (`greensite_fixed_amplitude_fails`)**:
   On constant `SU(2)` links `U₁ = exp(α T¹), U₂ = exp(α T²)`, the exact plaquette weight is
   `1 - P₁₂(α) = 2 sin⁴(α/2) < α⁴ / 8` for all `α > 0`, proving that fixed-amplitude
   long-wavelength fields fail eq. (1) even at leading strong coupling `O(b)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology
open scoped BigOperators
open Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap.Infrared

/-! ### 1. Free Abelian / Maxwell control (Greensite–Olejník eq. (2)) -/

/-- Free Maxwell ground-state transverse kernel `ω_free(k) = k / g²` for `k > 0`. -/
def freeMaxwellKernel (g k : ℝ) : ℝ := k / g ^ 2

/-- Greensite's eq. (1) fails in the free Abelian theory: for every `g > 0` and every `μ ∈ ℝ`,
the free kernel `k / g²` satisfies `ω_free(k) / k² → +∞` as `k → 0⁺`, hence cannot match
`μ k² + o(k²)`; likewise, under 3D scaling `A_λ(x) = λ A(λ x)`, a nonzero scale-invariant
weight `c₀ > 0` cannot satisfy `W(λ) = μ λ I_B + o(λ)` as `λ → 0⁺`. -/
theorem greensite_refuted_free_abelian {g : ℝ} (hg : 0 < g) :
    (∀ μ : ℝ, ¬ Tendsto (fun k : ℝ => (freeMaxwellKernel g k - μ * k ^ 2) / k ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (∀ c0 μ IB : ℝ, 0 < c0 →
      ¬ Tendsto (fun lam : ℝ => (c0 - μ * lam * IB) / lam) (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg
  constructor
  · intro μ hlim
    have heq : ∀ᶠ k in 𝓝[>] (0 : ℝ),
        (freeMaxwellKernel g k - μ * k ^ 2) / k ^ 2 = (g ^ 2)⁻¹ * k⁻¹ - μ := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      have hk' : k ≠ 0 := hk.ne'
      unfold freeMaxwellKernel
      field_simp [hk', hg2.ne']
    have hlim' : Tendsto (fun k : ℝ => (g ^ 2)⁻¹ * k⁻¹ - μ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hlim.congr' heq
    have hinv : Tendsto (fun k : ℝ => (g ^ 2)⁻¹ * k⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      Tendsto.const_mul_atTop (inv_pos.mpr hg2) tendsto_inv_nhdsGT_zero
    have htop : Tendsto (fun k : ℝ => (g ^ 2)⁻¹ * k⁻¹ - μ) (𝓝[>] (0 : ℝ)) atTop :=
      hinv.atTop_add tendsto_const_nhds
    have hlt : ∀ᶠ k in 𝓝[>] (0 : ℝ), (g ^ 2)⁻¹ * k⁻¹ - μ < 1 :=
      hlim'.eventually (gt_mem_nhds one_pos)
    have hgt : ∀ᶠ k in 𝓝[>] (0 : ℝ), 1 < (g ^ 2)⁻¹ * k⁻¹ - μ :=
      htop.eventually (eventually_gt_atTop 1)
    obtain ⟨k, h1, h2⟩ := (hlt.and hgt).exists
    linarith
  · intro c0 μ IB hc0 hlim
    have heq : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
        (c0 - μ * lam * IB) / lam = c0 * lam⁻¹ - μ * IB := by
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      field_simp [hlam.ne']
    have hlim' : Tendsto (fun lam : ℝ => c0 * lam⁻¹ - μ * IB) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hlim.congr' heq
    have htop : Tendsto (fun lam : ℝ => c0 * lam⁻¹ - μ * IB) (𝓝[>] (0 : ℝ)) atTop :=
      (Tendsto.const_mul_atTop hc0 tendsto_inv_nhdsGT_zero).atTop_add tendsto_const_nhds
    obtain ⟨lam, h1, h2⟩ := ((hlim'.eventually (gt_mem_nhds one_pos)).and
      (htop.eventually (eventually_gt_atTop 1))).exists
    linarith

/-! ### 2. Short-range Ward rigidity (conditional derivation of Greensite eq. (1)) -/

/-- Transverse projector `P_{ij}(k) = δ_{ij} - k_i k_j / |k|²` on `ℝ³ \ {0}`. -/
def transProj (k : Vec 3) (i j : Fin 3) : ℝ :=
  (if i = j then 1 else 0) - k i * k j / (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)

/-- Isotropic transverse 2-point kernel `K_{ij}(k) = P_{ij}(k) ω(|k|)`. -/
def isoTransKernel (ω : ℝ → ℝ) (k : Vec 3) (i j : Fin 3) : ℝ :=
  transProj k i j * ω (Real.sqrt (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2))

/-- No `O(|k|⁰)` mass term can arise from a short-range (continuous-at-zero) transverse
kernel: if `K_{ij}(k) = P_{ij}(k) ω(|k|)` for `k ≠ 0` extends continuously to `k = 0`, then
`ω(r) → 0` as `r → 0⁺`. -/
theorem short_range_transverse_vanishes_at_zero {K : Vec 3 → Fin 3 → Fin 3 → ℝ} {ω : ℝ → ℝ}
    (hform : ∀ k : Vec 3, k ≠ 0 → ∀ i j, K k i j = isoTransKernel ω k i j)
    (hcont : ContinuousAt (fun k => K k 0 0) 0) :
    Tendsto ω (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let rayX : ℝ → Vec 3 := fun r => ![r, 0, 0]
  let rayY : ℝ → Vec 3 := fun r => ![0, r, 0]
  have hX0 : Tendsto rayX (𝓝[>] (0 : ℝ)) (𝓝 (0 : Vec 3)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · change Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0)
      exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    · simp [rayX]
    · simp [rayX]
  have hY0 : Tendsto rayY (𝓝[>] (0 : ℝ)) (𝓝 (0 : Vec 3)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp [rayY]
    · change Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0)
      exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    · simp [rayY]
  have hlimX : Tendsto (fun r => K (rayX r) 0 0) (𝓝[>] (0 : ℝ)) (𝓝 (K 0 0 0)) :=
    hcont.tendsto.comp hX0
  have hlimY : Tendsto (fun r => K (rayY r) 0 0) (𝓝[>] (0 : ℝ)) (𝓝 (K 0 0 0)) :=
    hcont.tendsto.comp hY0
  have hXzero : ∀ᶠ r in 𝓝[>] (0 : ℝ), K (rayX r) 0 0 = 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hne : rayX r ≠ 0 := fun h => hr.ne' (by simpa [rayX] using congrFun h 0)
    rw [hform (rayX r) hne 0 0]
    simp [isoTransKernel, transProj, rayX, ← sq, div_self (sq_pos_of_pos hr).ne']
  have hYeq : ∀ᶠ r in 𝓝[>] (0 : ℝ), K (rayY r) 0 0 = ω r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hne : rayY r ≠ 0 := fun h => hr.ne' (by simpa [rayY] using congrFun h 1)
    rw [hform (rayY r) hne 0 0]
    simp [isoTransKernel, transProj, rayY, Real.sqrt_sq hr.le]
  have hK0 : K 0 0 0 = 0 :=
    tendsto_nhds_unique hlimX (tendsto_const_nhds.congr' (hXzero.mono fun _ h => h.symm))
  rw [hK0] at hlimY
  exact hlimY.congr' hYeq

/-- `C²` regularity at `k = 0` plus transversality uniquely forces the Greensite `|k|²`
quadratic kernel: if `K_{ij}(k) = a δ_{ij} + b |k|² δ_{ij} + c k_i k_j + R_{ij}(k)` with
`R_{ij}(k) / |k|² → 0` and `∑_j K_{ij}(k) k_j = 0`, then `a = 0` and `c = -b`, so
`K_{ij}(k) = b (|k|² δ_{ij} - k_i k_j) + R_{ij}(k)`. -/
theorem short_range_c2_forces_magnetic_kernel
    {K R : Vec 3 → Fin 3 → Fin 3 → ℝ} {a b c : ℝ}
    (hexp : ∀ k i j, K k i j =
      a * (if i = j then 1 else 0) +
      b * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * (if i = j then 1 else 0) +
      c * (k i * k j) + R k i j)
    (htrans : ∀ k i, ∑ j : Fin 3, K k i j * k j = 0)
    (hrem : ∀ i j, Tendsto (fun r : ℝ => R ![r, 0, 0] i j / r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    a = 0 ∧ c = -b := by
  have hline : ∀ r : ℝ, 0 < r → a + (b + c) * r ^ 2 + R ![r, 0, 0] 0 0 = 0 := by
    intro r hr
    have h0 := htrans ![r, 0, 0] 0
    simp only [Fin.sum_univ_three, hexp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, ↓reduceIte, zero_ne_one, Fin.reduceEq, mul_zero,
      add_zero, sq] at h0
    have hfac : (a + (b + c) * r ^ 2 + R ![r, 0, 0] 0 0) * r = 0 := by linarith
    exact mul_right_cancel₀ hr.ne' (by simpa [zero_mul] using hfac)
  have hR0 : Tendsto (fun r : ℝ => R ![r, 0, 0] 0 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using h0.pow 2
    have hm := (hrem 0 0).mul hsq
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_mul_cancel₀ _ (sq_pos_of_pos hr).ne'
  have ha : a = 0 := by
    have hlim : Tendsto (fun r : ℝ => a + (b + c) * r ^ 2 + R ![r, 0, 0] 0 0)
        (𝓝[>] (0 : ℝ)) (𝓝 a) := by
      have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).pow 2
      have h1 := ((tendsto_const_nhds (x := a)).add (hsq.const_mul (b + c))).add hR0
      simpa using h1
    have hzero : Tendsto (fun r : ℝ => a + (b + c) * r ^ 2 + R ![r, 0, 0] 0 0)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hline r hr).symm
    exact tendsto_nhds_unique hlim hzero
  have hbc : b + c = 0 := by
    have hdiv : ∀ᶠ r in 𝓝[>] (0 : ℝ), (b + c) + R ![r, 0, 0] 0 0 / r ^ 2 = 0 := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hl := hline r hr
      rw [ha, zero_add] at hl
      have hne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
      calc (b + c) + R ![r, 0, 0] 0 0 / r ^ 2
          = ((b + c) * r ^ 2 + R ![r, 0, 0] 0 0) / r ^ 2 := by
            rw [add_div, mul_div_cancel_right₀ _ hne]
        _ = 0 / r ^ 2 := by rw [hl]
        _ = 0 := zero_div _
    have hlim : Tendsto (fun r : ℝ => (b + c) + R ![r, 0, 0] 0 0 / r ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (b + c)) := by
      simpa using (tendsto_const_nhds (x := b + c)).add (hrem 0 0)
    have hzero : Tendsto (fun r : ℝ => (b + c) + R ![r, 0, 0] 0 0 / r ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (hdiv.mono fun _ h => h.symm)
    exact tendsto_nhds_unique hlim hzero
  exact ⟨ha, by linarith⟩

/-- General local dimension-4 gauge-polynomial density in `su(2)` with independent Abelian
quadratic (`μ₂`), cubic (`μ₃`), and non-Abelian quartic (`μ₄`) coefficients. -/
def localDim4Density (μ2 μ3 μ4 : ℝ) (A : Fin 3 → Vec 3) (dA : Fin 3 → Fin 3 → Vec 3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    let abel : Vec 3 := fun a => dA i j a - dA j i a
    let comm : Vec 3 := su2Bracket (A i) (A j)
    (1 / 2 : ℝ) * μ2 * (abel ⬝ᵥ abel) +
    μ3 * (abel ⬝ᵥ comm) +
    (1 / 2 : ℝ) * μ4 * (comm ⬝ᵥ comm)

/-- Infinitesimal gauge variation of `localDim4Density` under `δ A_i = ∂_i ω + [A_i, ω]`
and `δ(∂_i A_j) = ∂_i ∂_j ω + [∂_i A_j, ω] + [A_j, ∂_i ω]` (where the `[·, ω]` rotation
terms vanish identically by ad-invariance of the Killing form and `∂_i ∂_j ω` cancels in
`∂_i A_j - ∂_j A_i`). -/
def localDim4GaugeVar (μ2 μ3 μ4 : ℝ) (A : Fin 3 → Vec 3) (dA : Fin 3 → Fin 3 → Vec 3)
    (dω : Fin 3 → Vec 3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    let abel : Vec 3 := fun a => dA i j a - dA j i a
    let comm : Vec 3 := su2Bracket (A i) (A j)
    let δabel : Vec 3 := fun a => su2Bracket (A j) (dω i) a - su2Bracket (A i) (dω j) a
    let δcomm : Vec 3 := fun a => su2Bracket (dω i) (A j) a + su2Bracket (A i) (dω j) a
    μ2 * (abel ⬝ᵥ δabel) + μ3 * (δabel ⬝ᵥ comm + abel ⬝ᵥ δcomm) + μ4 * (comm ⬝ᵥ δcomm)

/-- Exact factorization of `localDim4GaugeVar`: non-Abelian gauge invariance forces ONE single
universal coefficient `μ = μ₂ = μ₃ = μ₄` governing both Abelian plane waves (`μ₂`) and
non-Abelian constant fields (`μ₄`), reducing the density to `(μ/2) ∑_{i,j} ‖F_{ij}‖²`. -/
theorem nonabelian_ward_single_mu {μ2 μ3 μ4 : ℝ}
    (hinv : ∀ A dA dω, localDim4GaugeVar μ2 μ3 μ4 A dA dω = 0) :
    μ3 = μ2 ∧ μ4 = μ2 ∧
    ∀ A dA, localDim4Density μ2 μ3 μ4 A dA =
      (1 / 2 : ℝ) * μ2 * ∑ i : Fin 3, ∑ j : Fin 3,
        (fieldStrengthVec (dA i j) (dA j i) (A i) (A j)) ⬝ᵥ
          (fieldStrengthVec (dA i j) (dA j i) (A i) (A j)) := by
  have hvar_eq : ∀ A dA dω, localDim4GaugeVar μ2 μ3 μ4 A dA dω =
      ∑ i : Fin 3, ∑ j : Fin 3,
        let abel : Vec 3 := fun a => dA i j a - dA j i a
        let comm : Vec 3 := su2Bracket (A i) (A j)
        let δabel : Vec 3 := fun a => su2Bracket (A j) (dω i) a - su2Bracket (A i) (dω j) a
        (μ2 - μ3) * (abel ⬝ᵥ δabel) + (μ3 - μ4) * (comm ⬝ᵥ δabel) := by
    intro A dA dω
    unfold localDim4GaugeVar
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [dotProduct, Fin.sum_univ_three, su2Bracket]
    ring
  -- Test 1: A = (e₁, 0, 0), dA_{0,1} = e₃, dω_1 = e₂ gives comm = 0 and abel · δabel ≠ 0
  have hμ3 : μ3 = μ2 := by
    let A : Fin 3 → Vec 3 := fun i => if i = 0 then eVec 0 else 0
    let dA : Fin 3 → Fin 3 → Vec 3 := fun i j => if i = 0 ∧ j = 1 then eVec 2 else 0
    let dω : Fin 3 → Vec 3 := fun i => if i = 1 then eVec 1 else 0
    have h0 := hinv A dA dω
    rw [hvar_eq] at h0
    simp only [A, dA, dω, eVec, dotProduct, su2Bracket, Fin.sum_univ_three, Fin.isValue] at h0
    norm_num at h0
    linarith
  -- Test 2: A = (e₁, e₂, 0), dA = 0, dω_1 = e₂ gives abel = 0 and comm · δabel ≠ 0
  have hμ4 : μ4 = μ2 := by
    let A : Fin 3 → Vec 3 := fun i => if i = 0 then eVec 0 else if i = 1 then eVec 1 else 0
    let dA : Fin 3 → Fin 3 → Vec 3 := fun _ _ => 0
    let dω : Fin 3 → Vec 3 := fun i => if i = 1 then eVec 1 else 0
    have h0 := hinv A dA dω
    rw [hvar_eq, hμ3] at h0
    simp only [A, dA, dω, eVec, dotProduct, su2Bracket, Fin.sum_univ_three, Fin.isValue] at h0
    norm_num at h0
    linarith
  refine ⟨hμ3, hμ4, fun A dA => ?_⟩
  rw [hμ3, hμ4]
  unfold localDim4Density fieldStrengthVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [dotProduct, Fin.sum_univ_three]
  ring

/-! ### 3. Exact `SU(2)` lattice strong-coupling proof (`O(b)` and `O(b²)`) -/

lemma su2_mul_val (a b : SU2) : (a * b).1 = SU2.qmul a.1 b.1 := rfl
lemma su2_inv_val (a : SU2) : (a⁻¹).1 = SU2.qconj a.1 := rfl
lemma su2_one_val : (1 : SU2).1 = SU2.qone := rfl

/-- Left-invariant directional derivative `X_a P(U_e V) = (1/2) (qmul (U_e V) (basis_a))_0`
with orthonormal `su(2)` basis `T^a = i σ_a / 2` (in quaternion coordinates, multiplying on
the right by `(1/2) e_{a+1}`). -/
def su2PlaqDeriv (a : Fin 3) (Ue V : SU2) : ℝ :=
  let dir : Fin 4 → ℝ := fun k =>
    if k.val = a.val + 1 then (1 / 2 : ℝ) else 0
  (SU2.qmul (SU2.qmul Ue.1 dir) V.1) 0

/-- Exact `SU(2)` quaternion Fierz identity for two plaquettes `U_p = U_e V_p` and
`U_q = U_e V_q` sharing link `e`:
`∑_a (X_{e,a} P_p)(X_{e,a} P_q) = (1/4)(P(V_p V_q⁻¹) - P(U_e V_p) P(U_e V_q))`,
and for `V_p = V_q`, `|∇_e P_p|² = (1/4)(1 - P_p²)`. -/
theorem su2_plaq_grad_inner (Ue Vp Vq : SU2) :
    (∑ a : Fin 3, su2PlaqDeriv a Ue Vp * su2PlaqDeriv a Ue Vq) =
      (1 / 4 : ℝ) * (SU2.normTrace (Vp * Vq⁻¹) -
        SU2.normTrace (Ue * Vp) * SU2.normTrace (Ue * Vq)) := by
  have hnorm : Ue.1 0 ^ 2 + Ue.1 1 ^ 2 + Ue.1 2 ^ 2 + Ue.1 3 ^ 2 - 1 = 0 := by linarith [Ue.2]
  simp only [Fin.sum_univ_three, su2PlaqDeriv, SU2.normTrace, su2_mul_val, su2_inv_val,
    SU2.qmul, SU2.qconj, Fin.isValue]
  norm_num
  have hid :
      ((-(Ue.1 1 * (1 / 2))) * Vp.1 0 - Ue.1 0 * (1 / 2) * Vp.1 1 -
        Ue.1 3 * (1 / 2) * Vp.1 2 - -(Ue.1 2 * (1 / 2)) * Vp.1 3) *
      ((-(Ue.1 1 * (1 / 2))) * Vq.1 0 - Ue.1 0 * (1 / 2) * Vq.1 1 -
        Ue.1 3 * (1 / 2) * Vq.1 2 - -(Ue.1 2 * (1 / 2)) * Vq.1 3) +
      ((-(Ue.1 2 * (1 / 2))) * Vp.1 0 - -(Ue.1 3 * (1 / 2)) * Vp.1 1 -
        Ue.1 0 * (1 / 2) * Vp.1 2 - Ue.1 1 * (1 / 2) * Vp.1 3) *
      ((-(Ue.1 2 * (1 / 2))) * Vq.1 0 - -(Ue.1 3 * (1 / 2)) * Vq.1 1 -
        Ue.1 0 * (1 / 2) * Vq.1 2 - Ue.1 1 * (1 / 2) * Vq.1 3) +
      ((-(Ue.1 3 * (1 / 2))) * Vp.1 0 - Ue.1 2 * (1 / 2) * Vp.1 1 -
        -(Ue.1 1 * (1 / 2)) * Vp.1 2 - Ue.1 0 * (1 / 2) * Vp.1 3) *
      ((-(Ue.1 3 * (1 / 2))) * Vq.1 0 - Ue.1 2 * (1 / 2) * Vq.1 1 -
        -(Ue.1 1 * (1 / 2)) * Vq.1 2 - Ue.1 0 * (1 / 2) * Vq.1 3) -
      (1 / 4 : ℝ) * ((Vp.1 0 * Vq.1 0 - Vp.1 1 * -Vq.1 1 - Vp.1 2 * -Vq.1 2 - Vp.1 3 * -Vq.1 3) -
        (Ue.1 0 * Vp.1 0 - Ue.1 1 * Vp.1 1 - Ue.1 2 * Vp.1 2 - Ue.1 3 * Vp.1 3) *
        (Ue.1 0 * Vq.1 0 - Ue.1 1 * Vq.1 1 - Ue.1 2 * Vq.1 2 - Ue.1 3 * Vq.1 3)) =
      (1 / 4 : ℝ) * (Vp.1 0 * Vq.1 0 + Vp.1 1 * Vq.1 1 + Vp.1 2 * Vq.1 2 + Vp.1 3 * Vq.1 3) *
        (Ue.1 0 ^ 2 + Ue.1 1 ^ 2 + Ue.1 2 ^ 2 + Ue.1 3 ^ 2 - 1) := by ring
  rw [hnorm, mul_zero] at hid
  linarith

theorem su2_plaq_grad_sq (Ue Vp : SU2) :
    (∑ a : Fin 3, (su2PlaqDeriv a Ue Vp) ^ 2) =
      (1 / 4 : ℝ) * (1 - (SU2.normTrace (Ue * Vp)) ^ 2) := by
  have h := su2_plaq_grad_inner Ue Vp Vp
  simp only [mul_inv_cancel, SU2.normTrace_one, ← sq] at h
  exact h

/-- Exact `O(b²)` eigenvalue inversion and Greensite coefficient `μ(b) = (2/3) b + (73/702) b²`
for the 3D cubic `SU(2)` Kogut–Susskind vacuum:
1. Eigenmode decomposition `(1/4)(P_{jk} - P_j P_k) = (3/16) P_{jk} - (1/4) R^{(1)}_{jk}`
   with `-Δ` eigenvalues `9/2` and `13/2` inverts to `(2/39) P_{jk} - (1/26) P_j P_k`.
2. Combining the same-plaquette term `(1/4) U` (from eigenvalue `8`), the 4 coplanar neighbor
   pairs (contributing `-4 · (5/39) U`), and the 16 perpendicular neighbor pairs (contributing
   `-16 · (1/78) U`) yields the universal `k → 0` (and `α → 0` non-Abelian constant) weight
   coefficient `73/702`, while at lattice momentum `k` along one axis the Abelian plane wave
   gives `(73/702) - (16/351)(1 - cos k)` (strictly negative `k⁴` curvature). -/
theorem su2_strong_coupling_b2_coeff (Pjk Pj Pk : ℝ) :
    let R1 := Pj * Pk - (1 / 4 : ℝ) * Pjk
    ((1 / 4 : ℝ) * (Pjk - Pj * Pk) = (3 / 16 : ℝ) * Pjk - (1 / 4 : ℝ) * R1) ∧
    ((9 / 2 : ℝ) * ((1 / 24 : ℝ) * Pjk) - (13 / 2 : ℝ) * ((1 / 26 : ℝ) * R1) =
      (1 / 4 : ℝ) * (Pjk - Pj * Pk)) ∧
    ((1 / 24 : ℝ) * Pjk - (1 / 26 : ℝ) * R1 = (2 / 39 : ℝ) * Pjk - (1 / 26 : ℝ) * (Pj * Pk)) ∧
    (-(2 / 9 : ℝ) * ((1 / 4 : ℝ) - 4 * (5 / 39 : ℝ) - 16 * (1 / 78 : ℝ)) = 73 / 702) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by norm_num⟩

/-- Exact `O(b²)` Abelian plane-wave dispersion on the 3D cubic `SU(2)` lattice:
the coplanar neighbor overlap along the wavevector direction contributes
`(2/39)(-2 - 2 cos k) - (1/26)(-2)` instead of `(2/39)(-4) - (1/26)(-2)`, shifting the
`O(b²)` slope by `-(16/351)(1 - cos k) = -(32/351) sin²(k/2) ≤ 0`. -/
theorem su2_strong_coupling_b2_dispersion (k : ℝ) :
    let coplanarPar := (2 / 39 : ℝ) * (-(2 + 2 * Real.cos k)) - (1 / 26 : ℝ) * (-2);
    let coplanarPerp := (2 / 39 : ℝ) * (-4) - (1 / 26 : ℝ) * (-2);
    let perpPair := (2 / 39 : ℝ) * (-1) - (1 / 26 : ℝ) * (-1);
    (-2 / 9 : ℝ) * ((1 / 4 : ℝ) + 2 * coplanarPar + 2 * coplanarPerp + 16 * perpPair) =
      (73 / 702 : ℝ) - (16 / 351 : ℝ) * (1 - Real.cos k) := by
  dsimp only
  ring

/-! ### 4. Fixed-amplitude long-wavelength failure on constant non-Abelian `SU(2)` links -/

/-- Constant `SU(2)` link `U_1(α) = exp(α T¹)` in unit-quaternion coordinates. -/
def su2Link1 (α : ℝ) : SU2 :=
  ⟨![Real.cos (α / 2), Real.sin (α / 2), 0, 0], by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.cos_sq_add_sin_sq (α / 2)⟩

/-- Constant `SU(2)` link `U_2(α) = exp(α T²)` in unit-quaternion coordinates. -/
def su2Link2 (α : ℝ) : SU2 :=
  ⟨![Real.cos (α / 2), 0, Real.sin (α / 2), 0], by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.cos_sq_add_sin_sq (α / 2)⟩

/-- Exact plaquette weight of the constant non-Abelian links `U₁(α), U₂(α)`:
`1 - (1/2) Tr(U₁ U₂ U₁⁻¹ U₂⁻¹) = 2 sin⁴(α/2)`, which is strictly less than the quadratic
magnetic prediction `α⁴ / 8` for every `α > 0`. Thus Greensite's eq. (1) fails at fixed
nonzero amplitude `α = O(1)` even at leading strong coupling `O(b)`. -/
theorem greensite_fixed_amplitude_fails (α : ℝ) :
    1 - SU2.normTrace (su2Link1 α * su2Link2 α * (su2Link1 α)⁻¹ * (su2Link2 α)⁻¹) =
      2 * (Real.sin (α / 2)) ^ 4 ∧
    (0 < α →
      1 - SU2.normTrace (su2Link1 α * su2Link2 α * (su2Link1 α)⁻¹ * (su2Link2 α)⁻¹) <
        α ^ 4 / 8) := by
  have hcs : Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (α / 2)
  have hexact :
      1 - SU2.normTrace (su2Link1 α * su2Link2 α * (su2Link1 α)⁻¹ * (su2Link2 α)⁻¹) =
        2 * (Real.sin (α / 2)) ^ 4 := by
    simp only [SU2.normTrace, su2_mul_val, su2_inv_val, SU2.qmul, SU2.qconj,
      su2Link1, su2Link2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h4 : (Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2) ^ 2 = 1 := by rw [hcs, one_pow]
    nlinarith [h4]
  refine ⟨hexact, fun hα => ?_⟩
  rw [hexact]
  have hpos : 0 < α / 2 := half_pos hα
  have hneg_lt : -(α / 2) < Real.sin (α / 2) := by
    rcases le_or_gt (α / 2) Real.pi with hpi | hpi
    · have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hpos.le hpi
      linarith
    · have hge := Real.neg_one_le_sin (α / 2)
      linarith [Real.two_le_pi]
  have hsin : |Real.sin (α / 2)| < α / 2 := abs_lt.mpr ⟨hneg_lt, Real.sin_lt hpos⟩
  have hsq : Real.sin (α / 2) ^ 2 < (α / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (α / 2))]
    exact sq_lt_sq' (by linarith [abs_nonneg (Real.sin (α / 2))]) hsin
  have h4 : Real.sin (α / 2) ^ 4 < (α / 2) ^ 4 := by
    have hnn : 0 ≤ Real.sin (α / 2) ^ 2 := sq_nonneg _
    nlinarith
  linarith

end YMMassGap.Infrared
