module

public import ym_mass_gap.defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Trace Conventions, Anti-Hermitian Translation, and Cornwall Eqs. (41)–(43)

Translates Cornwall's anti-Hermitian matrix convention (hep-th/0702054, §II eqs. (3)–(5)
and §IV.B eqs. (41)–(43)) to the positive-trace Hermitian convention used by
Greensite–Olejník (arXiv:1310.6706, eq. (1)).

Main verified facts:
1. Exact matrix translation between Hermitian `t^a = σ_a / 2` and anti-Hermitian
   `T^a = -i t^a = (1 / 2i) σ_a` (with `Tr(t^a t^b) = (1/2) δ^{ab}` and
   `[T^a, T^b] = ε_{abc} T^c`), including exact equality of the positive-trace
   magnetic energy `Tr(F_{ij}^H F_{ij}^H) = -Tr(G_{ij}^{aH} G_{ij}^{aH})`.
2. General `SU(N)` gauge invariance and positivity of the gauged nonlinear sigma
   (GNLS) integrand `-Tr[(U⁻¹ D_i U)²] = Tr[(U⁻¹ D_i U)^* (U⁻¹ D_i U)] ≥ 0` under
   Cornwall's gauge transformation `A_i ↦ V A_i V⁻¹ + V ∂_i V⁻¹`, `U ↦ V U`.
3. Exact separation of Cornwall's strict inverse-mass expansion of `√(M² - ∇²)`
   (which yields `m₃ = √2 M ≠ M` and a positive `O(k⁴/M²)` Abelian FSE defect) from
   the heuristic `Z`-replacement `√(M² - ∇²) ↦ (Z/M)(M² - ∇²)` (eqs. (41)–(43),
   which fixes `m₃ = M` at the cost of failing to match the Taylor expansion of
   `√(M² + k²)` simultaneously at `O(k⁰)` and `O(k²)` for every `Z ∈ ℝ`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix
open Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap.Infrared

/-! ### 1. Positive-trace Hermitian vs. anti-Hermitian `su(2)` conventions -/

/-- Pauli matrices `σ₁, σ₂, σ₃` on `ℂ²`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

/-- Hermitian generators `t^a = σ_a / 2` obeying `Tr(t^a t^b) = (1/2) δ^{ab}`. -/
def hermGen (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • pauli a

/-- Anti-Hermitian generators `T^a = -i t^a = (1 / 2i) σ_a` (Cornwall eq. (4)). -/
def antiHermGen (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I) • hermGen a

/-- Hermitian Lie-algebra element `A^H = ∑_a v^a t^a`. -/
def hermMat (v : Vec 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin 3, (v a : ℂ) • hermGen a

/-- Anti-Hermitian Lie-algebra element `A^{aH} = ∑_a v^a T^a = -i A^H`. -/
def antiHermMat (v : Vec 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin 3, (v a : ℂ) • antiHermGen a

lemma antiHermMat_eq_neg_I_smul (v : Vec 3) :
    antiHermMat v = (-Complex.I) • hermMat v := by
  simp only [antiHermMat, antiHermGen, hermMat, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]

/-- Cornwall eq. (5): `Tr(t^a t^b) = (1/2) δ^{ab}` (positive-trace convention). -/
theorem trace_hermGen_mul (a b : Fin 3) :
    Matrix.trace (hermGen a * hermGen b) = if a = b then ((1 / 2 : ℝ) : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [hermGen, pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf
  simp [Complex.I_sq]
  ring

/-- Positive-trace quadratic form: `Tr((A^H)²) = (1/2) ∑_a (v^a)²`. -/
theorem trace_hermMat_sq (v : Vec 3) :
    Matrix.trace (hermMat v * hermMat v) = (((1 / 2 : ℝ) * ∑ a : Fin 3, (v a) ^ 2 : ℝ) : ℂ) := by
  have h0 : Matrix.trace (hermMat v * hermMat v) =
      ∑ a : Fin 3, ∑ b : Fin 3, (v a : ℂ) * (v b : ℂ) * Matrix.trace (hermGen a * hermGen b) := by
    unfold hermMat
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, mul_assoc]
  rw [h0]
  simp only [trace_hermGen_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  push_cast
  simp only [Fin.sum_univ_three]
  ring

/-- Translating Cornwall's anti-Hermitian trace to positive trace flips the overall sign:
`-Tr((A^{aH})²) = +Tr((A^H)²) = (1/2) ∑_a (v^a)²`. -/
theorem trace_antiHermMat_sq (v : Vec 3) :
    -Matrix.trace (antiHermMat v * antiHermMat v) = Matrix.trace (hermMat v * hermMat v) := by
  rw [antiHermMat_eq_neg_I_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul]
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    rw [neg_mul_neg, Complex.I_mul_I]
  rw [hI]
  ring

/-- Commutator identity in the anti-Hermitian convention: `[A^{aH}, B^{aH}] = (u × v)^{aH}`. -/
theorem antiHermMat_comm (u v : Vec 3) :
    antiHermMat u * antiHermMat v - antiHermMat v * antiHermMat u =
      antiHermMat (su2Bracket u v) := by
  ext i j
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Complex.I_sq]; ring
  fin_cases i <;> fin_cases j <;>
    simp [antiHermMat, antiHermGen, hermGen, pauli, su2Bracket, Fin.sum_univ_three] <;>
    (ring_nf; simp only [Complex.I_sq, hI3]; ring)

/-- Commutator identity in Greensite's Hermitian convention: `-i [A^H, B^H] = (u × v)^H`. -/
theorem hermMat_neg_I_comm (u v : Vec 3) :
    (-Complex.I) • (hermMat u * hermMat v - hermMat v * hermMat u) =
      hermMat (su2Bracket u v) := by
  have h := antiHermMat_comm u v
  rw [antiHermMat_eq_neg_I_smul u, antiHermMat_eq_neg_I_smul v,
    antiHermMat_eq_neg_I_smul (su2Bracket u v)] at h
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by rw [neg_mul_neg, Complex.I_mul_I]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI, neg_one_smul] at h
  have h2 := congrArg (fun M => Complex.I • M) h
  simp only [smul_sub, smul_neg, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at h2
  rw [← h2]
  simp only [smul_sub, neg_smul, sub_neg_eq_add, neg_add_eq_sub]

/-- Hermitian field strength `F_{ij}^H = ∂_i A_j^H - ∂_j A_i^H - i [A_i^H, A_j^H]`
(Greensite–Olejník eq. (1)). -/
def fieldStrengthHerm (dA_ij dA_ji A_i A_j : Vec 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermMat dA_ij - hermMat dA_ji -
    Complex.I • (hermMat A_i * hermMat A_j - hermMat A_j * hermMat A_i)

/-- Anti-Hermitian field strength `G_{ij}^{aH} = ∂_i A_j^{aH} - ∂_j A_i^{aH} + [A_i^{aH}, A_j^{aH}]`
(Cornwall §IV.B). -/
def fieldStrengthAntiHerm (dA_ij dA_ji A_i A_j : Vec 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  antiHermMat dA_ij - antiHermMat dA_ji +
    (antiHermMat A_i * antiHermMat A_j - antiHermMat A_j * antiHermMat A_i)

/-- Component vector of the field strength `F_{ij}^a = ∂_i A_j^a - ∂_j A_i^a + (A_i × A_j)^a`. -/
def fieldStrengthVec (dA_ij dA_ji A_i A_j : Vec 3) : Vec 3 :=
  fun a => dA_ij a - dA_ji a + su2Bracket A_i A_j a

theorem fieldStrengthHerm_eq (dA_ij dA_ji A_i A_j : Vec 3) :
    fieldStrengthHerm dA_ij dA_ji A_i A_j = hermMat (fieldStrengthVec dA_ij dA_ji A_i A_j) := by
  unfold fieldStrengthHerm fieldStrengthVec
  have hc := hermMat_neg_I_comm A_i A_j
  rw [sub_eq_add_neg, ← neg_smul, hc]
  ext p q
  simp only [hermMat, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Fin.sum_univ_three]
  ring

theorem fieldStrengthAntiHerm_eq (dA_ij dA_ji A_i A_j : Vec 3) :
    fieldStrengthAntiHerm dA_ij dA_ji A_i A_j =
      antiHermMat (fieldStrengthVec dA_ij dA_ji A_i A_j) := by
  unfold fieldStrengthAntiHerm fieldStrengthVec
  rw [antiHermMat_comm]
  ext p q
  simp only [antiHermMat, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Fin.sum_univ_three]
  ring

/-- Exact translation between Cornwall's `-Tr(G_{ij}²)` and Greensite's `+Tr(F_{ij}²)`:
both equal `(1/2) ∑_a (F_{ij}^a)² ≥ 0`. -/
theorem fieldStrength_trace_translation (dA_ij dA_ji A_i A_j : Vec 3) :
    -Matrix.trace (fieldStrengthAntiHerm dA_ij dA_ji A_i A_j *
        fieldStrengthAntiHerm dA_ij dA_ji A_i A_j) =
      Matrix.trace (fieldStrengthHerm dA_ij dA_ji A_i A_j *
        fieldStrengthHerm dA_ij dA_ji A_i A_j) ∧
    Matrix.trace (fieldStrengthHerm dA_ij dA_ji A_i A_j *
        fieldStrengthHerm dA_ij dA_ji A_i A_j) =
      (((1 / 2 : ℝ) * ∑ a : Fin 3, (fieldStrengthVec dA_ij dA_ji A_i A_j a) ^ 2 : ℝ) : ℂ) := by
  rw [fieldStrengthAntiHerm_eq, fieldStrengthHerm_eq]
  exact ⟨trace_antiHermMat_sq _, trace_hermMat_sq _⟩

/-! ### 2. General `SU(N)` GNLS gauge invariance and positivity (Cornwall eqs. (33)–(34)) -/

/-- Exact gauge invariance of Cornwall's GNLS current `U⁻¹ (∂_i U + A_i U)` for arbitrary `N × N`
unitary matrices under `U' = V U`, `A_i' = V A_i V^* + V (∂_i V^*)` (Cornwall eq. (34)). -/
theorem gnls_current_gauge_invariant {N : ℕ}
    (U dU V dV dVstar A : Matrix (Fin N) (Fin N) ℂ)
    (hV : Vᴴ * V = 1) (hV_prod : V * dVstar + dV * Vᴴ = 0) :
    let U' := V * U
    let dU' := dV * U + V * dU
    let A' := V * A * Vᴴ + V * dVstar
    U'ᴴ * (dU' + A' * U') = Uᴴ * (dU + A * U) := by
  dsimp only
  have h1 : (V * dVstar + dV * Vᴴ) * (V * U) = 0 := by rw [hV_prod, Matrix.zero_mul]
  have h2 : V * dVstar * (V * U) + dV * U = 0 := by
    have hassoc : (V * dVstar + dV * Vᴴ) * (V * U) =
        V * dVstar * (V * U) + dV * (Vᴴ * V) * U := by
      simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hassoc, hV, Matrix.mul_one] at h1
    exact h1
  have h3 : V * A * Vᴴ * (V * U) = V * (A * U) := by
    calc V * A * Vᴴ * (V * U) = V * A * (Vᴴ * V) * U := by simp only [Matrix.mul_assoc]
      _ = V * (A * U) := by rw [hV, Matrix.mul_one, Matrix.mul_assoc]
  have h4 : (dV * U + V * dU) + (V * A * Vᴴ + V * dVstar) * (V * U) =
      V * (dU + A * U) := by
    rw [Matrix.add_mul, h3, Matrix.mul_add]
    have hsum : dV * U + V * dU + (V * (A * U) + V * dVstar * (V * U)) =
        (V * dVstar * (V * U) + dV * U) + (V * dU + V * (A * U)) := by abel
    rw [hsum, h2, zero_add]
  rw [h4, Matrix.conjTranspose_mul, Matrix.mul_assoc Uᴴ Vᴴ, ← Matrix.mul_assoc Vᴴ V, hV,
    Matrix.one_mul]

/-- Anti-Hermiticity and positivity of the GNLS integrand `-Tr[J²] = ∑_{p,q} ‖J_{p,q}‖² ≥ 0`
for any anti-Hermitian `A` and unitary `U` satisfying `Uᴴ dU + dUᴴ U = 0`. -/
theorem gnls_integrand_antiHerm_nonneg {N : ℕ}
    (U dU dUstar A : Matrix (Fin N) (Fin N) ℂ)
    (hA : Aᴴ = -A) (hdUstar : dUᴴ = dUstar) (hU_prod : Uᴴ * dU + dUstar * U = 0) :
    let J := Uᴴ * (dU + A * U)
    Jᴴ = -J ∧
    (-Matrix.trace (J * J)).re = ∑ p : Fin N, ∑ q : Fin N, ‖J p q‖ ^ 2 ∧
    0 ≤ (-Matrix.trace (J * J)).re := by
  dsimp only
  set J := Uᴴ * (dU + A * U)
  have hJ : Jᴴ = -J := by
    dsimp only [J]
    rw [Matrix.mul_add, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hdUstar, hA]
    have h1 : dUstar * U = -(Uᴴ * dU) := eq_neg_of_add_eq_zero_right hU_prod
    rw [h1]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add_rev, add_comm]
  have htr : -Matrix.trace (J * J) = Matrix.trace (Jᴴ * J) := by
    rw [hJ, Matrix.neg_mul, Matrix.trace_neg]
  have hre : (-Matrix.trace (J * J)).re = ∑ p : Fin N, ∑ q : Fin N, ‖J p q‖ ^ 2 := by
    rw [htr, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
      Complex.normSq]
    simp only [MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
    ring
  refine ⟨hJ, hre, ?_⟩
  rw [hre]
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _

/-! ### 3. Strict inverse-mass expansion vs. Cornwall's `Z`-replacement (eqs. (1)–(2), (41)–(44)) -/

/-- Exact matching of the strict two-term inverse-mass expansion of `2S` against the canonical
3D action `I_{d=3} = ∫ [(1/(2g₃²)) Tr(F²) + (m₃²/g₃²) Tr(J²)]`:
`2S_strict` has mass coefficient `2M/g²` and magnetic coefficient `1/(2Mg²)`, which forces
`g₃² = M g²` and `m₃ = √2 M` (the factor-`√2` defect noted in Cornwall §II.B). -/
theorem cornwall_strict_expansion_mass {M g m3 g3 : ℝ}
    (hM : 0 < M) (hg : 0 < g) (hm3 : 0 < m3) (hg3 : 0 < g3)
    (hMass : 2 * M / g ^ 2 = m3 ^ 2 / g3 ^ 2)
    (hMag : 1 / (2 * M * g ^ 2) = 1 / (2 * g3 ^ 2)) :
    g3 ^ 2 = M * g ^ 2 ∧ m3 = Real.sqrt 2 * M := by
  have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg
  have hg32 : 0 < g3 ^ 2 := sq_pos_of_pos hg3
  have h1 : g3 ^ 2 = M * g ^ 2 := by
    have hcross : 2 * g3 ^ 2 = 2 * M * g ^ 2 := by
      have := (div_eq_div_iff (by positivity) (by positivity)).mp hMag
      linarith
    linarith
  have h2 : m3 ^ 2 = 2 * M ^ 2 := by
    rw [h1] at hMass
    have := (div_eq_div_iff hg2.ne' (by positivity)).mp hMass
    nlinarith
  refine ⟨h1, ?_⟩
  have hsq : (Real.sqrt 2 * M) ^ 2 = m3 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), h2]
  have hnonneg : 0 ≤ Real.sqrt 2 * M := by positivity
  nlinarith [hsq, hm3, hnonneg]

/-- Exact verification of Cornwall eqs. (41)–(44) after translating from anti-Hermitian to
positive trace: equating `2S_Z` (mass coeff `2ZM/g²`, magnetic coeff `Z/(Mg²)`) with canonical
`I_{d=3}` (eq. (42): mass coeff `m₃²/g₃²`, magnetic coeff `1/(2g₃²)`) is equivalent to eq. (43)
and implies `m₃ = M` and `g² = 2 Z g₃² / m₃` (eq. (44)). -/
theorem cornwall_Z_matching_eq43 {M g Z m3 g3 : ℝ}
    (hM : 0 < M) (hg : 0 < g) (_hZ : 0 < Z) (_hm3 : 0 < m3) (hg3 : 0 < g3) :
    (2 * Z * M / g ^ 2 = m3 ^ 2 / g3 ^ 2 ∧ Z / (M * g ^ 2) = 1 / (2 * g3 ^ 2)) ↔
      (Z * M / g ^ 2 = m3 ^ 2 / (2 * g3 ^ 2) ∧ g ^ 2 = 2 * Z * g3 ^ 2 / M) := by
  have hg2 : g ^ 2 ≠ 0 := (sq_pos_of_pos hg).ne'
  have hg32 : g3 ^ 2 ≠ 0 := (sq_pos_of_pos hg3).ne'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · field_simp [hg2, hg32] at h1 ⊢
      linarith
    · field_simp [hM.ne', hg2, hg32] at h2 ⊢
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · field_simp [hg2, hg32] at h1 ⊢
      linarith
    · field_simp [hM.ne', hg2, hg32] at h2 ⊢
      linarith

theorem cornwall_Z_implies_m3_eq_M {M g Z m3 g3 : ℝ}
    (hM : 0 < M) (hg : 0 < g) (hZ : 0 < Z) (hm3 : 0 < m3) (hg3 : 0 < g3)
    (h43 : Z * M / g ^ 2 = m3 ^ 2 / (2 * g3 ^ 2) ∧ g ^ 2 = 2 * Z * g3 ^ 2 / M) :
    m3 = M ∧ g ^ 2 = 2 * Z * g3 ^ 2 / m3 := by
  have hg2 : g ^ 2 ≠ 0 := (sq_pos_of_pos hg).ne'
  have hg32 : g3 ^ 2 ≠ 0 := (sq_pos_of_pos hg3).ne'
  have hsq : m3 ^ 2 = M ^ 2 := by
    have h1 := h43.1
    have h2 := h43.2
    field_simp [hg2, hg32] at h1
    field_simp [hM.ne'] at h2
    have hprod : m3 ^ 2 * (2 * Z * g3 ^ 2) = M ^ 2 * (2 * Z * g3 ^ 2) := by
      calc m3 ^ 2 * (2 * Z * g3 ^ 2) = m3 ^ 2 * (g ^ 2 * M) := by rw [← h2]
        _ = (g ^ 2 * m3 ^ 2) * M := by ring
        _ = (Z * M * 2 * g3 ^ 2) * M := by rw [← h1]
        _ = M ^ 2 * (2 * Z * g3 ^ 2) := by ring
    exact mul_right_cancel₀ (by positivity : (2 * Z * g3 ^ 2 : ℝ) ≠ 0) hprod
  have hm : m3 = M := by nlinarith
  exact ⟨hm, hm ▸ h43.2⟩

/-- Impossibility of simultaneous `O(k⁰)` and `O(k²)` Taylor matching under Cornwall's
`Z`-replacement `√(M² + k²) ↦ (Z/M)(M² + k²)`: matching `k⁰` forces `Z = 1` (which doubles the
`k²` coefficient), while matching `k²` forces `Z = 1/2` (which halves the `k⁰` coefficient).
Likewise, its square cannot match `M² + k²` at both `O(k⁰)` and `O(k²)` in the Abelian FSE. -/
theorem cornwall_Z_cannot_match_taylor {M Z : ℝ} (hM : 0 < M) :
    ¬ (Z * M = M ∧ Z / M = 1 / (2 * M)) ∧
    ¬ (Z ^ 2 * M ^ 2 = M ^ 2 ∧ 2 * Z ^ 2 = 1) := by
  constructor
  · rintro ⟨h0, h2⟩
    have hz1 : Z = 1 := mul_right_cancel₀ hM.ne' (by linarith)
    rw [hz1] at h2
    field_simp [hM.ne'] at h2
    norm_num at h2
  · rintro ⟨h0, h2⟩
    have hzsq : Z ^ 2 = 1 := mul_right_cancel₀ (sq_pos_of_pos hM).ne' (by linarith)
    linarith

/-- Exact Abelian functional Schrödinger equation (FSE) residuals for the strict two-term
expansion (Cornwall eq. (16), defect `k⁴ / (4M²)`) and for the `Z`-replacement (defect already
present at `O(k⁰)` or `O(k²)`). -/
theorem cornwall_abelian_fse_defects {M Z k : ℝ} (hM : M ≠ 0) :
    (M + k ^ 2 / (2 * M)) ^ 2 - (M ^ 2 + k ^ 2) = k ^ 4 / (4 * M ^ 2) ∧
    (Z / M * (M ^ 2 + k ^ 2)) ^ 2 - (M ^ 2 + k ^ 2) =
      (Z ^ 2 - 1) * M ^ 2 + (2 * Z ^ 2 - 1) * k ^ 2 + Z ^ 2 / M ^ 2 * k ^ 4 := by
  constructor <;> field_simp [hM] <;> ring

end YMMassGap.Infrared
