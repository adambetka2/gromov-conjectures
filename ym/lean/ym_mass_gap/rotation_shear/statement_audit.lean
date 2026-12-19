import ym_mass_gap.rotation_shear

/-!
Independent statement audit for `ym_mass_gap.rotation_shear`.
Restates every public theorem as an `example` directly against `Final.from_shear`,
`Final.from_flexibility`, `Final.from_returns`, `AxisContinuum`,
`ContinuumTarget.Assembly`, `Vacuum.Assembly`, `Vacuum.Geometry`, `Vacuum.Magnetic`,
`Infrared`, and `MatrixValley`, ensuring exact quantifier order, signs, domains,
and nonvacuity.
-/
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Real Finset
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.ContinuumTarget.Assembly
open YMMassGap.Bending YMMassGap.Response YMMassGap.Vacuum YMMassGap.Vacuum.Assembly
open YMMassGap.Vacuum.Magnetic
open YMMassGap.Bending.GaussCost.MatrixValley YMMassGap.Infrared
open YMMassGap.RotationShear
open scoped YMMassGap.AxisContinuum RealInnerProductSpace ContDiff

/-! ## 1. Geometry, tensor flux identities, and 3-variable Hopf `S³` integrals (`rotation.md` §§2–5) -/

example :
    K_rot * 16 ^ 2 * lam_rot = (8 : ℝ) ^ 4 * Real.sqrt (13 / 2) * 16 ^ 2 * (2 * Real.pi) :=
  K_rot_mul_leaf_lam

example :
    2 * Real.pi ^ 2 * (∫ t in (0 : ℝ)..1, Real.sqrt t) = 4 * Real.pi ^ 2 / 3 :=
  sphere3_rotation_flux_integral

example {p q : Fin 4 → ℝ}
    (hp : ∑ i : Fin 4, p i ^ 2 = 1)
    (hq : ∑ i : Fin 4, q i ^ 2 = 1)
    (horth : ∑ i : Fin 4, p i * q i = 0) :
    (∑ i : Fin 4, ∑ k : Fin 4, if i.val < k.val then |p i * q k + p k * q i| else 0) +
      (1 / 2 : ℝ) * ∑ i : Fin 4, |p i * q i| ≤ Real.sqrt (13 / 2) :=
  polarization_cost_bound hp hq horth

example {x y : ℝ} (hxy : x ≤ y) (hδ : y - x ≤ 1) :
    ∃ s : ℝ,
      (∀ k : ℤ, (1 / 4 : ℝ) ≤ |x - (s + k)| ∧ (1 / 4 : ℝ) ≤ |y - (s + k)|) ∧
      ((y - x < 1 / 2 → s + 1 / 4 < x ∧ y < s + 3 / 4) ∧
       (1 / 2 ≤ y - x → s - 1 / 2 ≤ x ∧ x ≤ s - 1 / 4 ∧ s + 1 / 4 ≤ y ∧ y ≤ s + 1 / 2)) ∧
      (∀ j : ℕ, ∑ r ∈ Finset.range j, (1 / 8 : ℝ) ^ (r + 1) + (3 / 28 : ℝ) < 1 / 4) :=
  cell_bracketing_clearance hxy hδ

example {V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : Fin 4 → Fin 4 → V} (hsymm : ∀ i j, T i j = T j i)
    {z : V → ℝ} (hz0 : z 0 = 0) (hzadd : ∀ x y, z (x + y) ≤ z x + z y)
    (hzsmul : ∀ (a : ℝ) (x : V), z (a • x) ≤ |a| * z x)
    {M : ℝ} (hM : 0 ≤ M)
    (hO : ∀ i k : Fin 4, i.val < k.val → z (T i k) ≤ M)
    (hD : ∀ i k : Fin 4, z (T i i - T k k) ≤ M)
    {p q : Fin 4 → ℝ}
    (hp : ∑ i : Fin 4, p i ^ 2 = 1) (hq : ∑ i : Fin 4, q i ^ 2 = 1)
    (horth : ∑ i : Fin 4, p i * q i = 0) :
    z (tensorBilin T p q) ≤ Real.sqrt (13 / 2) * M :=
  tensorBilin_orthonormal_seminorm_bound hsymm hz0 hzadd hzsmul hM hO hD hp hq horth

example {V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : Fin 4 → Fin 4 → V} (hsymm : ∀ i j, T i j = T j i) (n : Fin 4 → ℝ) :
    tensorBilin T n (rotVec12 n) =
      (n 0 ^ 2 - n 1 ^ 2) • T 0 1 - (2 * n 0 * n 1) • tensorDiff T 0 1 +
      (n 0 * n 2) • T 1 2 - (n 1 * n 2) • T 0 2 +
      (n 0 * n 3) • T 1 3 - (n 1 * n 3) • T 0 3 :=
  tensorBilin_rotFlux_eq hsymm n

example : sphere3Integral (fun _ => 1) = 2 * Real.pi ^ 2 :=
  hopf_sphere3_volume

example :
    sphere3Integral (fun n => Real.sqrt (∑ i : Fin 4, (rotVec12 n i) ^ 2)) =
      4 * Real.pi ^ 2 / 3 :=
  hopf_rotVec12_norm_integral

example (O D : ℝ) :
    sphere3Integral (rotFluxMajorant O D) = 2 * Real.pi * (3 * O + D) :=
  hopf_rotFluxMajorant_integral O D

example {V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : Fin 4 → Fin 4 → V} (hsymm : ∀ i j, T i j = T j i)
    {z : V → ℝ} (hzadd : ∀ x y, z (x + y) ≤ z x + z y)
    (hzsmul : ∀ (a : ℝ) (x : V), z (a • x) ≤ |a| * z x)
    (hcont : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      z (tensorBilin T (hopf p.1.1 p.1.2 p.2) (rotVec12 (hopf p.1.1 p.1.2 p.2)))))
    {O D : ℝ}
    (hO01 : z (T 0 1) ≤ O) (hO12 : z (T 1 2) ≤ O) (hO02 : z (T 0 2) ≤ O)
    (hO13 : z (T 1 3) ≤ O) (hO03 : z (T 0 3) ≤ O)
    (hD01 : z (tensorDiff T 0 1) ≤ D) :
    sphere3Integral (fun n => z (tensorBilin T n (rotVec12 n))) ≤ 2 * Real.pi * (3 * O + D) :=
  hopf_rotFlux_seminorm_integral_le hsymm hzadd hzsmul hcont hO01 hO12 hO02 hO13 hO03 hD01

/-! ## 2. First-principles analytic rotation-shear engine (`shear_engine.lean`, `contraction.lean`) -/

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Sector H) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.T t‖ ≤ 1 :=
  sector_T_opNorm_le_one S ht

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Sector H) (S₀ : H →L[ℂ] H) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hle : L₁ ≤ L₂) :
    ‖paddedOpComplex S.T S₀ L₂‖ ≤ (L₂ / L₁) ^ 4 * ‖paddedOpComplex S.T S₀ L₁‖ :=
  sector_paddedOp_opNorm_mono S S₀ hL₁ hle

example {j : ℕ} (hj : 1 ≤ j) {x A O D : ℝ}
    (hA : 0 ≤ A) (hO : 0 ≤ O) (hD : 0 ≤ D)
    (h1 : x ≤ K_rot ^ (2 ^ j - 1) * (16 * A) ^ (2 ^ j))
    (h2 : x ≤ K_rot ^ (2 ^ (j - 1) - 1) *
      ((8 : ℝ) ^ 4 * Real.sqrt (13 / 2) * 16 ^ 2 * O * (2 * Real.pi * (3 * O + D))) ^ (2 ^ (j - 1))) :
    x ≤ K_rot⁻¹ * (contractionConst A O D) ^ (2 ^ j) :=
  tree_min_bound hj hA hO hD h1 h2

example {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [μ.IsOpenPosMeasure]
    {Z : ℕ → α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hcont : ∀ n ≥ 1, Continuous (Z n))
    (hnn : ∀ n ≥ 1, ∀ a, 0 ≤ Z n a)
    (hmono : ∀ m n, 1 ≤ m → m ≤ n → ∀ a,
      (Z m a) ^ (1 / (4 * (m : ℝ))) ≤ (Z n a) ^ (1 / (4 * (n : ℝ))))
    (hint : ∀ n ≥ 1, ∫⁻ a, ENNReal.ofReal (Z n a) ∂μ ≤ ENNReal.ofReal (C ^ (4 * n))) :
    ∀ m ≥ 1, ∀ a : α, (Z m a) ^ (1 / (4 * (m : ℝ))) ≤ C :=
  character_pointwise_of_full_support hC hcont hnn hmono hint

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {U : H →L[ℝ] H}
    (hsym : ∀ x y : H, ⟪U x, y⟫ = ⟪x, U y⟫)
    {D : Set H} (hdense : Dense D) {q : ℝ} (hq : 0 ≤ q)
    (heven : ∀ x ∈ D, ∃ C ≥ 0, ∀ n ≥ 1,
      ⟪x, (U ^ (2 * n)) x⟫ ^ 2 ≤ q ^ (4 * n) * C) :
    ‖U‖ ≤ q :=
  opNorm_le_of_even_powers_dense hsym hdense hq heven

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : H →L[ℝ] H) (w : H) {trB2 : ℝ} (htr : 0 ≤ trB2) (hpos : 0 < ⟪w, B w⟫) :
    trB2 / ‖B‖ ^ 2 ≤ trB2 * ‖w‖ ^ 4 / ⟪w, B w⟫ ^ 2 :=
  rank_one_cut_ratio_ge B w htr hpos

example {d : ℕ → ℝ} (hd : ∀ j, 0 ≤ d j) (h0 : Tendsto d atTop (𝓝 0)) :
    Axis.SmallMean d :=
  smallMean_of_tendsto_zero hd h0

example {g : Gauge} {R : Reference g} (Q : Theory R)
    (S : RotationShearSystem Q)
    (hb : contractionConst S.A S.O S.D < 1) :
    (∃ᶠ j : ℕ in atTop, ∃ m : ℝ, Final.AtMass Q m ∧ S.F.s₀ / 2 ^ j / 2 ≤ m) ∧
    (∃! m : ℝ, Final.AtMass Q m) :=
  mass_gap_of_rotation_shear_contraction Q S hb

example {g : Gauge} {R : Reference g} (Q : Theory R)
    (S : RotationShearSystem Q)
    (hpair : S.O * (3 * S.O + S.D) < 1 / (lam_rot * (16 * K_rot) ^ 2)) :
    (∃ᶠ j : ℕ in atTop, ∃ m : ℝ, Final.AtMass Q m ∧ S.F.s₀ / 2 ^ j / 2 ≤ m) ∧
    (∃! m : ℝ, Final.AtMass Q m) :=
  mass_gap_of_rotation_pair_trigger Q S hpair

example {g : Gauge} {R : Reference g} (Q : Theory R)
    (S : RotationShearSystem Q) (hgapless : ¬ Q.Massive) :
    1 ≤ contractionConst S.A S.O S.D ∧
    1 / (16 * K_rot) ≤ S.A ∧
    1 / (lam_rot * (16 * K_rot) ^ 2) ≤ S.O * (3 * S.O + S.D) :=
  rotation_shear_lower_bounds_of_gapless Q S hgapless

example {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : AxisContinuum.Family Q)
    (S₀ : Q.H →L[ℂ] Q.H)
    {ℓ L₀ A O D : ℝ} (hℓ : 0 < ℓ) (hL₀ : 0 < L₀)
    (hA : 0 ≤ A) (hO : 0 ≤ O) (hD : 0 ≤ D)
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : MeasureTheory.Measure α} [μ.IsOpenPosMeasure] (a₀ : α)
    (Z : ℕ → ℕ → α → ℝ)
    (hZ_cont : ∀ j ≥ 1, ∀ n ≥ 1, Continuous (Z j n))
    (hZ_nn : ∀ j ≥ 1, ∀ n ≥ 1, ∀ a, 0 ≤ Z j n a)
    (hZ_mono : ∀ j ≥ 1, ∀ m n, 1 ≤ m → m ≤ n → ∀ a,
      (Z j m a) ^ (1 / (4 * (m : ℝ))) ≤ (Z j n a) ^ (1 / (4 * (n : ℝ))))
    (hZ1 : ∀ j ≥ 1, ∀ n ≥ 1,
      ∫⁻ a, ENNReal.ofReal (Z j n a) ∂μ ≤
        ENNReal.ofReal ((K_rot ^ (2 ^ j - 1) * (16 * A) ^ (2 ^ j)) ^ (4 * n)))
    (hZ2 : ∀ j ≥ 1, ∀ n ≥ 1,
      ∫⁻ a, ENNReal.ofReal (Z j n a) ∂μ ≤
        ENNReal.ofReal ((K_rot ^ (2 ^ (j - 1) - 1) *
          ((8 : ℝ) ^ 4 * Real.sqrt (13 / 2) * 16 ^ 2 * O *
            (2 * Real.pi * (3 * O + D))) ^ (2 ^ (j - 1))) ^ (4 * n)))
    (U_real : ℕ → Q.H →L[ℝ] Q.H)
    (hU_sym : ∀ j ≥ 1, ∀ x y : Q.H, ⟪U_real j x, y⟫ = ⟪x, U_real j y⟫)
    {Dom : Set Q.H} (hDom : Dense Dom)
    (heven : ∀ j ≥ 1, ∀ x ∈ Dom, ∃ C ≥ 0, ∀ n ≥ 1,
      ⟪x, (U_real j ^ (2 * n)) x⟫ ^ 2 ≤ Z j n a₀ * C)
    (hdom_tree : ∀ j ≥ 1, ‖paddedOpComplex Q.sector.T S₀ (dyadicScale ℓ j)‖ ≤ ‖U_real j‖)
    (hdom_K : ∀ j : ℕ, ‖F.K j‖ ≤ ‖paddedOpComplex Q.sector.T S₀ (L₀ * (2 : ℝ) ^ j)‖)
    (hb : contractionConst A O D < 1) :
    (∃ᶠ j : ℕ in atTop, ∃ m : ℝ, Final.AtMass Q m ∧ F.s₀ / 2 ^ j / 2 ≤ m) ∧
    (∃! m : ℝ, Final.AtMass Q m) :=
  mass_gap_of_semigroup_character_tree Q F S₀ hℓ hL₀ hA hO hD a₀ Z
    hZ_cont hZ_nn hZ_mono hZ1 hZ2 U_real hU_sym hDom heven hdom_tree hdom_K hb

example {g : Gauge} {R : Reference g} (Q : Theory R)
    (hmass : Q.Massive) (S₀ : Q.H →L[ℂ] Q.H)
    (hvac_r : S₀ Q.sector.Ω = 0) (hvac_l : ∀ x : Q.H, inner ℂ Q.sector.Ω (S₀ x) = 0)
    {L₀ : ℝ} (hL₀ : 0 < L₀) :
    Tendsto (fun j : ℕ => ‖paddedOpComplex Q.sector.T S₀ (L₀ * (2 : ℝ) ^ j)‖) atTop (𝓝 0) ∧
    Axis.SmallMean (fun j : ℕ => ‖paddedOpComplex Q.sector.T S₀ (L₀ * (2 : ℝ) ^ j)‖) :=
  gapped_theory_padded_shear_smallMean Q hmass S₀ hvac_r hvac_l hL₀

/-! ## 3. Källén–Lehmann stress-tensor sum rules & direct `Theory R` trace-anomaly detector -/

example (ρ₂ ρ₀ : ℝ) (q : X) (ν ρ σ : Index) :
    ∑ μ : Index, sign μ * q μ * klKernel ρ₂ ρ₀ q μ ν ρ σ = 0 :=
  klKernel_ward ρ₂ ρ₀ q ν ρ σ

example (ρ₂ ρ₀ : ℝ) (q : X) :
    doubleTrace (klKernel ρ₂ ρ₀ q) = 9 * (mink q q) ^ 2 * ρ₀ :=
  klKernel_double_trace ρ₂ ρ₀ q

example (ρ₂ ρ₀ E p : ℝ) :
    9 * (E ^ 2 - p ^ 2) ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 0 1 0 1 =
      12 * (E ^ 2 - p ^ 2) * p ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 1 2 1 2 +
      E ^ 2 * p ^ 2 * doubleTrace (klKernel ρ₂ ρ₀ (axisMom E p)) :=
  klKernel_axis_channel_identity ρ₂ ρ₀ E p

example (ρ₂ E p : ℝ) :
    3 * (E ^ 2 - p ^ 2) * klKernel ρ₂ 0 (axisMom E p) 0 1 0 1 =
      4 * p ^ 2 * klKernel ρ₂ 0 (axisMom E p) 1 2 1 2 :=
  klKernel_axis_traceless_collapse ρ₂ E p

example {g : Gauge} {R : Reference g} (Q : Theory R) :
    (¬ ∀ (P : YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x,
        ∑ i : Index, sign i * (Q.stress.B i i).val (g.jet P x) = 0) ∧
    (∃ f h : Test, Q.stress.connected f h ≠ 0) :=
  theory_stress_not_traceless Q

example {g : Gauge} {R : Reference g} (Q : Theory R) :
    ∃ h : Test, Q.sector.center (Q.stress.trace h Q.fields.vacuum : Q.H) ≠ 0 :=
  theory_exists_nonzero_trace_state Q

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {h : Test} (ht : Q.sector.center (Q.stress.trace h Q.fields.vacuum : Q.H) ≠ 0) :
    (∀ m : ℝ, Q.sector.HasGap m → m ≤ (Vacuum.detector Q.sector ht).edge) ∧
    ((Vacuum.detector Q.sector ht).edge = 0 → ¬ Q.Massive) :=
  theory_trace_detector_edge_bound Q ht

example {g : Gauge} {R : Reference g} (Q : Theory R)
    (j : Index) (f : Test) (v w : Q.fields.D) :
    ∑ i : Index, (sign i : ℂ) *
        inner ℂ (v : Q.H) (Q.fields.Φ (Q.stress.B i j) (partialTest i f) w : Q.H) = 0 :=
  theory_stress_conserved_inner Q j f v w

example {μ : Measure ℝ} {m L₀ L : ℝ} (k : ℕ)
    (hm : 0 < m) (hL : L₀ ≤ L) (hsupp : ∀ᵐ s ∂μ, m ^ 2 ≤ s)
    (hint₀ : Integrable (fun s => s ^ k * Real.exp (-L₀ * Real.sqrt s)) μ) :
    ∫ s, s ^ k * Real.exp (-L * Real.sqrt s) ∂μ ≤
      Real.exp (-(L - L₀) * m) * ∫ s, s ^ k * Real.exp (-L₀ * Real.sqrt s) ∂μ :=
  kl_laplace_massive_decay k hm hL hsupp hint₀

example {L : ℝ} (hL : 0 < L) :
    (∫ s in Ioi (0 : ℝ), s ^ 3 * Real.exp (-L * Real.sqrt s)) = 10080 / L ^ 8 ∧
    L ^ 8 * (∫ s in Ioi (0 : ℝ), s ^ 3 * Real.exp (-L * Real.sqrt s)) = 10080 :=
  kl_laplace_massless_scale_invariant hL

/-! ## 4. Critical spacing window & non-circular dynamical bridges → `Final.from_flexibility` & `Final.from_returns` -/

example {S : Spectrum} (live : S.Excited) :
    Tendsto (fun t => third S t / S.N t) atTop (𝓝 (S.edge ^ 2)) :=
  third_div_N_tendsto live

example {S : Spectrum} {t h : ℝ} (P : SemigroupPrediction S t)
    (ht : S.cut < t) (hh : 0 < h) :
    S.M t - P.toPrediction.rate h ≤
      (h ^ 2 / 3) * (third S t / S.D t) + (h ^ 3 / 2) * (fourth S t / S.D t) :=
  P.gap_upper_quadratic ht hh

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) (p : SemigroupPredictions F)
    {spacing : ℕ → ℝ} {δ α : ℝ}
    (hδ_nn : 0 ≤ δ) (hα_nn : 0 ≤ α)
    (hk : Tendsto F.κ atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2)
    (hquad : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 α))
    (hband : ∀ x, ∀ _ : x ∈ F.probes, ∀ h : S.center x ≠ 0,
      δ < (detector S h).edge - (α / 6) * (detector S h).edge ^ 2) :
    F.PredictionTest p.toPredictions spacing δ :=
  predictionTest_of_semigroup_critical_window F p hδ_nn hα_nn hk hpos hquad hband

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) (p : SemigroupPredictions F)
    {spacing : ℕ → ℝ} {δ δ' : ℝ}
    (hsurv : F.Survives δ) (hδ'_nn : 0 ≤ δ') (hδ' : δ' < δ)
    (hk : Tendsto F.κ atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ' ≤ F.κ n / 2)
    (h0 : Tendsto spacing atTop (𝓝 0))
    (hlin : Tendsto (fun n => F.κ n * spacing n) atTop atTop)
    (hquad : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 0))
    {x₀ : H} (hx₀ : x₀ ∈ F.probes) (h₀ : S.center x₀ ≠ 0)
    (hvar : ∀ᶠ t : ℝ in atTop,
      (detector S h₀).M t ^ 2 < second (detector S h₀) t / (detector S h₀).D t) :
    (∀ δ_adv : ℝ, ¬ F.PredictionTest (adversarialPredictions F) spacing δ_adv) ∧
    F.PredictionTest p.toPredictions spacing δ' :=
  intermediate_window_separates_semigroup_from_adversarial
    F p hsurv hδ'_nn hδ' hk hpos h0 hlin hquad hx₀ h₀ hvar

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} {F : Vacuum.Family S} {p : F.Predictions} (ok : F.Coherent p) :
    (Family.coherent_toSemigroupPredictions ok).toPredictions = p :=
  Family.coherent_toSemigroupPredictions_eq ok

example {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (G : F.Blocks) (p : SemigroupPredictions F)
    {spacing : ℕ → ℝ} {δ α C_dyn : ℝ}
    (hδ : 0 < δ) (hα_nn : 0 ≤ α)
    (hk : Tendsto F.κ atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2)
    (hquad : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 α))
    (hctrl : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      ∃ᶠ t : ℝ in atTop, 0 < t ∧
        δ + (α / 6) * (third (detector Q.sector h) t / (detector Q.sector h).N t) < C_dyn ∧
        ∃ᶠ n in atTop, GaussVacuumControl (G x hx h) n t C_dyn) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m :=
  mass_gap_of_gauss_vacuum_control_semigroup_window Q F G p hδ hα_nn hk hpos hquad hctrl

example {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (G : F.Blocks) (p : F.Predictions)
    {spacing : ℕ → ℝ} {δ c C_dyn : ℝ}
    (hδ : 0 < δ) (hc_nn : 0 ≤ c)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2)
    (hlin : Tendsto (fun n => F.κ n * spacing n) atTop (𝓝 c))
    (hctrl : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      ∃ᶠ t : ℝ in atTop, 0 < t ∧
        δ + (c / 4) * (second (detector Q.sector h) t / (detector Q.sector h).N t) < C_dyn ∧
        ∃ᶠ n in atTop, GaussVacuumControl (G x hx h) n t C_dyn) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m :=
  mass_gap_of_gauss_vacuum_control_linear_window Q F G p hδ hc_nn hpos hlin hctrl

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {E : Type*} [TopologicalSpace E]
    {A : E → Q.H} (hc : Continuous A) (ht : LocallyTotal A)
    {K : E → ℝ → ℕ → ℝ} {U : Set E} (hu : ¬ IsMeagre U)
    (hm : ∀ u ∈ U, ∀ t > 0,
      SelfRotor.Matches (K u t) (SelfRotor.diag Q.sector (Q.sector.center (A u)) t))
    (hctrl : ∀ u ∈ U, ∃ h : Q.sector.center (A u) ≠ 0,
      ∃ Ex : Experiment (detector Q.sector h), ∃ G : Vacuum.Geometry Ex, ∃ δ_u > 0,
        ∀ r < δ_u, ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop, GaussVacuumControl G n t r) :
    ∃! m : ℝ, Final.AtMass Q m :=
  mass_gap_of_nonmeagre_gauss_vacuum_control Q hc ht hu hm hctrl

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {P : Set Q.H} (total : Dense (Submodule.span ℂ P : Set Q.H))
    {B : ℕ → Vacuum.Magnetic.Box} [∀ n, DecidableEq (Axis (B n).Link)]
    (Nbr : ∀ n, Axis (B n).Link → Finset (Axis (B n).Link))
    (read : ∀ x ∈ P, ∀ h : Q.sector.center x ≠ 0,
      Vacuum.Magnetic.Match B (Vacuum.detector Q.sector h))
    {δ : ℝ} (hd : 0 < δ)
    (test : ∀ x hx h, ∀ r < δ, ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop,
      LocalMagneticPass ((read x hx h).probe n) (Nbr n) t r) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m :=
  from_local_magnetic_floor Q total Nbr read hd test

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {P : Set Q.H} (total : Dense (Submodule.span ℂ P : Set Q.H))
    {B : ℕ → Vacuum.Magnetic.Box} [∀ n, DecidableEq (Axis (B n).Link)]
    (Nbr : ∀ n, Axis (B n).Link → Finset (Axis (B n).Link))
    (read : ∀ x ∈ P, ∀ h : Q.sector.center x ≠ 0,
      Vacuum.Magnetic.Match B (Vacuum.detector Q.sector h))
    (p : SemigroupPredictions (magneticFamily Q total B read))
    {spacing : ℕ → ℝ} {δ α C_dyn : ℝ}
    (hδ : 0 < δ) (hα_nn : 0 ≤ α)
    (hk : Tendsto (fun n => (B n).κ) atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ (B n).κ / 2)
    (hquad : Tendsto (fun n => (B n).κ * spacing n ^ 2) atTop (𝓝 α))
    (hlocal : ∀ x, ∀ hx : x ∈ P, ∀ h : Q.sector.center x ≠ 0,
      ∃ᶠ t : ℝ in atTop, 0 < t ∧
        δ + (α / 6) * (third (detector Q.sector h) t / (detector Q.sector h).N t) < C_dyn ∧
        ∃ᶠ n in atTop, LocalMagneticPass ((read x hx h).probe n) (Nbr n) t C_dyn) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m :=
  mass_gap_of_local_magnetic_floor_semigroup_window Q total Nbr read p hδ hα_nn hk hpos hquad hlocal

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {E : Type*} [TopologicalSpace E]
    {A : E → Q.H} (hc : Continuous A) (ht : LocallyTotal A)
    {K : E → ℝ → ℕ → ℝ} {U : Set E} (hu : ¬ IsMeagre U)
    (hm : ∀ u ∈ U, ∀ t > 0,
      SelfRotor.Matches (K u t) (SelfRotor.diag Q.sector (Q.sector.center (A u)) t))
    {B : ℕ → Vacuum.Magnetic.Box} [∀ n, DecidableEq (Axis (B n).Link)]
    (Nbr : ∀ n, Axis (B n).Link → Finset (Axis (B n).Link))
    (hlocal : ∀ u ∈ U, ∃ h : Q.sector.center (A u) ≠ 0,
      ∃ M : Vacuum.Magnetic.Match B (detector Q.sector h), ∃ δ_u > 0,
        ∀ r < δ_u, ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop,
          LocalMagneticPass (M.probe n) (Nbr n) t r) :
    ∃! m : ℝ, Final.AtMass Q m :=
  mass_gap_of_nonmeagre_local_magnetic_floor Q hc ht hu hm Nbr hlocal

example :
    ((1 / 432 : ℝ) ≤ gaugeReducedInf noncommProfile ∧
     ∀ lam > 0, (1 / 432 : ℝ) * lam⁻¹ ≤ gaugeReducedInf (scaleField lam noncommProfile)) ∧
    (∀ (A : YMField 3 3) (e : Vec 3) (c : Vec 3 → Fin 3 → ℝ),
      (∀ x i a, A x i a = c x i * e a) →
      ∀ x i j a, ymCurv3 A x i j a = fieldDeriv A i j x a - fieldDeriv A j i x a) :=
  nonabelian_infrared_vs_abelian_curl

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) :
    (∀ (p : F.Predictions) (spacing : ℕ → ℝ) (δ : ℝ),
      Tendsto F.κ atTop atTop →
      Tendsto (fun n => F.κ n * spacing n ^ 2) atTop atTop →
      (∃ x ∈ F.probes, S.center x ≠ 0) → ¬ F.PredictionTest p spacing δ) ∧
    (∀ (p : SemigroupPredictions F) (spacing : ℕ → ℝ) (δ α : ℝ),
      0 < δ → 0 < α →
      Tendsto F.κ atTop atTop →
      (∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2) →
      Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 α) →
      (F.PredictionTest p.toPredictions spacing δ →
        ∀ x ∈ F.probes, ∀ h : S.center x ≠ 0,
          δ ≤ (detector S h).edge - (α / 6) * (detector S h).edge ^ 2 ∧ δ ≤ 3 / (2 * α)) ∧
      ((∀ x ∈ F.probes, ∀ h : S.center x ≠ 0,
          δ < (detector S h).edge - (α / 6) * (detector S h).edge ^ 2) →
        F.PredictionTest p.toPredictions spacing δ)) ∧
    (∀ (p : SemigroupPredictions F) (spacing : ℕ → ℝ) (δ δ' : ℝ),
      F.Survives δ → 0 ≤ δ' → δ' < δ →
      Tendsto F.κ atTop atTop →
      (∀ᶠ n in atTop, 0 < spacing n ∧ δ' ≤ F.κ n / 2) →
      Tendsto spacing atTop (𝓝 0) →
      Tendsto (fun n => F.κ n * spacing n) atTop atTop →
      Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 0) →
      ∀ x₀ ∈ F.probes, ∀ h₀ : S.center x₀ ≠ 0,
        (∀ᶠ t : ℝ in atTop,
          (detector S h₀).M t ^ 2 < second (detector S h₀) t / (detector S h₀).D t) →
        (∀ δ_adv : ℝ, ¬ F.PredictionTest (adversarialPredictions F) spacing δ_adv) ∧
        F.PredictionTest p.toPredictions spacing δ') ∧
    (∀ (p : F.Predictions) (spacing : ℕ → ℝ) (δ δ' : ℝ),
      F.Survives δ → 0 ≤ δ' → δ' < δ →
      (∀ᶠ n in atTop, 0 < spacing n ∧ δ' ≤ F.κ n / 2) →
      Tendsto (fun n => F.κ n * spacing n) atTop (𝓝 0) →
      F.PredictionTest p spacing δ') :=
  critical_window_phase_diagram F

example (E₁ E₂ : ℝ) (h1 : 0 < E₁) (h12 : E₁ < E₂) {t : ℝ} (ht : 0 < t) :
    let S := twoModeSpectrum E₁ E₂ h1 h12
    Tendsto (fun h => (S.M t - (twoModeSemigroupPrediction E₁ E₂ h1 h12 t).toPrediction.rate h) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun h => (S.M t - (adversarialPrediction S ht).rate h) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 ((second S t / S.D t - S.M t ^ 2) / 2)) ∧
    0 < (second S t / S.D t - S.M t ^ 2) / 2 :=
  twoMode_semigroup_vs_adversarial_slope E₁ E₂ h1 h12 ht

/-! ## 5. Falsification-first checks: propagator-derived Maxwell (`U(1)`) & free massless scalar -/

example {x : Fin 4 → ℝ} (hx : euclNormSq4 x ≠ 0) :
    ∑ μ : Fin 4, pderiv4 μ (pderiv4 μ freeProp4) x = 0 :=
  laplacian_freeProp4_zero hx

example (d_A : ℕ) {L : ℝ} (hL : 0 < L) :
    maxwellShearTwoPoint d_A L = -2 * (d_A : ℝ) / (Real.pi ^ 4 * L ^ 8) ∧
    -(L ^ 8 * maxwellShearTwoPoint d_A L) = 2 * (d_A : ℝ) / Real.pi ^ 4 :=
  maxwellShearTwoPoint_exact d_A hL

example {L : ℝ} (hL : 0 < L) :
    canonicalScalarShearTwoPoint L = -3 / (4 * Real.pi ^ 4 * L ^ 8) ∧
    improvedScalarShearTwoPoint L = -1 / (6 * Real.pi ^ 4 * L ^ 8) ∧
    -(L ^ 8 * improvedScalarShearTwoPoint L) = 1 / (6 * Real.pi ^ 4) ∧
    maxwellShearTwoPoint 1 L = 12 * improvedScalarShearTwoPoint L :=
  freeScalarShearTwoPoint_exact hL

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {g : Gauge} {S : Sector H} {F : Fields g S} (T : Stress F)
    (hBel : ∀ (i : Index) (P : YMField 4 g.d),
      ContDiff ℝ ∞ P → ∀ x,
        (T.B i i).val (g.jet P x) = (belinfantePlusTrace g 0 i i).val (g.jet P x)) :
    (∀ (f : Test) (v : F.D), T.trace f v = 0) ∧ ¬ T.TraceLaw :=
  maxwell_traceless_fails_traceLaw T hBel

example {u : ℝ → ℝ} {L₀ : ℝ} {d_A : ℕ}
    (hL₀ : 0 < L₀) (hd : 0 < d_A) (hu_nn : ∀ L > 0, 0 ≤ u L)
    (hOS : ∀ L > 0, -(L ^ 8 * maxwellShearTwoPoint d_A L) ≤ u L ^ 2) :
    (∀ L > 0, Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) ≤ u L) ∧
    (1 : ℝ) / 10 ^ 25 < Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) ∧
    ¬ Tendsto (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) atTop (𝓝 0) ∧
    ¬ Axis.SmallMean (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) :=
  maxwell_derived_shear_escapes_smallMean hL₀ hd hu_nn hOS

example {g : Gauge} {R : Reference g} {Q : Theory R}
    (S : RotationShearSystem Q) {d_A : ℕ} (hd : 0 < d_A)
    (hfloor : ∀ L > 0, Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) ≤ S.u L) :
    1 ≤ contractionConst S.A S.O S.D :=
  maxwell_escapes_rotation_shear_contraction S hd hfloor

example (X : Conf9)
    (hAb : ∃ (e : Fin 3 → ℝ) (c : Fin 3 → ℝ), ∀ i : Fin 3, vec3 X i = fun a => c i * e a) :
    WVal X = 0 :=
  maxwell_abelian_WVal_zero X hAb

example (dφ : Index → ℝ) (ddφ : Index → Index → ℝ) (φ : ℝ)
    (hKG : ∑ α : Index, sign α * ddφ α α = 0) :
    ∑ μ : Index, sign μ * improvedScalarStress dφ ddφ φ μ μ = 0 :=
  free_scalar_improved_trace_zero_on_shell dφ ddφ φ hKG

example {u : ℝ → ℝ} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (hu_nn : ∀ L > 0, 0 ≤ u L)
    (hOS : ∀ L > 0, -(L ^ 8 * improvedScalarShearTwoPoint L) ≤ u L ^ 2) :
    (∀ L > 0, Real.sqrt (1 / (6 * Real.pi ^ 4)) ≤ u L) ∧
    (1 : ℝ) / 10 ^ 25 < Real.sqrt (1 / (6 * Real.pi ^ 4)) ∧
    ¬ Tendsto (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) atTop (𝓝 0) ∧
    ¬ Axis.SmallMean (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) :=
  free_scalar_derived_shear_escapes_smallMean hL₀ hu_nn hOS

example {g : Gauge} {R : Reference g} {Q : Theory R}
    (S : RotationShearSystem Q)
    (hfloor : ∀ L > 0, Real.sqrt (1 / (6 * Real.pi ^ 4)) ≤ S.u L) :
    1 ≤ contractionConst S.A S.O S.D :=
  free_scalar_escapes_rotation_shear_contraction S hfloor

example :
    (∀ t > 0, freeScalarSpectrum.N t = 1 / t ^ 2) ∧
    (∀ t > 0, freeScalarSpectrum.M t = 1 / t) ∧
    Tendsto freeScalarSpectrum.M atTop (𝓝 0) :=
  freeScalarSpectrum_moments

example (E : Experiment freeScalarSpectrum)
    {K : ℝ → ℕ → ℝ} (hm : ∀ t > 0, SelfRotor.Matches (K t) (freeScalarSpectrum.D t)) :
    (∀ δ > 0, ¬ E.Survives δ) ∧ (∀ Δ > 0, ¬ SelfRotor.Drops K Δ) :=
  freeScalarSpectrum_escapes_flexibility_and_returns E hm

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) (p : F.Predictions) {spacing : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) {x : H} (hx : x ∈ F.probes) (h : S.center x ≠ 0)
    (hgapless : (detector S h).edge = 0) :
    ¬ F.PredictionTest p spacing δ :=
  gapless_probe_escapes_predictionTest F p hδ hx h hgapless
