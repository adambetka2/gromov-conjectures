import ym_mass_gap.rotation_shear

/-!
Independent statement audit for `ym_mass_gap.rotation_shear`.
Restates every public theorem as an `example` directly against `Final.from_shear`,
`Final.from_flexibility`, `Final.from_returns`, `AxisContinuum`,
`ContinuumTarget.Assembly`, `Vacuum.Assembly`, `Infrared`, and `MatrixValley`,
ensuring exact quantifier order, signs, domains, and nonvacuity.
-/
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Real Finset
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.ContinuumTarget.Assembly
open YMMassGap.Bending YMMassGap.Response YMMassGap.Vacuum YMMassGap.Vacuum.Assembly
open YMMassGap.Bending.GaussCost.MatrixValley YMMassGap.Infrared
open YMMassGap.RotationShear
open scoped RealInnerProductSpace ContDiff

/-! ## 1. Geometry and exact rotation-shear constants (`rotation.md` §§2–5) -/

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

/-! ## 2. Continuum rotation-shear contraction engine → `Final.from_shear` -/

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

/-! ## 3. Källén–Lehmann stress-tensor sum rules & `Stress.traceless_impossible` -/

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
    (¬ ∀ (P : Gromov.Physics.YangMills.YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x,
        ∑ i : Index, sign i * (Q.stress.B i i).val (g.jet P x) = 0) ∧
    (∃ f h : Test, Q.stress.connected f h ≠ 0) :=
  theory_stress_not_traceless Q

/-! ## 4. Critical spacing window → `Final.from_flexibility` & `Final.from_returns` -/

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

example {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (p : SemigroupPredictions F)
    {spacing : ℕ → ℝ} {δ α C_dyn : ℝ}
    (hδ : 0 < δ) (hα_nn : 0 ≤ α)
    (hk : Tendsto F.κ atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2)
    (hquad : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 α))
    (hsurplus : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      ∃ᶠ t : ℝ in atTop, 0 < t ∧
        δ + (α / 6) * (third (detector Q.sector h) t / (detector Q.sector h).N t) < C_dyn ∧
        ∃ᶠ n in atTop,
          let E := F.read x hx h
          (C_dyn - F.κ n / 2) * (E.cutoff n).M t ≤ E.split.bend n t + E.split.vacuum n t) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m :=
  mass_gap_of_dynamical_surplus_semigroup_window Q F p hδ hα_nn hk hpos hquad hsurplus

example {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (p : F.Predictions)
    {spacing : ℕ → ℝ} {δ c C_dyn : ℝ}
    (hδ : 0 < δ) (hc_nn : 0 ≤ c)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2)
    (hlin : Tendsto (fun n => F.κ n * spacing n) atTop (𝓝 c))
    (hsurplus : ∀ x, ∀ hx : x ∈ F.probes, ∀ h : Q.sector.center x ≠ 0,
      ∃ᶠ t : ℝ in atTop, 0 < t ∧
        δ + (c / 4) * (second (detector Q.sector h) t / (detector Q.sector h).N t) < C_dyn ∧
        ∃ᶠ n in atTop,
          let E := F.read x hx h
          (C_dyn - F.κ n / 2) * (E.cutoff n).M t ≤ E.split.bend n t + E.split.vacuum n t) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m :=
  mass_gap_of_dynamical_surplus_linear_window Q F p hδ hc_nn hpos hlin hsurplus

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {E : Type*} [TopologicalSpace E]
    {A : E → Q.H} (hc : Continuous A) (ht : LocallyTotal A)
    {K : E → ℝ → ℕ → ℝ} {U : Set E} (hu : ¬ IsMeagre U)
    (hm : ∀ u ∈ U, ∀ t > 0,
      SelfRotor.Matches (K u t) (SelfRotor.diag Q.sector (Q.sector.center (A u)) t))
    (hsurp : ∀ u ∈ U, ∃ h : Q.sector.center (A u) ≠ 0,
      ∃ Ex : Experiment (detector Q.sector h), ∃ δ_u > 0,
        ∀ r < δ_u, ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop,
          (r - Ex.κ n / 2) * (Ex.cutoff n).M t ≤ Ex.split.bend n t + Ex.split.vacuum n t) :
    ∃! m : ℝ, Final.AtMass Q m :=
  mass_gap_of_nonmeagre_dynamical_surplus Q hc ht hu hm hsurp

example (E₁ E₂ : ℝ) (h1 : 0 < E₁) (h12 : E₁ < E₂) {t : ℝ} (ht : 0 < t) :
    let S := twoModeSpectrum E₁ E₂ h1 h12
    Tendsto (fun h => (S.M t - (twoModeSemigroupPrediction E₁ E₂ h1 h12 t).toPrediction.rate h) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun h => (S.M t - (adversarialPrediction S ht).rate h) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 ((second S t / S.D t - S.M t ^ 2) / 2)) ∧
    0 < (second S t / S.D t - S.M t ^ 2) / 2 :=
  twoMode_semigroup_vs_adversarial_slope E₁ E₂ h1 h12 ht

/-! ## 5. Falsification-first checks: free massless Maxwell (`U(1)`) & free massless scalar -/

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {g : Gauge} {S : Sector H} {F : Fields g S} (T : Stress F)
    (hBel : ∀ (i : Index) (P : Gromov.Physics.YangMills.YMField 4 g.d),
      ContDiff ℝ ∞ P → ∀ x,
        (T.B i i).val (g.jet P x) = (belinfantePlusTrace g 0 i i).val (g.jet P x)) :
    (∀ (f : Test) (v : F.D), T.trace f v = 0) ∧ ¬ T.TraceLaw :=
  maxwell_traceless_fails_traceLaw T hBel

example {u : ℝ → ℝ} {L₀ : ℝ} {d_A : ℕ}
    (hL₀ : 0 < L₀) (hd : 0 < d_A)
    (hfloor : ∀ L > 0, Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) ≤ u L) :
    (1 : ℝ) / 10 ^ 25 < Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) ∧
    ¬ Tendsto (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) atTop (𝓝 0) ∧
    ¬ Axis.SmallMean (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) :=
  maxwell_shear_floor_escapes_smallMean hL₀ hd hfloor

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

example {u : ℝ → ℝ} {L₀ : ℝ} (hL₀ : 0 < L₀)
    (hfloor : ∀ L > 0, Real.sqrt (1 / (6 * Real.pi ^ 4)) ≤ u L) :
    (1 : ℝ) / 10 ^ 25 < Real.sqrt (1 / (6 * Real.pi ^ 4)) ∧
    ¬ Tendsto (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) atTop (𝓝 0) ∧
    ¬ Axis.SmallMean (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) :=
  free_scalar_shear_floor_escapes_smallMean hL₀ hfloor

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
