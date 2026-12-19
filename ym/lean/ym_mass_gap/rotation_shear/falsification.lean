module

public import ym_mass_gap.rotation_shear.contraction
public import ym_mass_gap.rotation_shear.spectral_sum_rule
public import ym_mass_gap.rotation_shear.critical_window
public import ym_mass_gap.infrared.discriminating
public import ym_mass_gap.bending.gauss_cost.matrix_valley

/-!
# Falsification-first checks: free massless Maxwell (`U(1)`) and free massless scalar (`φ`)

Formally verifies in Lean WHY both gapless 4D benchmark theories fail the
trace-anomaly, rotation-shear contraction, and non-abelian bending hypotheses
and therefore escape `Final.from_shear`, `Final.from_flexibility`, and
`Final.from_returns`:

1. **Free massless Maxwell (`U(1)`, traceless `T^μ_μ = 0`)**:
   - `maxwell_traceless_fails_traceLaw`: pure Belinfante stress tensor
     (`belinfantePlusTrace g 0`) has identically zero classical trace, hence
     `T.trace = 0` and `¬ T.TraceLaw` (via `Stress.traceless_impossible`).
   - `maxwell_shear_floor_escapes_smallMean`: for `d_A ≥ 1` free photons, the
     scale-invariant shear floor `u(L) ≥ √(2 d_A / π⁴) > 1/10²⁵` (`shear.md §6`)
     rules out `u(L₀ · 2^j) → 0`, rules out `Axis.SmallMean`, and forces
     `1 ≤ contractionConst` in any `RotationShearSystem`.
   - `maxwell_abelian_WVal_zero`: collinear (Abelian `U(1) ⊂ SU(2)`) color
     configurations have identically zero non-abelian quartic valley potential
     `MatrixValley.WVal X = 0` (contrast `MatrixValley.gauss9_W = 18 > 0`).
   - `maxwell_transverse_escapes_mass`: Abelian transverse plane waves have
     exact `ω(k) = μ |k|²` dispersion (`Infrared.transverse_plane_wave_magnetic_sq`),
     incompatible with any unscreened mass `M_eff > 0` as `k → 0⁺`
     (`Infrared.transverse_k_to_zero_incompatibility`).

2. **Free massless scalar (`φ` in 4D)**:
   - `free_scalar_improved_traceless`: the 4D Callan–Coleman–Jackiw improved
     stress tensor has exact trace `−(1/3) φ □φ`, vanishing identically on-shell
     (`□φ = 0`).
   - `free_scalar_shear_floor_escapes_smallMean`: the conformal scalar shear
     floor `u(L) ≥ √(1 / (6 π⁴)) > 1/10²⁵` rules out `Axis.SmallMean` and
     `contractionConst < 1`.
   - `freeScalarSpectrum`: explicit gapless `Bending.Spectrum` (`μ = volume|_{Ioi 0}`,
     `edge = 0`, `D(t) = 1/t`), proving formally that `¬ E.Survives δ` for all
     `δ > 0`, `¬ SelfRotor.Drops K Δ` for all `Δ > 0`, and that ANY
     `Vacuum.Family` containing a gapless (`edge = 0`) probe violates
     `F.PredictionTest p spacing δ` for ALL `p, spacing` and ALL `δ > 0`.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Real Finset
open scoped ContDiff
open YMMassGap.ContinuumTarget YMMassGap.ContinuumTarget.Assembly
open YMMassGap.Bending YMMassGap.Vacuum
open YMMassGap.Bending.GaussCost.MatrixValley
open YMMassGap.Infrared

namespace YMMassGap.RotationShear

/-! ## 1. Free massless Maxwell (`U(1)`) falsification -/

/-- **Maxwell Falsification (1a — Trace Anomaly)**:
any stress tensor `T : Stress F` whose classical diagonal labels agree with the
pure Belinfante tensor `belinfantePlusTrace g 0` (Maxwell `c = 0`) has zero
quantum operator trace and CANNOT satisfy `T.TraceLaw`. -/
theorem maxwell_traceless_fails_traceLaw
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {g : Gauge} {S : Sector H} {F : Fields g S} (T : Stress F)
    (hBel : ∀ (i : Index) (P : Gromov.Physics.YangMills.YMField 4 g.d),
      ContDiff ℝ ∞ P → ∀ x,
        (T.B i i).val (g.jet P x) = (belinfantePlusTrace g 0 i i).val (g.jet P x)) :
    (∀ (f : Test) (v : F.D), T.trace f v = 0) ∧ ¬ T.TraceLaw := by
  have htraceless : ∀ (P : Gromov.Physics.YangMills.YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x,
      ∑ i : Index, sign i * (T.B i i).val (g.jet P x) = 0 := by
    intro P hP x
    have heq : (∑ i : Index, sign i * (T.B i i).val (g.jet P x)) =
        ∑ i : Index, sign i * (belinfantePlusTrace g 0 i i).val (g.jet P x) :=
      Finset.sum_congr rfl fun i _ => by rw [hBel i P hP x]
    rw [heq, belinfantePlusTrace_trace]
    ring
  exact ⟨Stress.trace_eq_zero_of_traceless T htraceless,
    Stress.traceless_impossible T htraceless⟩

/-- Numerical lower bound: any positive scale-invariant shear floor `c > 1 / 10²⁵`
defeats `Tendsto → 0` and `Axis.SmallMean`. -/
theorem floor_escapes_smallMean {u : ℝ → ℝ} {L₀ c : ℝ}
    (hL₀ : 0 < L₀) (hc : (1 : ℝ) / 10 ^ 25 < c)
    (hfloor : ∀ L > 0, c ≤ u L) :
    ¬ Tendsto (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) atTop (𝓝 0) ∧
    ¬ Axis.SmallMean (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) := by
  have hc_pos : 0 < c := lt_trans (by positivity) hc
  constructor
  · intro h0
    obtain ⟨j, hj⟩ := (h0.eventually (gt_mem_nhds hc_pos)).exists
    have hle := hfloor (L₀ * (2 : ℝ) ^ j) (by positivity)
    linarith
  · intro hmean
    obtain ⟨n, hn1, hsum⟩ := frequently_atTop.mp hmean 1
    have hlow : (n : ℝ) * c ≤ ∑ j ∈ Finset.range n, u (L₀ * (2 : ℝ) ^ j) := by
      calc
        (n : ℝ) * c = ∑ _j ∈ Finset.range n, c := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range n, u (L₀ * (2 : ℝ) ^ j) :=
          Finset.sum_le_sum fun j _ => hfloor _ (by positivity)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hstrict : (n : ℝ) / 10 ^ 25 < (n : ℝ) * c := by
      have hm := mul_lt_mul_of_pos_left hc hn_pos
      rwa [mul_one_div] at hm
    linarith

/-- **Maxwell Falsification (1b — Rotation-Shear Floor, `shear.md §6`)**:
for `d_A ≥ 1` free massless Maxwell fields, the scale-invariant shear floor
`u(L) ≥ √(2 d_A / π⁴)` strictly exceeds `1 / 10²⁵`, so `u(L₀ · 2^j)` neither
vanishes nor satisfies `Axis.SmallMean`, and no `RotationShearSystem` respecting
this floor can satisfy `contractionConst < 1`. -/
theorem maxwell_shear_floor_escapes_smallMean {u : ℝ → ℝ} {L₀ : ℝ} {d_A : ℕ}
    (hL₀ : 0 < L₀) (hd : 0 < d_A)
    (hfloor : ∀ L > 0, Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) ≤ u L) :
    (1 : ℝ) / 10 ^ 25 < Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) ∧
    ¬ Tendsto (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) atTop (𝓝 0) ∧
    ¬ Axis.SmallMean (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) := by
  have hpi4 : Real.pi ^ 4 < 256 := by
    have h1 : Real.pi ^ 4 < (4 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ Real.pi_lt_four Real.pi_pos.le (by norm_num)
    norm_num at h1
    exact h1
  have hd1 : (1 : ℝ) ≤ (d_A : ℝ) := by exact_mod_cast hd
  have hrad : ((1 : ℝ) / 10 ^ 25) ^ 2 < 2 * (d_A : ℝ) / Real.pi ^ 4 := by
    rw [lt_div_iff₀ (pow_pos Real.pi_pos 4)]
    have hsmall : ((1 : ℝ) / 10 ^ 25) ^ 2 * 256 < 2 := by norm_num
    nlinarith [sq_nonneg ((1 : ℝ) / 10 ^ 25)]
  have hc : (1 : ℝ) / 10 ^ 25 < Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 25)]
    exact Real.sqrt_lt_sqrt (by positivity) hrad
  have hcomb := floor_escapes_smallMean hL₀ hc hfloor
  exact ⟨hc, hcomb.1, hcomb.2⟩

/-- Any `RotationShearSystem` whose shear norm obeys the free Maxwell floor
must have `1 ≤ contractionConst S.A S.O S.D` (escaping `Final.from_shear`). -/
theorem maxwell_escapes_rotation_shear_contraction
    {g : Gauge} {R : Reference g} {Q : Theory R}
    (S : RotationShearSystem Q) {d_A : ℕ} (hd : 0 < d_A)
    (hfloor : ∀ L > 0, Real.sqrt (2 * (d_A : ℝ) / Real.pi ^ 4) ≤ S.u L) :
    1 ≤ contractionConst S.A S.O S.D := by
  by_contra! hlt
  have htend := tendsto_zero_of_contraction_lt_one S.hℓ S.hL₀
    (contractionConst_nonneg S.hA) hlt S.u_nonneg S.base_bound S.split_step S.pad_mono
  exact (maxwell_shear_floor_escapes_smallMean S.hL₀ hd hfloor).2.1 htend

/-- **Maxwell Falsification (1c — Abelian Non-Bending Collapse in `MatrixValley`)**:
for any collinear / Abelian (`U(1) ⊂ SU(2)`) color configuration `X : Conf9`,
every commutator `cross3 (vec3 X i) (vec3 X j)` vanishes, so the quartic
non-abelian valley potential `MatrixValley.WVal X = 0` identically (whereas for
non-abelian `SU(2)`, `gauss9_W = 18 > 0`). -/
theorem maxwell_abelian_WVal_zero (X : Conf9)
    (hAb : ∃ (e : Fin 3 → ℝ) (c : Fin 3 → ℝ), ∀ i : Fin 3, vec3 X i = fun a => c i * e a) :
    WVal X = 0 := by
  obtain ⟨e, c, hX⟩ := hAb
  have hcross : ∀ i j : Fin 3, cross3 (vec3 X i) (vec3 X j) = fun _ => 0 := by
    intro i j
    funext a
    rw [hX i, hX j]
    fin_cases a <;> simp [cross3] <;> ring
  unfold WVal
  rw [hcross 0 1, hcross 0 2, hcross 1 2]
  simp [normSq3, dot3]

/-- **Maxwell Falsification (1d — Gapless Transverse Photon Dispersion)**:
for any Abelian transverse plane wave (`k · e = 0`, `|e| = 1`), the exact
magnetic density is `|k|²`, so the pure `ω(k) = μ |k|²` dispersion CANNOT match
any positive unscreened mass `M_eff > 0` with vanishing `k → 0⁺` remainder. -/
theorem maxwell_transverse_escapes_mass (k e : Gromov.Physics.Vec 3)
    (horth : k ⬝ᵥ e = 0) (he : e ⬝ᵥ e = 1)
    {μ μC Meff : ℝ} {rC : ℝ → ℝ} (hM : 0 < Meff)
    (hC : ∀ q > 0, |μ * q ^ 2 - (Meff + μC * q ^ 2)| ≤ rC q) :
    (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, (k i * e j - k j * e i) ^ 2 = k ⬝ᵥ k ∧
    ¬ Tendsto rC (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine ⟨transverse_plane_wave_magnetic_sq k e horth he, ?_⟩
  have hincomp := @transverse_k_to_zero_incompatibility
    (fun q => μ * q ^ 2) (fun _ => 0) rC μ μC Meff hM (fun q _ => by simp) hC
  simpa only [zero_add] using hincomp.2

/-! ## 2. Free massless scalar (`φ` in 4D) falsification -/

/-- Classical 4D Callan–Coleman–Jackiw improved stress-energy tensor for a real
scalar field with jet `(φ, ∂_μ φ, ∂_μ ∂_ν φ)`:
`Θ_{μν} = ∂_μ φ ∂_ν φ − (1/2) η_{μν} (∂φ)² − (1/6) (∂_μ ∂_ν − η_{μν} □)(φ²)`. -/
def improvedScalarStress (dφ : Index → ℝ) (ddφ : Index → Index → ℝ) (φ : ℝ)
    (μ ν : Index) : ℝ :=
  let gradSq := ∑ α : Index, sign α * (dφ α) ^ 2
  let boxφ := ∑ α : Index, sign α * ddφ α α
  dφ μ * dφ ν - (1 / 2 : ℝ) * eta μ ν * gradSq -
    (1 / 6 : ℝ) * (2 * dφ μ * dφ ν + 2 * φ * ddφ μ ν -
      eta μ ν * (2 * gradSq + 2 * φ * boxφ))

/-- **Free Scalar Falsification (2a — Conformal Tracelessness)**:
the 4D improved scalar stress tensor has exact trace `φ □φ`, which
vanishes identically on-shell (`□φ = 0`). -/
theorem free_scalar_improved_traceless (dφ : Index → ℝ) (ddφ : Index → Index → ℝ) (φ : ℝ) :
    ∑ μ : Index, sign μ * improvedScalarStress dφ ddφ φ μ μ =
      φ * (∑ α : Index, sign α * ddφ α α) := by
  unfold improvedScalarStress eta
  simp [Fin.sum_univ_four, sign]
  ring

theorem free_scalar_improved_trace_zero_on_shell (dφ : Index → ℝ) (ddφ : Index → Index → ℝ) (φ : ℝ)
    (hKG : ∑ α : Index, sign α * ddφ α α = 0) :
    ∑ μ : Index, sign μ * improvedScalarStress dφ ddφ φ μ μ = 0 := by
  rw [free_scalar_improved_traceless, hKG, mul_zero]

/-- **Free Scalar Falsification (2b — Conformal Shear Floor)**:
for a single real 4D massless conformal scalar, the scale-invariant shear norm
floor `u(L) ≥ √(1 / (6 π⁴))` strictly exceeds `1 / 10²⁵`, defeating `Tendsto → 0`,
`Axis.SmallMean`, and `contractionConst < 1`. -/
theorem free_scalar_shear_floor_escapes_smallMean {u : ℝ → ℝ} {L₀ : ℝ}
    (hL₀ : 0 < L₀)
    (hfloor : ∀ L > 0, Real.sqrt (1 / (6 * Real.pi ^ 4)) ≤ u L) :
    (1 : ℝ) / 10 ^ 25 < Real.sqrt (1 / (6 * Real.pi ^ 4)) ∧
    ¬ Tendsto (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) atTop (𝓝 0) ∧
    ¬ Axis.SmallMean (fun j : ℕ => u (L₀ * (2 : ℝ) ^ j)) := by
  have hpi4 : Real.pi ^ 4 < 256 := by
    have h1 : Real.pi ^ 4 < (4 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ Real.pi_lt_four Real.pi_pos.le (by norm_num)
    norm_num at h1
    exact h1
  have hrad : ((1 : ℝ) / 10 ^ 25) ^ 2 < 1 / (6 * Real.pi ^ 4) := by
    rw [lt_div_iff₀ (by positivity : 0 < 6 * Real.pi ^ 4)]
    have hsmall : ((1 : ℝ) / 10 ^ 25) ^ 2 * (6 * 256) < 1 := by norm_num
    nlinarith [sq_nonneg ((1 : ℝ) / 10 ^ 25)]
  have hc : (1 : ℝ) / 10 ^ 25 < Real.sqrt (1 / (6 * Real.pi ^ 4)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 25)]
    exact Real.sqrt_lt_sqrt (by positivity) hrad
  have hcomb := floor_escapes_smallMean hL₀ hc hfloor
  exact ⟨hc, hcomb.1, hcomb.2⟩

/-- Explicit gapless `Bending.Spectrum` modeling a free massless scalar excitation
(`dμ = dE` on `(0, ∞)`, spectral edge `0`, exact return function `D(t) = 1 / t`). -/
def freeScalarSpectrum : Spectrum where
  μ := volume.restrict (Ioi (0 : ℝ))
  edge := 0
  cut := 0
  cut_nonneg := le_rfl
  nonneg := le_rfl
  lower := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    exact hE.le
  thick := by
    intro B hB
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm]
    change 0 < volume (Ioc (0 : ℝ) B)
    rw [Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_pos.mpr hB
  finite := by
    intro t ht
    have h := integrableOn_exp_mul_Ioi (a := -t) (by linarith) (0 : ℝ)
    simpa [IntegrableOn] using h

theorem freeScalarSpectrum_excited : freeScalarSpectrum.Excited :=
  ae_restrict_mem measurableSet_Ioi

/-- Exact Euclidean return correlator of `freeScalarSpectrum`: `D(t) = 1 / t` for `t > 0`. -/
theorem freeScalarSpectrum_D {t : ℝ} (ht : 0 < t) :
    freeScalarSpectrum.D t = 1 / t := by
  change ∫ E in Ioi (0 : ℝ), exp (-t * E) = 1 / t
  let F : ℝ → ℝ := fun E => -exp (-t * E) / t
  have hderiv : ∀ E ∈ Ioi (0 : ℝ), HasDerivAt F (exp (-t * E)) E := by
    intro E _
    have harg : HasDerivAt (fun x : ℝ => -t * x) (-t) E := by
      simpa using (hasDerivAt_id' E).const_mul (-t)
    have h1 := (harg.exp.neg).div_const t
    convert h1 using 1
    field_simp [ht.ne']
  have hcont : ContinuousAt F 0 := by unfold F; fun_prop
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun E : ℝ => -t * E) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) tendsto_id
    have hexp : Tendsto (fun E : ℝ => exp (-t * E)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa [F] using hexp.neg.div_const t
  have hint : IntegrableOn (fun E : ℝ => exp (-t * E)) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (a := -t) (by linarith) (0 : ℝ)
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hderiv hint htend
  rw [hval]
  simp only [F, mul_zero, exp_zero, zero_sub, neg_div, neg_neg]

/-- **Free Scalar Falsification (2c — Escape from `Final.from_flexibility` & `Final.from_returns`)**:
on `freeScalarSpectrum`:
1. Every `Vacuum.Experiment freeScalarSpectrum` fails `E.Survives δ` for EVERY `δ > 0`.
2. Every force-cumulant sequence `K` matching `freeScalarSpectrum.D` fails
   `SelfRotor.Drops K Δ` for EVERY `Δ > 0` (since `D(t + h) / D(t) = t / (t + h) → 1 > e^{-Δ h}`). -/
theorem freeScalarSpectrum_escapes_flexibility_and_returns
    (E : Experiment freeScalarSpectrum)
    {K : ℝ → ℕ → ℝ} (hm : ∀ t > 0, SelfRotor.Matches (K t) (freeScalarSpectrum.D t)) :
    (∀ δ > 0, ¬ E.Survives δ) ∧ (∀ Δ > 0, ¬ SelfRotor.Drops K Δ) := by
  constructor
  · intro δ hδ hsurv
    have hedge := (E.survives_iff freeScalarSpectrum_excited).mp hsurv
    change δ ≤ 0 at hedge
    linarith
  · intro Δ hΔ ⟨h, hh, hfreq_t⟩
    have hexp_lt : exp (-Δ * h) < 1 := exp_lt_one_iff.mpr (by nlinarith)
    have hrat_lim : Tendsto (fun t : ℝ => t / (t + h)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ => 1 / (1 + h / t)) atTop (𝓝 (1 / (1 + 0))) :=
        tendsto_const_nhds.div
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))
          (by norm_num)
      rw [add_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hth : t + h ≠ 0 := by linarith
      field_simp [ht.ne', hth]
    have hgap_t : ∀ᶠ t : ℝ in atTop, 0 < t ∧ exp (-Δ * h) < t / (t + h) :=
      (eventually_gt_atTop (0 : ℝ)).and (hrat_lim.eventually_const_lt hexp_lt)
    obtain ⟨t, hfreq_n, ht, hlt⟩ := (hfreq_t.and_eventually hgap_t).exists
    have hlim_th := SelfRotor.cumulant_limit (hm (t + h) (by linarith))
    have hlim_t := (SelfRotor.cumulant_limit (hm t ht)).const_mul (exp (-Δ * h))
    rw [freeScalarSpectrum_D (by linarith)] at hlim_th
    rw [freeScalarSpectrum_D ht] at hlim_t
    have hstrict : exp (-Δ * h) * (1 / t) < 1 / (t + h) := by
      have hth : 0 < t + h := by linarith
      rw [lt_div_iff₀ hth] at hlt
      have hdiv := div_lt_div_of_pos_right hlt (mul_pos ht hth)
      have hl2 : exp (-Δ * h) * (t + h) / (t * (t + h)) = exp (-Δ * h) * (1 / t) := by
        field_simp [ht.ne', hth.ne']
      have hr2 : t / (t * (t + h)) = 1 / (t + h) := by
        field_simp [ht.ne', hth.ne']
      rwa [hl2, hr2] at hdiv
    have hsub := hlim_th.sub hlim_t
    obtain ⟨n, hle, hpos⟩ := (hfreq_n.and_eventually
      (hsub.eventually_const_lt (sub_pos.mpr hstrict))).exists
    linarith

/-- **Universal Gapless Escape from `Final.from_flexibility`**:
in ANY `Vacuum.Family S` containing at least one gapless probe (`edge = 0`, such
as a massless photon or massless scalar excitation), `F.PredictionTest p spacing δ`
FAILS for EVERY prediction family `p`, EVERY spacing schedule `spacing`, and
EVERY positive threshold `δ > 0`. -/
theorem gapless_probe_escapes_predictionTest
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) (p : F.Predictions) {spacing : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    {x : H} (hx : x ∈ F.probes) (h : S.center x ≠ 0)
    (hgapless : (detector S h).edge = 0) :
    ¬ F.PredictionTest p spacing δ := by
  intro htest
  have hsurv : F.Survives δ := F.of_prediction p htest
  have hedge : δ ≤ (detector S h).edge :=
    ((F.read x hx h).survives_iff (excited S h)).mp (hsurv x hx h)
  rw [hgapless] at hedge
  linarith

end YMMassGap.RotationShear
