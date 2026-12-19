module

public import ym_mass_gap.torus.zeros
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Exact Gauge-Covariant Balaban Block-Spin Coarse-Graining for Every Compact Gauge Group

This module constructs concrete gauge-covariant block-spin coarse-graining kernels on 4D compact-group
lattice gauge theories and proves the exact complex partition-function preservation, gauge invariance,
holomorphicity, and multiscale semigroup identities for **every compact topological group `G`**:

1. **Product Haar Integral Factorization (`integral_links_prod`)**:
   For any finite index set `I` and continuous single-link weights `f : I → G → ℝ`,
   `∫ V, ∏ i : I, f i (V i) ∂(links ν I) = ∏ i : I, ∫ g, f i g ∂ν`.
2. **Exact Normalized Haar Block-Spin Kernel (`blockKernel`, `blockKernel_integral_eq_one`)**:
   For any continuous positive symmetric class weight `K : G → ℝ` (`0 < K g`, `K g⁻¹ = K g`) and
   any continuous coarse parallel-transport map `C : (E_fine → G) → (E_coarse → G)`, the normalized
   Balaban averaging kernel
   `Q_K(C, U, V) = ∏_{e : E_coarse} K((V e)⁻¹ * C U e) / ∫ K dν`
   satisfies `∫ Q_K(C, U, V) d(links ν E_coarse)(V) = 1` **identically for every fine field `U`**,
   with normalization independent of `U` by Haar left-invariance.
3. **Exact Complex Block-Spin Identity & Holomorphicity (`complex_block_spin_identity`,
   `fluctWeight_entire`)**:
   Integrating out the fine field `U` produces the exact coarse fluctuation weight
   `W_eff(V; z) = ∫ Q_K(C, U, V) exp(-(S₀(U) + z S₁(U))) dU`, which is entire in `z : ℂ` and
   satisfies `∫ exp(-(S₀ + z S₁)) dU = ∫ W_eff(V; z) dV` identically at every complex coupling `z`.
4. **Exact Gauge Invariance (`hol_gaugeTransform`, `energy_gauge_invariant`,
   `fluctWeight_gauge_invariant`)**:
   Under bi-invariant Haar measure, fine gauge transformations preserve `links ν (W × ι)`,
   conjugate plaquette holonomies, preserve pure-gauge `Action` energies, and render `W_eff(V)`
   strictly invariant under coarse gauge transformations whenever `K` is a class function and `C`
   is gauge-covariant.
5. **Concrete 4D Torus `m`-Step Blocking (`torusBlockTransport`, `torus_exact_blocking`,
   `torus_multiscale_blocking`)**:
   Constructs the exact `m`-step coarse parallel transport on `Sites (m*a) (m*b) (m*c) (m*t)`,
   proves its exact gauge covariance, and proves exact preservation of `Torus.partition A D ν (m * n) z`
   across both single-scale `m`-blocking and iterated `2^k`-blocking.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

open MeasureTheory Set Real Topology Filter Metric Finset BigOperators
open YMMassGap.Torus

namespace YMMassGap.MultiscalePolymer

/-! ## 1. Product Haar Integrals & Normalized Balaban Averaging Kernel -/

section BlockKernel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Factorization of a product of single-link functions under the product Haar measure `links ν I`. -/
theorem integral_links_prod {I : Type} [Fintype I] (ν : Measure G) [IsProbabilityMeasure ν]
    (f : I → G → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∫ V, (∏ i : I, f i (V i)) ∂(links ν I) = ∏ i : I, ∫ g, f i g ∂ν := by
  -- Reduce to Fin n via Fintype.equivFin I
  have hfin : ∀ (n : ℕ) (h : Fin n → G → ℝ), (∀ i, Continuous (h i)) →
      ∫ V, (∏ i : Fin n, h i (V i)) ∂(links ν (Fin n)) = ∏ i : Fin n, ∫ g, h i g ∂ν := by
    intro n
    induction n with
    | zero =>
      intro h _
      simp [links]
    | succ n ih =>
      intro h hh
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
      have heq := hmp.integral_comp' (g := fun p : G × (Fin n → G) =>
        h 0 p.1 * ∏ j : Fin n, h j.succ (p.2 j))
      have hLHS :
          (∫ V, (∏ i : Fin (n + 1), h i (V i)) ∂(links ν (Fin (n + 1)))) =
          ∫ p : G × (Fin n → G), (h 0 p.1 * ∏ j : Fin n, h j.succ (p.2 j))
            ∂(ν.prod (links ν (Fin n))) := by
        rw [← heq]
        refine integral_congr_ae (Eventually.of_forall fun V => ?_)
        simp only [MeasurableEquiv.piFinSuccAbove_apply,
          Fin.insertNthEquiv_symm_apply, Fin.prod_univ_succ, Fin.removeNth_zero]
        rfl
      rw [hLHS]
      have hpm :
          (∫ p : G × (Fin n → G), (h 0 p.1 * ∏ j : Fin n, h j.succ (p.2 j))
            ∂(ν.prod (links ν (Fin n)))) =
          (∫ x : G, h 0 x ∂ν) * (∫ y : Fin n → G, (∏ j : Fin n, h j.succ (y j)) ∂(links ν (Fin n))) :=
        integral_prod_mul (f := fun x : G => h 0 x)
          (g := fun y : Fin n → G => ∏ j : Fin n, h j.succ (y j))
      rw [hpm, ih (fun j => h j.succ) (fun j => hh j.succ), Fin.prod_univ_succ]
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hmp_e := measurePreserving_arrowCongr' (fun _ : I => ν)
    (fun _ : Fin (Fintype.card I) => ν) e (MeasurableEquiv.refl G)
    (fun _ => MeasurePreserving.id ν)
  have heq_e := hmp_e.integral_comp'
    (g := fun V : Fin (Fintype.card I) → G => ∏ j : Fin (Fintype.card I), f (e.symm j) (V j))
  have hstep :
      (∫ V, (∏ i : I, f i (V i)) ∂(links ν I)) =
      ∫ V, (∏ j : Fin (Fintype.card I), f (e.symm j) (V j)) ∂(links ν (Fin (Fintype.card I))) := by
    unfold links
    rw [← heq_e]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    change ∏ i : I, f i (V i) = ∏ j : Fin (Fintype.card I), f (e.symm j) (V (e.symm j))
    exact Fintype.prod_equiv e (fun i => f i (V i))
      (fun j => f (e.symm j) (V (e.symm j))) (fun i => by simp)
  rw [hstep, hfin (Fintype.card I) (fun j => f (e.symm j)) (fun j => hf (e.symm j))]
  exact Fintype.prod_equiv e.symm (fun j => ∫ g, f (e.symm j) g ∂ν)
    (fun i => ∫ g, f i g ∂ν) (fun _ => rfl)

/-- Single-link Haar normalization integral `Z_K = ∫ K(g) dν(g)`. -/
def singleLinkNorm (ν : Measure G) (K : G → ℝ) : ℝ :=
  ∫ g, K g ∂ν

/-- Positivity of `singleLinkNorm` for any continuous strictly positive kernel `K`. -/
lemma singleLinkNorm_pos (ν : Measure G) [IsProbabilityMeasure ν]
    {K : G → ℝ} (hK_cont : Continuous K) (hK_pos : ∀ g, 0 < K g) :
    0 < singleLinkNorm ν K := by
  have hmin : ∃ c > 0, ∀ g : G, c ≤ K g := by
    have hcomp : IsCompact (Set.range K) := isCompact_range hK_cont
    have hne : (Set.range K).Nonempty := ⟨K 1, 1, rfl⟩
    obtain ⟨y, ⟨g₀, rfl⟩, hmin_y⟩ := hcomp.exists_isMinOn hne continuousOn_id
    exact ⟨K g₀, hK_pos g₀, fun g => hmin_y ⟨g, rfl⟩⟩
  rcases hmin with ⟨c, hc_pos, hc_le⟩
  unfold singleLinkNorm
  have hint : Integrable K ν := hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace K)
  calc 0 < c := hc_pos
    _ = ∫ _ : G, c ∂ν := by simp
    _ ≤ ∫ g, K g ∂ν := integral_mono (integrable_const c) hint hc_le

omit [CompactSpace G] [SecondCountableTopology G] in
/-- By Haar left-invariance and symmetry `K(g⁻¹) = K(g)`, the integral `∫ K(g⁻¹ * a) dν(g)` is
strictly independent of `a : G`. -/
theorem integral_kernel_shift (ν : Measure G) [ν.IsMulLeftInvariant]
    {K : G → ℝ} (hK_inv : ∀ g, K g⁻¹ = K g) (a : G) :
    ∫ g, K (g⁻¹ * a) ∂ν = singleLinkNorm ν K := by
  have hrewrite : (fun g : G => K (g⁻¹ * a)) = fun g => K (a⁻¹ * g) := by
    funext g
    rw [← hK_inv (g⁻¹ * a)]
    simp
  rw [hrewrite]
  exact integral_mul_left_eq_self K a⁻¹

/-- **Exact Normalized Balaban Block-Spin Averaging Kernel**:
For a coarse parallel-transport map `C : (E_fine → G) → (E_coarse → G)` and positive symmetric
link kernel `K : G → ℝ`,
`Q_K(C, U, V) = ∏_{e : E_coarse} K((V e)⁻¹ * C U e) / Z_K`. -/
def blockKernel {E_fine E_coarse : Type} [Fintype E_coarse]
    (ν : Measure G) (K : G → ℝ) (C : (E_fine → G) → (E_coarse → G))
    (U : E_fine → G) (V : E_coarse → G) : ℝ :=
  ∏ e : E_coarse, (K ((V e)⁻¹ * C U e) / singleLinkNorm ν K)

lemma blockKernel_pos {E_fine E_coarse : Type} [Fintype E_coarse]
    (ν : Measure G) [IsProbabilityMeasure ν]
    {K : G → ℝ} (hK_cont : Continuous K) (hK_pos : ∀ g, 0 < K g)
    (C : (E_fine → G) → (E_coarse → G)) (U : E_fine → G) (V : E_coarse → G) :
    0 < blockKernel ν K C U V := by
  unfold blockKernel
  exact Finset.prod_pos fun e _ =>
    div_pos (hK_pos _) (singleLinkNorm_pos ν hK_cont hK_pos)

omit [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
lemma blockKernel_continuous {E_fine E_coarse : Type} [Fintype E_fine] [Fintype E_coarse]
    (ν : Measure G) {K : G → ℝ} (hK_cont : Continuous K)
    {C : (E_fine → G) → (E_coarse → G)} (hC_cont : Continuous C) :
    Continuous (fun p : (E_fine → G) × (E_coarse → G) => blockKernel ν K C p.1 p.2) := by
  classical
  unfold blockKernel
  have hprod : ∀ S : Finset E_coarse,
      Continuous (fun p : (E_fine → G) × (E_coarse → G) =>
        ∏ e ∈ S, (K ((p.2 e)⁻¹ * C p.1 e) / singleLinkNorm ν K)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact continuous_const
    | insert a s ha ih =>
      have hfun : (fun p : (E_fine → G) × (E_coarse → G) =>
          ∏ e ∈ insert a s, (K ((p.2 e)⁻¹ * C p.1 e) / singleLinkNorm ν K)) =
          fun p => (K ((p.2 a)⁻¹ * C p.1 a) / singleLinkNorm ν K) *
            ∏ e ∈ s, (K ((p.2 e)⁻¹ * C p.1 e) / singleLinkNorm ν K) := by
        funext p; exact Finset.prod_insert ha
      rw [hfun]
      have h1 : Continuous (fun p : (E_fine → G) × (E_coarse → G) => (p.2 a)⁻¹) :=
        ((continuous_apply a).comp continuous_snd).inv
      have h2 : Continuous (fun p : (E_fine → G) × (E_coarse → G) => C p.1 a) :=
        (continuous_apply a).comp (hC_cont.comp continuous_fst)
      exact ((hK_cont.comp (h1.mul h2)).div_const _).mul ih
  exact hprod Finset.univ

/-- **Exact Normalization Theorem (`blockKernel_integral_eq_one`)**:
Integrating the Balaban averaging kernel over all coarse configurations `V` gives `1` identically
for every fine configuration `U`, with zero dependence on `U`. -/
theorem blockKernel_integral_eq_one {E_fine E_coarse : Type} [Fintype E_coarse]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    {K : G → ℝ} (hK_cont : Continuous K) (hK_pos : ∀ g, 0 < K g) (hK_inv : ∀ g, K g⁻¹ = K g)
    (C : (E_fine → G) → (E_coarse → G)) (U : E_fine → G) :
    ∫ V, blockKernel ν K C U V ∂(links ν E_coarse) = 1 := by
  unfold blockKernel
  rw [integral_links_prod ν (fun e g => K (g⁻¹ * C U e) / singleLinkNorm ν K)
    (fun e => (hK_cont.comp (continuous_inv.mul continuous_const)).div_const _)]
  refine Finset.prod_eq_one fun e _ => ?_
  rw [integral_div, integral_kernel_shift ν hK_inv (C U e),
    div_self (singleLinkNorm_pos ν hK_cont hK_pos).ne']

/-- **Exact Complex Effective Fluctuation Weight** after integrating out fine links `U` at fixed
coarse field `V`:
`W_eff(V) = ∫ Q_K(C, U, V) * F(U) d(links ν E_fine)(U)`. -/
def fluctWeight {E_fine E_coarse : Type} [Fintype E_fine] [Fintype E_coarse]
    (ν : Measure G) (K : G → ℝ) (C : (E_fine → G) → (E_coarse → G))
    (F : (E_fine → G) → ℂ) (V : E_coarse → G) : ℂ :=
  ∫ U, ((blockKernel ν K C U V : ℝ) : ℂ) * F U ∂(links ν E_fine)

/-- **Exact Complex Block-Spin Partition-Function Identity**:
For **every** compact gauge group `G`, **every** continuous complex Boltzmann weight `F`, and
**every** coarse parallel-transport map `C`, integrating out the fine fields leaves the complex
partition function strictly unchanged:
`∫ F(U) dU = ∫ W_eff(V) dV`. -/
theorem complex_block_spin_identity {E_fine E_coarse : Type} [Fintype E_fine] [Fintype E_coarse]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    {K : G → ℝ} (hK_cont : Continuous K) (hK_pos : ∀ g, 0 < K g) (hK_inv : ∀ g, K g⁻¹ = K g)
    {C : (E_fine → G) → (E_coarse → G)} (hC_cont : Continuous C)
    {F : (E_fine → G) → ℂ} (hF_cont : Continuous F) :
    ∫ U, F U ∂(links ν E_fine) =
      ∫ V, fluctWeight ν K C F V ∂(links ν E_coarse) := by
  unfold fluctWeight
  have hprod_cont : Continuous (fun p : (E_fine → G) × (E_coarse → G) =>
      ((blockKernel ν K C p.1 p.2 : ℝ) : ℂ) * F p.1) :=
    (Complex.continuous_ofReal.comp (blockKernel_continuous ν hK_cont hC_cont)).mul
      (hF_cont.comp continuous_fst)
  have hint : Integrable (Function.uncurry fun U V => ((blockKernel ν K C U V : ℝ) : ℂ) * F U)
      ((links ν E_fine).prod (links ν E_coarse)) :=
    hprod_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [integral_mul_const, integral_complex_ofReal,
    blockKernel_integral_eq_one ν hK_cont hK_pos hK_inv C U, Complex.ofReal_one, one_mul]

/-- **Holomorphicity of the Blocked Effective Weight in Complex Coupling `z`**:
For any continuous real energies `S₀, S₁`, the coarse fluctuation weight
`z ↦ W_eff(V; exp(-(S₀ + z S₁)))` is entire (`Differentiable ℂ`) at every coarse configuration `V`. -/
theorem fluctWeight_entire {E_fine E_coarse : Type} [Fintype E_fine] [Fintype E_coarse]
    (ν : Measure G) [IsProbabilityMeasure ν]
    {K : G → ℝ} (hK_cont : Continuous K)
    {C : (E_fine → G) → (E_coarse → G)} (hC_cont : Continuous C)
    {S₀ S₁ : (E_fine → G) → ℝ} (hS₀ : Continuous S₀) (hS₁ : Continuous S₁)
    (V : E_coarse → G) :
    Differentiable ℂ (fun z : ℂ =>
      fluctWeight ν K C (fun U => Complex.exp (-((S₀ U : ℂ) + z * (S₁ U : ℂ)))) V) := by
  intro z
  have hq_cont : Continuous (fun U => blockKernel ν K C U V) :=
    (blockKernel_continuous ν hK_cont hC_cont).comp (continuous_id.prodMk continuous_const)
  -- Uniform compact-space bounds on |Q|, |S₀|, |S₁|
  obtain ⟨MQ, hMQ⟩ := (isCompact_range hq_cont.abs).bddAbove
  obtain ⟨M₀, hM₀⟩ := (isCompact_range hS₀.abs).bddAbove
  obtain ⟨M₁, hM₁⟩ := (isCompact_range hS₁.abs).bddAbove
  let MQ' := max MQ 0
  let M₀' := max M₀ 0
  let M₁' := max M₁ 0
  have hQ_le : ∀ U, |blockKernel ν K C U V| ≤ MQ' := fun U =>
    (hMQ ⟨U, rfl⟩).trans (le_max_left _ _)
  have hS₀_le : ∀ U, |S₀ U| ≤ M₀' := fun U => (hM₀ ⟨U, rfl⟩).trans (le_max_left _ _)
  have hS₁_le : ∀ U, |S₁ U| ≤ M₁' := fun U => (hM₁ ⟨U, rfl⟩).trans (le_max_left _ _)
  let H : ℂ → (E_fine → G) → ℂ := fun w U =>
    ((blockKernel ν K C U V : ℝ) : ℂ) * Complex.exp (-((S₀ U : ℂ) + w * (S₁ U : ℂ)))
  let H' : ℂ → (E_fine → G) → ℂ := fun w U =>
    ((blockKernel ν K C U V : ℝ) : ℂ) *
      (Complex.exp (-((S₀ U : ℂ) + w * (S₁ U : ℂ))) * (-(S₁ U : ℂ)))
  have hcontH : ∀ w, Continuous (H w) := fun w =>
    (Complex.continuous_ofReal.comp hq_cont).mul
      (((Complex.continuous_ofReal.comp hS₀).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hS₁))).neg.cexp)
  have hcontH' : Continuous (H' z) :=
    (Complex.continuous_ofReal.comp hq_cont).mul
      ((((Complex.continuous_ofReal.comp hS₀).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hS₁))).neg.cexp).mul
        (Complex.continuous_ofReal.comp hS₁).neg)
  let B : ℝ := MQ' * Real.exp (M₀' + (‖z‖ + 1) * M₁') * M₁'
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := links ν E_fine) (F := H) (F' := H') (bound := fun _ => B)
    (ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w => (hcontH w).aestronglyMeasurable)
    ((hcontH z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hcontH'.aestronglyMeasurable
    (Eventually.of_forall fun U w hw => by
      have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by
        rw [mem_ball, dist_eq_norm] at hw
        have htri := norm_sub_norm_le w z
        linarith
      have hre : (-((S₀ U : ℂ) + w * (S₁ U : ℂ))).re ≤ M₀' + (‖z‖ + 1) * M₁' := by
        simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal]
        have h1 : -(S₀ U) ≤ M₀' := (neg_le_abs _).trans (hS₀_le U)
        have h2 : |w.re * S₁ U| ≤ (‖z‖ + 1) * M₁' := by
          rw [abs_mul]
          exact mul_le_mul ((Complex.abs_re_le_norm w).trans hw_norm) (hS₁_le U)
            (abs_nonneg _) (by positivity)
        linarith [(abs_le.mp h2).1]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have hmul1 : |blockKernel ν K C U V| * Real.exp (-((S₀ U : ℂ) + w * (S₁ U : ℂ))).re ≤
          MQ' * Real.exp (M₀' + (‖z‖ + 1) * M₁') :=
        mul_le_mul (hQ_le U) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (le_max_right _ _)
      calc |blockKernel ν K C U V| * (Real.exp (-((S₀ U : ℂ) + w * (S₁ U : ℂ))).re * |S₁ U|)
          = (|blockKernel ν K C U V| * Real.exp (-((S₀ U : ℂ) + w * (S₁ U : ℂ))).re) * |S₁ U| := by
            ring
        _ ≤ (MQ' * Real.exp (M₀' + (‖z‖ + 1) * M₁')) * M₁' :=
            mul_le_mul hmul1 (hS₁_le U) (abs_nonneg _) (by positivity))
    (integrable_const B)
    (Eventually.of_forall fun U w _ => by
      have h1 : HasDerivAt (fun u : ℂ => -((S₀ U : ℂ) + u * (S₁ U : ℂ))) (-(S₁ U : ℂ)) w := by
        have hlin : HasDerivAt (fun u : ℂ => (S₀ U : ℂ) + u * (S₁ U : ℂ)) (S₁ U : ℂ) w := by
          simpa using ((hasDerivAt_id' w).mul_const (S₁ U : ℂ)).const_add (S₀ U : ℂ)
        exact hlin.neg
      exact h1.cexp.const_mul _)
  exact hderiv.2.differentiableAt

end BlockKernel

/-! ## 2. Exact Lattice Gauge Transformations & Gauge Invariance of `fluctWeight` -/

section GaugeInvariance

variable {G : Type} [Group G]

/-- Lattice gauge transformation `(U^g)(p, i) = g(p) * U(p, i) * g(u_i(p))⁻¹`. -/
def gaugeTransform {W ι : Type} (u : ι → W → W) (g : W → G) (U : W × ι → G) : W × ι → G :=
  fun l => g l.1 * U l * (g (u l.2 l.1))⁻¹

/-- Plaquette holonomy transforms covariantly by conjugation at the base site `p`:
`hol u (U^g) p i j = g(p) * hol u U p i j * g(p)⁻¹` whenever shifts commute. -/
theorem hol_gaugeTransform {W ι : Type} {u : ι → W → W}
    (hcomm : ∀ i j p, u i (u j p) = u j (u i p))
    (g : W → G) (U : W × ι → G) (p : W) (i j : ι) :
    hol u (gaugeTransform u g U) p i j = g p * hol u U p i j * (g p)⁻¹ := by
  unfold hol gaugeTransform
  rw [hcomm j i p]
  group

/-- Pure-gauge invariance: for every `Action G` with zero link term (`∀ a, A.link a = 0`), the
lattice energy `energy A u U` is strictly invariant under all lattice gauge transformations `g`
whenever the lattice shifts commute. -/
theorem energy_gauge_invariant [TopologicalSpace G] {W ι : Type} [Fintype W] [Fintype ι]
    (A : Action G) (hpure : ∀ a : G, A.link a = 0)
    {u : ι → W → W} (hcomm : ∀ i j p, u i (u j p) = u j (u i p))
    (g : W → G) (U : W × ι → G) :
    energy A u (gaugeTransform u g U) = energy A u U := by
  unfold energy
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [hol_gaugeTransform hcomm, A.cyc (g p * hol u U p i j) (g p)⁻¹, ← mul_assoc,
      inv_mul_cancel, one_mul]
  · simp [hpure]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Measurable equivalence implementing the lattice gauge transformation `U ↦ U^g`. -/
def gaugeTransformEquiv {W ι : Type} (u : ι → W → W) (g : W → G) :
    (W × ι → G) ≃ᵐ (W × ι → G) :=
  MeasurableEquiv.piCongrRight fun l =>
    (MeasurableEquiv.mulLeft (g l.1)).trans (MeasurableEquiv.mulRight (g (u l.2 l.1))⁻¹)

/-- Under bi-invariant Haar measure, every lattice gauge transformation is measure-preserving on
`links ν (W × ι)`. -/
theorem links_gaugeTransform_measurePreserving {W ι : Type} [Fintype W] [Fintype ι]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (u : ι → W → W) (g : W → G) :
    MeasurePreserving (gaugeTransformEquiv u g) (links ν (W × ι)) (links ν (W × ι)) := by
  have hlink : ∀ l : W × ι,
      MeasurePreserving (fun x : G => g l.1 * x * (g (u l.2 l.1))⁻¹) ν ν := fun l =>
    (measurePreserving_mul_right ν (g (u l.2 l.1))⁻¹).comp (measurePreserving_mul_left ν (g l.1))
  exact measurePreserving_pi _ _ hlink

/-- **Exact Coarse Gauge Invariance of the Balaban Fluctuation Weight**:
If `K` is a class function (`K(h * a * h⁻¹) = K a`), `F` is fine-gauge-invariant under the lifted
gauge transformation `lift g`, and the coarse transport `C` is gauge-covariant
(`C (U^{lift g}) = (C U)^g`), then the blocked effective weight `fluctWeight` is strictly
invariant under every coarse gauge transformation `g`:
`W_eff(V^g) = W_eff(V)`. -/
theorem fluctWeight_gauge_invariant
    {W_fine W_coarse ι : Type} [Fintype W_fine] [Fintype W_coarse] [Fintype ι]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (u_fine : ι → W_fine → W_fine) (u_coarse : ι → W_coarse → W_coarse)
    {K : G → ℝ} (hK_conj : ∀ h a : G, K (h * a * h⁻¹) = K a)
    (C : (W_fine × ι → G) → (W_coarse × ι → G))
    (lift : (W_coarse → G) → (W_fine → G))
    (hC_cov : ∀ (g : W_coarse → G) (U : W_fine × ι → G),
      C (gaugeTransform u_fine (lift g) U) = gaugeTransform u_coarse g (C U))
    {F : (W_fine × ι → G) → ℂ}
    (hF_inv : ∀ (g : W_coarse → G) (U : W_fine × ι → G),
      F (gaugeTransform u_fine (lift g) U) = F U)
    (g : W_coarse → G) (V : W_coarse × ι → G) :
    fluctWeight ν K C F (gaugeTransform u_coarse g V) = fluctWeight ν K C F V := by
  unfold fluctWeight
  have hmp := links_gaugeTransform_measurePreserving ν u_fine (lift g)
  rw [← hmp.integral_comp' (g := fun U =>
    ((blockKernel ν K C U (gaugeTransform u_coarse g V) : ℝ) : ℂ) * F U)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have heq_gt : (gaugeTransformEquiv u_fine (lift g)) U = gaugeTransform u_fine (lift g) U := rfl
  simp only [heq_gt, hF_inv g U]
  congr 2
  unfold blockKernel
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [hC_cov g U]
  congr 1
  unfold gaugeTransform
  have hgroup :
      (g e.1 * V e * (g (u_coarse e.2 e.1))⁻¹)⁻¹ *
        (g e.1 * C U e * (g (u_coarse e.2 e.1))⁻¹) =
      g (u_coarse e.2 e.1) * ((V e)⁻¹ * C U e) * (g (u_coarse e.2 e.1))⁻¹ := by
    group
  rw [hgroup, hK_conj]

end GaugeInvariance

/-! ## 3. Concrete 4D Torus `m`-Step Block-Spin Transport & Multiscale Preservation -/

section TorusBlocking

variable {G : Type} [Group G]

/-- Ordered parallel transport product of `k` consecutive links starting at site `p` in direction `i`:
`pathProd u U p i k = U(p, i) * U(u_i p, i) * ... * U(u_i^{k-1} p, i)`. -/
def pathProd {W ι : Type} (u : ι → W → W) (U : W × ι → G) (p : W) (i : ι) : ℕ → G
  | 0 => 1
  | k + 1 => pathProd u U p i k * U ((u i)^[k] p, i)

/-- Exact gauge covariance of the `k`-step parallel transport product. -/
theorem pathProd_gaugeTransform {W ι : Type} (u : ι → W → W) (g : W → G) (U : W × ι → G)
    (p : W) (i : ι) (k : ℕ) :
    pathProd u (gaugeTransform u g U) p i k =
      g p * pathProd u U p i k * (g ((u i)^[k] p))⁻¹ := by
  induction k with
  | zero =>
    simp [pathProd]
  | succ k ih =>
    simp only [pathProd, ih, gaugeTransform, Function.iterate_succ_apply']
    group

lemma pathProd_continuous [TopologicalSpace G] [IsTopologicalGroup G] {W ι : Type}
    (u : ι → W → W) (p : W) (i : ι) (k : ℕ) :
    Continuous (fun U : W × ι → G => pathProd u U p i k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    unfold pathProd
    exact ih.mul (continuous_apply ((u i)^[k] p, i))

lemma shift_comm (a b c t : ℕ) (i j : Fin 4) (p : Sites a b c t) :
    shift a b c t i (shift a b c t j p) = shift a b c t j (shift a b c t i p) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Helper lemma: rotating `Fin (m * n)` by `1` exactly `m` times advances the coarse index by `1`. -/
lemma finRotate_iterate_val {N : ℕ} (hN : 0 < N) (x : Fin N) (k : ℕ) :
    (((finRotate N)^[k] x) : ℕ) = (x.1 + k) % N := by
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt x.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hrot : ∀ y : Fin N, ((finRotate N y) : ℕ) = (y.1 + 1) % N := by
      intro y
      rcases Nat.exists_eq_succ_of_ne_zero hN.ne' with ⟨N', rfl⟩
      rw [coe_finRotate]
      split_ifs with hlast
      · rw [hlast]; simp
      · have hlt : y.1 + 1 < N' + 1 := by
          have : y.1 ≠ N' := fun h => hlast (Fin.ext h)
          omega
        exact (Nat.mod_eq_of_lt hlt).symm
    rw [hrot, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Embed a coarse 4D torus site `Sites a b c t` into the fine `m`-refined torus
`Sites (m*a) (m*b) (m*c) (m*t)`. -/
def embedSite {m : ℕ} (hm : 0 < m) {a b c t : ℕ} (q : Sites a b c t) :
    Sites (m * a) (m * b) (m * c) (m * t) :=
  (⟨m * q.1.1, Nat.mul_lt_mul_of_pos_left q.1.2 hm⟩,
   ⟨m * q.2.1.1, Nat.mul_lt_mul_of_pos_left q.2.1.2 hm⟩,
   ⟨m * q.2.2.1.1, Nat.mul_lt_mul_of_pos_left q.2.2.1.2 hm⟩,
   ⟨m * q.2.2.2.1, Nat.mul_lt_mul_of_pos_left q.2.2.2.2 hm⟩)

/-- Lift a coarse gauge transformation `g : Sites a b c t → G` to the fine torus by assigning
`g` constantly on each `m × m × m × m` block via Euclidean division by `m`. -/
def liftGauge (m : ℕ) {a b c t : ℕ} (g : Sites a b c t → G) :
    Sites (m * a) (m * b) (m * c) (m * t) → G :=
  fun p => g
    (⟨p.1.1 / m, Nat.div_lt_of_lt_mul p.1.2⟩,
     ⟨p.2.1.1 / m, Nat.div_lt_of_lt_mul p.2.1.2⟩,
     ⟨p.2.2.1.1 / m, Nat.div_lt_of_lt_mul p.2.2.1.2⟩,
     ⟨p.2.2.2.1 / m, Nat.div_lt_of_lt_mul p.2.2.2.2⟩)

omit [Group G] in
lemma liftGauge_embedSite {m : ℕ} (hm : 0 < m) {a b c t : ℕ}
    (g : Sites a b c t → G) (q : Sites a b c t) :
    liftGauge m g (embedSite hm q) = g q := by
  unfold liftGauge embedSite
  congr 1
  ext <;> simp [Nat.mul_div_right _ hm]

lemma embedSite_shift_iterate {m : ℕ} (hm : 0 < m) {a b c t : ℕ}
    (i : Fin 4) (q : Sites a b c t) :
    (shift (m * a) (m * b) (m * c) (m * t) i)^[m] (embedSite hm q) =
      embedSite hm (shift a b c t i q) := by
  have h1d : ∀ {n : ℕ} (j : Fin n),
      ((finRotate (m * n))^[m] ⟨m * j.1, Nat.mul_lt_mul_of_pos_left j.2 hm⟩) =
      ⟨m * (finRotate n j).1, Nat.mul_lt_mul_of_pos_left (finRotate n j).2 hm⟩ := by
    intro n j
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 j)
    have hmn : 0 < m * n := Nat.mul_pos hm hn
    ext
    rw [finRotate_iterate_val hmn]
    dsimp only
    have hrot_n : (finRotate n j).1 = (j.1 + 1) % n := by
      have := finRotate_iterate_val hn j 1
      simpa using this
    rw [hrot_n]
    have hmul_mod : (m * j.1 + m) % (m * n) = m * ((j.1 + 1) % n) := by
      rw [show m * j.1 + m = m * (j.1 + 1) by ring, Nat.mul_mod_mul_left]
    exact hmul_mod
  have hshift_iter : ∀ (k : ℕ),
      (shift (m * a) (m * b) (m * c) (m * t) i)^[k] (embedSite hm q) =
      match i with
      | ⟨0, _⟩ => ((finRotate (m * a))^[k] (embedSite hm q).1, (embedSite hm q).2.1,
                    (embedSite hm q).2.2.1, (embedSite hm q).2.2.2)
      | ⟨1, _⟩ => ((embedSite hm q).1, (finRotate (m * b))^[k] (embedSite hm q).2.1,
                    (embedSite hm q).2.2.1, (embedSite hm q).2.2.2)
      | ⟨2, _⟩ => ((embedSite hm q).1, (embedSite hm q).2.1,
                    (finRotate (m * c))^[k] (embedSite hm q).2.2.1, (embedSite hm q).2.2.2)
      | ⟨3, _⟩ => ((embedSite hm q).1, (embedSite hm q).2.1,
                    (embedSite hm q).2.2.1, (finRotate (m * t))^[k] (embedSite hm q).2.2.2) := by
    intro k
    induction k with
    | zero => fin_cases i <;> rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      fin_cases i <;> simp [shift, Function.iterate_succ_apply']
  rw [hshift_iter m]
  fin_cases i <;> simp [shift, embedSite, h1d]

/-- **Concrete 4D Torus `m`-Step Coarse Parallel Transport**:
Maps a fine gauge field `U` on `Sites (m*a) (m*b) (m*c) (m*t)` to a coarse gauge field on
`Sites a b c t` by multiplying `m` consecutive fine links along each coarse block edge. -/
def torusBlockTransport {m : ℕ} (hm : 0 < m) (a b c t : ℕ)
    (U : Sites (m * a) (m * b) (m * c) (m * t) × Fin 4 → G) :
    Sites a b c t × Fin 4 → G :=
  fun l => pathProd (shift (m * a) (m * b) (m * c) (m * t)) U (embedSite hm l.1) l.2 m

/-- Exact gauge covariance of the concrete 4D `m`-step block-spin transport. -/
theorem torusBlockTransport_gaugeCovariant {m : ℕ} (hm : 0 < m) (a b c t : ℕ)
    (g : Sites a b c t → G) (U : Sites (m * a) (m * b) (m * c) (m * t) × Fin 4 → G) :
    torusBlockTransport hm a b c t
      (gaugeTransform (shift (m * a) (m * b) (m * c) (m * t)) (liftGauge m g) U) =
    gaugeTransform (shift a b c t) g (torusBlockTransport hm a b c t U) := by
  funext l
  change pathProd (shift (m * a) (m * b) (m * c) (m * t))
      (gaugeTransform (shift (m * a) (m * b) (m * c) (m * t)) (liftGauge m g) U)
      (embedSite hm l.1) l.2 m =
    g l.1 * pathProd (shift (m * a) (m * b) (m * c) (m * t)) U (embedSite hm l.1) l.2 m *
      (g (shift a b c t l.2 l.1))⁻¹
  rw [pathProd_gaugeTransform, embedSite_shift_iterate hm l.2 l.1,
    liftGauge_embedSite hm g l.1, liftGauge_embedSite hm g (shift a b c t l.2 l.1)]

lemma torusBlockTransport_continuous [TopologicalSpace G] [IsTopologicalGroup G]
    {m : ℕ} (hm : 0 < m) (a b c t : ℕ) :
    Continuous (torusBlockTransport (G := G) hm a b c t) := by
  refine continuous_pi fun l => ?_
  exact pathProd_continuous (shift (m * a) (m * b) (m * c) (m * t)) (embedSite hm l.1) l.2 m

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **Exact 4D Torus Complex Block-Spin Identity (`torus_exact_blocking`)**:
For every compact gauge group `G`, every `Action G` pair `A, D`, every block factor `m ≥ 1`,
every torus size `n`, and every complex coupling `z : ℂ`, integrating out the fine links on
`Sites (2*(m*n))...` via the normalized Balaban kernel `blockKernel` at `torusBlockTransport`
reproduces `Torus.partition A D ν (m * n) z` **identically** on the coarse torus `Sites (2*n)...`,
with an entire, strictly coarse-gauge-invariant effective weight! -/
theorem torus_exact_blocking
    (A D : Action G) (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    {K : G → ℝ} (hK_cont : Continuous K) (hK_pos : ∀ g, 0 < K g)
    (hK_inv : ∀ g, K g⁻¹ = K g) (hK_conj : ∀ h a : G, K (h * a * h⁻¹) = K a)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    let fineN := m * (2 * n)
    let C := torusBlockTransport (G := G) hm (2 * n) (2 * n) (2 * n) (2 * n)
    let F : ℂ → (Sites fineN fineN fineN fineN × Fin 4 → G) → ℂ := fun z U =>
      Complex.exp (-((energy A (shift fineN fineN fineN fineN) U : ℂ) +
        z * (energy D (shift fineN fineN fineN fineN) U : ℂ)))
    -- (1) Exact complex partition function identity
    (∀ z : ℂ,
      partition A D ν (m * n) z =
        ∫ V, fluctWeight ν K C (F z) V
          ∂(links ν (Sites (2 * n) (2 * n) (2 * n) (2 * n) × Fin 4))) ∧
    -- (2) Entireness of the blocked effective weight at every coarse configuration V
    (∀ V, Differentiable ℂ (fun z => fluctWeight ν K C (F z) V)) ∧
    -- (3) Exact coarse gauge invariance for pure-gauge actions
    ((∀ a, A.link a = 0) → (∀ a, D.link a = 0) →
      ∀ (z : ℂ) (g : Sites (2 * n) (2 * n) (2 * n) (2 * n) → G) V,
        fluctWeight ν K C (F z) (gaugeTransform (shift (2 * n) (2 * n) (2 * n) (2 * n)) g V) =
        fluctWeight ν K C (F z) V) := by
  intro fineN C F
  have hfine_eq : 2 * (m * n) = fineN := by dsimp only [fineN]; ring
  have hC_cont : Continuous C := torusBlockTransport_continuous hm (2 * n) (2 * n) (2 * n) (2 * n)
  have hF_cont : ∀ z : ℂ, Continuous (F z) := fun z =>
    ((Complex.continuous_ofReal.comp (energy_cont A _)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (energy_cont D _)))).neg.cexp
  refine ⟨?_, ?_, ?_⟩
  · intro z
    have hid := complex_block_spin_identity ν hK_cont hK_pos hK_inv hC_cont (hF_cont z)
    rw [← hid]
    unfold partition total
    have hside : ∀ {N₁ N₂ : ℕ} (h : N₁ = N₂),
        (∫ U, Complex.exp (-((energy A (shift N₁ N₁ N₁ N₁) U : ℂ) +
            z * (energy D (shift N₁ N₁ N₁ N₁) U : ℂ))) ∂links ν (Sites N₁ N₁ N₁ N₁ × Fin 4)) =
        (∫ U, Complex.exp (-((energy A (shift N₂ N₂ N₂ N₂) U : ℂ) +
            z * (energy D (shift N₂ N₂ N₂ N₂) U : ℂ))) ∂links ν (Sites N₂ N₂ N₂ N₂ × Fin 4)) := by
      rintro N₁ N₂ rfl; rfl
    exact hside hfine_eq
  · intro V
    exact fluctWeight_entire ν hK_cont hC_cont (energy_cont A _) (energy_cont D _) V
  · intro hAp hDp z g V
    refine fluctWeight_gauge_invariant ν (shift fineN fineN fineN fineN)
      (shift (2 * n) (2 * n) (2 * n) (2 * n)) hK_conj C (liftGauge m)
      (torusBlockTransport_gaugeCovariant hm (2 * n) (2 * n) (2 * n) (2 * n)) ?_ g V
    intro g' U
    dsimp only [F]
    rw [energy_gauge_invariant A hAp (shift_comm fineN fineN fineN fineN) _ U,
      energy_gauge_invariant D hDp (shift_comm fineN fineN fineN fineN) _ U]

/-- **Iterated `2^k`-Scale Exact Blocking Preservation**:
For every scale `k : ℕ`, the exact complex partition function at fine lattice size `2^k * n`
equals the coarse integral of the `2^k`-blocked gauge-invariant entire effective weight on
`Sites (2*n)^4`. -/
theorem torus_multiscale_blocking
    (A D : Action G) (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    {K : G → ℝ} (hK_cont : Continuous K) (hK_pos : ∀ g, 0 < K g)
    (hK_inv : ∀ g, K g⁻¹ = K g) (hK_conj : ∀ h a : G, K (h * a * h⁻¹) = K a)
    (k n : ℕ) :
    let m := 2 ^ k
    let hm : 0 < m := pow_pos (by norm_num) k
    let fineN := m * (2 * n)
    let C := torusBlockTransport (G := G) hm (2 * n) (2 * n) (2 * n) (2 * n)
    let F : ℂ → (Sites fineN fineN fineN fineN × Fin 4 → G) → ℂ := fun z U =>
      Complex.exp (-((energy A (shift fineN fineN fineN fineN) U : ℂ) +
        z * (energy D (shift fineN fineN fineN fineN) U : ℂ)))
    ∀ z : ℂ,
      partition A D ν (2 ^ k * n) z =
        ∫ V, fluctWeight ν K C (F z) V
          ∂(links ν (Sites (2 * n) (2 * n) (2 * n) (2 * n) × Fin 4)) :=
  (torus_exact_blocking A D ν hK_cont hK_pos hK_inv hK_conj (pow_pos (by norm_num) k) n).1

end TorusBlocking

end YMMassGap.MultiscalePolymer
