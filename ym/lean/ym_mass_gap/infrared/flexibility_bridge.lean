module

public import ym_mass_gap.final
public import ym_mass_gap.infrared.hessian_obstruction

/-!
# Bridge and Obstruction for `YMMassGap.Final.from_flexibility`

Connects the infrared vacuum decomposition `V_n(t) = V_n^{model}(t) + V_n^{rem}(t)`
directly to `YMMassGap.Final.from_flexibility` while keeping every assumption about the
actual ground state visible on the left:

1. **Positive bridge (`from_infrared_decomposition`)**:
   If for every centered probe in a total family `F`, the actual vacuum response
   `V_n(t) = (F.read x hx h).split.vacuum n t` splits as `model + rem` with an explicit
   lower bound `floor ≤ rem` and the signed combination
   `B_n(t) + model_n(t) + floor_n(t) + (κ_n/2 - δ) q_n(t, s_n) ≥ 0` holds frequently,
   then `Final.from_flexibility` yields `∃ m, AtMass Q m ∧ δ ≤ m`.
2. **Refinement obstruction (`positive_model_forces_diverging_negative_remainder`)**:
   If `κ_n → +∞`, then for ANY fixed physical time `t > 0` and ANY decomposition
   `V_n(t) = model_n + rem_n` with nonnegative model Hessian `model_n ≥ 0` (e.g. a
   convex Abelianized Greensite or fixed-`U` Cornwall quadratic form), the exact
   remainder MUST be divergently negative:
   `rem_n / κ_n < -M(t)/2 + ε` eventually (and `rem_n < -κ_n M(t) / 4` eventually).
   Hence NO positive-Hessian infrared model with an `o(κ_n)` remainder can close
   `Final.from_flexibility`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology
open YMMassGap.ContinuumTarget YMMassGap.Vacuum YMMassGap.Final

namespace YMMassGap.Infrared

variable {g : Gauge} {R : Reference g} (Q : Theory R)

/-- **Signed infrared bridge to `YMMassGap.Final.from_flexibility`:**
Every dynamical hypothesis on the actual ground state (`decomp`, `rem_bound`, and
`signed_test` for the SAME centered filtered probes used for bending) is explicitly
carried on the left. -/
theorem from_infrared_decomposition (F : Vacuum.Family Q.sector) (p : F.Predictions)
    {s : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (clock : ∀ᶠ n in atTop, 0 < s n ∧ δ ≤ F.κ n / 2)
    (model rem floor : ∀ x, ∀ _ : x ∈ F.probes, ∀ _ : Q.sector.center x ≠ 0, ℕ → ℝ → ℝ)
    (decomp : ∀ x hx h n t, 0 < t →
      (F.read x hx h).split.vacuum n t = model x hx h n t + rem x hx h n t)
    (rem_bound : ∀ x hx h n t, 0 < t → floor x hx h n t ≤ rem x hx h n t)
    (signed_test : ∀ x hx h, ∃ᶠ t : ℝ in atTop, ∃ ht : 0 < t, ∃ᶠ n in atTop,
      0 ≤ (F.read x hx h).split.bend n t + model x hx h n t + floor x hx h n t +
        (F.κ n / 2 - δ) * (p x hx h n t ht).rate (s n)) :
    ∃ m : ℝ, AtMass Q m ∧ δ ≤ m := by
  refine Final.from_flexibility Q F p (spacing := s) hδ ⟨clock, fun x hx h => ?_⟩
  refine (signed_test x hx h).mono ?_
  rintro t ⟨ht, hn⟩
  refine ⟨ht, hn.mono fun n hle => ?_⟩
  have hdec := decomp x hx h n t ht
  have hrb := rem_bound x hx h n t ht
  linarith

/-- **Refinement obstruction for positive-Hessian infrared models:**
Whenever the kinetic scale `F.κ n → +∞`, for EVERY probe `x ∈ F.probes` with nonzero
centered part and EVERY fixed physical time `t > 0`, if the actual vacuum response
decomposes as `V_n(t) = model n + rem n` with `0 ≤ model n`, then `rem n` MUST diverge
negatively at rate at least `-M(t)/2 · κ_n`:
- for every `ε > 0`, eventually `rem n / F.κ n < -(detector Q.sector h).M t / 2 + ε`;
- eventually `rem n < -(F.κ n * (detector Q.sector h).M t) / 4`. -/
theorem positive_model_forces_diverging_negative_remainder
    (F : Vacuum.Family Q.sector) (hk : Tendsto F.κ atTop atTop)
    {x : Q.H} (hx : x ∈ F.probes) (h : Q.sector.center x ≠ 0) {t : ℝ} (ht : 0 < t)
    {model rem : ℕ → ℝ}
    (hdecomp : ∀ n, (F.read x hx h).split.vacuum n t = model n + rem n)
    (hmodel : ∀ n, 0 ≤ model n) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, rem n / F.κ n < -(detector Q.sector h).M t / 2 + ε) ∧
    (∀ᶠ n in atTop, rem n < -(F.κ n * (detector Q.sector h).M t) / 4) := by
  have hcomp := F.compensation hk hx h ht
  have hMpos : 0 < (detector Q.sector h).M t := by
    have hlive := Vacuum.excited Q.sector h
    have hcut : (detector Q.sector h).cut < t := ht
    exact div_pos ((detector Q.sector h).moment_pos hlive hcut) ((detector Q.sector h).pos hcut)
  have hstep : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, rem n / F.κ n < -(detector Q.sector h).M t / 2 + ε := by
    intro ε hε
    have hlt := hcomp.eventually (gt_mem_nhds (show -(detector Q.sector h).M t / 2 <
        -(detector Q.sector h).M t / 2 + ε by linarith))
    filter_upwards [hlt, hk.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hκpos
    have hcut_n : ((F.read x hx h).cutoff n).cut < t :=
      ((F.read x hx h).refinement.cut n).trans_lt ht
    have hbend : 0 ≤ (F.read x hx h).split.bend n t :=
      (F.read x hx h).split.bend_nonneg n t hcut_n
    have hle : rem n ≤ (F.read x hx h).split.bend n t + (F.read x hx h).split.vacuum n t := by
      rw [hdecomp n]; linarith [hmodel n]
    have hdiv : rem n / F.κ n ≤
        ((F.read x hx h).split.bend n t + (F.read x hx h).split.vacuum n t) / F.κ n :=
      div_le_div_of_nonneg_right hle hκpos.le
    exact hdiv.trans_lt hn
  refine ⟨hstep, ?_⟩
  have hquarter := hstep ((detector Q.sector h).M t / 4) (by linarith)
  filter_upwards [hquarter, hk.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hκpos
  have hn' : rem n / F.κ n < -(detector Q.sector h).M t / 4 := by linarith
  rw [div_lt_iff₀ hκpos] at hn'
  linarith

end YMMassGap.Infrared
