import ym_mass_gap.nonabelian_rigidity

noncomputable section
set_option autoImplicit false
open Filter Topology MeasureTheory YMMassGap YMMassGap.NonabelianRigidity
open scoped BigOperators RealInnerProductSpace

section Pillar1_IRCFT

example {z : ℝ} (hz : 0 < z) : ShellFisher.VShell z < 6 :=
  ShellFisher.VShell_lt_six hz

example {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    ∃ ε > 0, ∀ t ∈ Set.Icc T₁ T₂,
      0 < IRCFTObstruction.swA ε t ∧
      IRCFTObstruction.swL ε t < 0 ∧
      IRCFTObstruction.swVm6 ε t < 0 :=
  IRCFTObstruction.seiberg_witten_finite_time_trap hT₁ hT

example {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    (∀ c < IRCFTObstruction.swA ε T, ∃ t > T, c < IRCFTObstruction.swL ε t) ∧
    (∀ c < IRCFTObstruction.swXbar ε T, ∃ t > T, c < IRCFTObstruction.swVm6 ε t) :=
  IRCFTObstruction.seiberg_witten_L_spike hε hT

end Pillar1_IRCFT

section Pillar2_SU2SpectralGap

example {κ varH meanH : ℝ} (hκ : 0 ≤ κ)
    (hpoin : SU2SpectralGap.su2GapLower κ * varH ≤ 1 - varH - meanH ^ 2) :
    Real.sqrt (varH / SU2SpectralGap.su2GapLower κ) ≤ 1 / (2 * Real.sqrt 3) ∧
    Real.sqrt (varH / SU2SpectralGap.su2GapLower κ) ≤
      4 / Real.sqrt ((7 + 3 * κ) * (11 + 3 * κ)) :=
  SU2SpectralGap.su2_interaction_ratio_le hκ hpoin

example {κ : ℝ} (hκ : 0 ≤ κ) :
    2 - κ < SU2SpectralGap.su2GapLower κ ∧
    (2 ≤ κ → 2 - κ ≤ 0 ∧ 3 < SU2SpectralGap.su2GapLower κ) :=
  SU2SpectralGap.su2_beats_bakry_emery hκ

end Pillar2_SU2SpectralGap

section Pillar3_Wilson4D_And_RG

example (a b c : SU2) {ξ η : Fin 4 → ℝ} (hξ : euclidSq ξ ≤ 1) (hη : euclidSq η ≤ 1) :
    |SU2.qmul (SU2.qmul a.1 ξ) (SU2.qmul b.1 (SU2.qmul η c.1)) 0| ≤ 1 :=
  su2_plaquette_mixed_hessian_le a b c hξ hη

example {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : GlauberL2System E H) {γ : ℝ} (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1)
    (hC_row : ∀ e, ∑ d : E, S.C e d ≤ γ) (x : H) :
    S.var x ≤ (1 / (S.ρ * (1 - γ))) * ∑ e : E, (S.gNorm e x) ^ 2 :=
  S.glauber_poincare_uniform hγ_nn hγ_lt hC_row x

example {L T : ℕ} [NeZero L] [NeZero T]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.sqrt 3 / 9)
    (S : GlauberL2System (Link4 L T) H) (hρ : S.ρ = 3)
    (hC : ∀ e f, S.C e f = wilson4DMatrix (su2Coeff β / 4) e f) (x : H) :
    S.var x ≤ (1 / (3 * (1 - 3 * Real.sqrt 3 * β))) * ∑ e : Link4 L T, (S.gNorm e x) ^ 2 :=
  wilson4D_su2_poincare_uniform hβ0 hβ1 S hρ hC x

example {β : ℝ} (hβ : Feedback.Good β) :
    Feedback.rate β < su2Rate4D β :=
  su2Rate4D_gt_feedback_rate hβ

example :
    (1 / 72 : ℝ) < 1 / 18 ∧
    (1 / 18 : ℝ) < Real.sqrt 2 / 18 ∧
    Real.sqrt 2 / 18 < 1 / 12 ∧
    (1 / 12 : ℝ) < 19 / 100 ∧
    (19 / 100 : ℝ) < Real.sqrt 3 / 9 ∧
    Real.sqrt 3 / 9 < 247 / 1000 ∧
    (247 / 1000 : ℝ) < Real.sqrt 3 / 7 ∧
    Real.sqrt 3 / 7 < Real.sqrt 3 / 6 ∧
    Real.sqrt 3 / 6 < Real.sqrt 3 / 4 ∧
    (Real.sqrt 3 / 9) / (Real.sqrt 2 / 18) = Real.sqrt 6 ∧
    (Real.sqrt 3 / 9) / (1 / 18 : ℝ) = 2 * Real.sqrt 3 ∧
    (Real.sqrt 3 / 9) / (1 / 12 : ℝ) = 4 * Real.sqrt 3 / 3 :=
  su2_threshold_hierarchy

example {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a : ℕ → ℝ}
    (hScale : Survival.Scaling S D a)
    {r : ℕ → ℕ} {β_eff : ℕ → ℝ} {β_target ℓ_star : ℝ}
    (hβt_pos : 0 < β_target) (hβt_lt : β_target < Real.sqrt 3 / 9)
    (hℓ_pos : 0 < ℓ_star)
    (hβ_pos : ∀ k, 0 < β_eff k) (hβ_le : ∀ k, β_eff k ≤ β_target)
    (hPhysScale : ∀ k, ((2 : ℝ) ^ (r k)) * a k ≤ ℓ_star)
    (hBlockedGap : ∀ k, ∀ x : OSHilbert (D k), ⟪x, osVac (D k)⟫ = 0 →
      ⟪x, (osTransfer (D k))^[2 ^ (r k)] x⟫ ≤
        Real.exp (-(su2Rate4D (β_eff k))) * ‖x‖ ^ 2) :
    0 < su2Rate4D β_target / ℓ_star ∧
    HasContinuousGap (osContSemigroup S) (osContVac S) (su2Rate4D β_target / ℓ_star) :=
  multiscale_rg_continuum_mass_gap hScale hβt_pos hβt_lt hℓ_pos hβ_pos hβ_le hPhysScale hBlockedGap

end Pillar3_Wilson4D_And_RG
