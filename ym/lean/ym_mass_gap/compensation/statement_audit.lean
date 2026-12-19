import ym_mass_gap.compensation

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped RealInnerProductSpace
open YMMassGap.Compensation

/-! The definitions are unfolded so that no statement hides an assumption. -/

/-! ## Operators -/

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- A branch is a unit eigenvector of every member of the family. Nothing else.
example (A : ℝ → H →L[ℝ] H) (S : Branch A) :
    (∀ t, ‖S.vec t‖ = 1) ∧ ∀ t, A t (S.vec t) = S.level t • S.vec t := ⟨S.unit, S.eigen⟩

-- The level moves by the mean of the derivative of the operator.
example (A : ℝ → H →L[ℝ] H) (S : Branch A) {t : ℝ} {A' : H →L[ℝ] H} {v' : H}
    (sym : ∀ x y, ⟪A t x, y⟫ = ⟪x, A t y⟫) (hA : HasDerivAt A A' t)
    (hv : HasDerivAt S.vec v' t) :
    HasDerivAt S.level ⟪S.vec t, A' (S.vec t)⟫ t := S.hellmann_feynman sym hA hv

-- The gap is the electric part plus the magnetic part.
example (E B : H →L[ℝ] H) (S₀ S₁ : Branch fun lam : ℝ => E + lam • B) (lam : ℝ) :
    S₁.level lam - S₀.level lam =
      (⟪S₁.vec lam, E (S₁.vec lam)⟫ - ⟪S₀.vec lam, E (S₀.vec lam)⟫) +
        lam * (⟪S₁.vec lam, B (S₁.vec lam)⟫ - ⟪S₀.vec lam, B (S₀.vec lam)⟫) :=
  split S₀ S₁ lam

-- The gap moves by the difference of the magnetic means.
example (E B : H →L[ℝ] H) (S₀ S₁ : Branch fun lam : ℝ => E + lam • B) {lam : ℝ}
    {v₀ v₁ : H} (symE : ∀ x y, ⟪E x, y⟫ = ⟪x, E y⟫) (symB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (h₀ : HasDerivAt S₀.vec v₀ lam) (h₁ : HasDerivAt S₁.vec v₁ lam) :
    HasDerivAt (fun l => S₁.level l - S₀.level l)
      (⟪S₁.vec lam, B (S₁.vec lam)⟫ - ⟪S₀.vec lam, B (S₀.vec lam)⟫) lam :=
  gap_deriv S₀ S₁ symE symB h₀ h₁

-- Units of the Hamiltonian (s/2) E + (1/s) B. The slope of the mass in the
-- squared coupling is the electric part minus the magnetic part, divided by s.
example (E B : H →L[ℝ] H) (S₀ S₁ : Branch fun lam : ℝ => E + lam • B) {s : ℝ}
    {v₀ v₁ : H} (hs : s ≠ 0)
    (symE : ∀ x y, ⟪E x, y⟫ = ⟪x, E y⟫) (symB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (h₀ : HasDerivAt S₀.vec v₀ (2/s^2)) (h₁ : HasDerivAt S₁.vec v₁ (2/s^2)) :
    HasDerivAt (fun u : ℝ => u/2 * (S₁.level (2/u^2) - S₀.level (2/u^2)))
      ((s/2 * (⟪S₁.vec (2/s^2), E (S₁.vec (2/s^2))⟫ - ⟪S₀.vec (2/s^2), E (S₀.vec (2/s^2))⟫) -
        s/2 * (2/s^2 * (⟪S₁.vec (2/s^2), B (S₁.vec (2/s^2))⟫ -
          ⟪S₀.vec (2/s^2), B (S₀.vec (2/s^2))⟫))) / s) s :=
  mass_deriv S₀ S₁ hs symE symB h₀ h₁

-- The mass is the sum of the same two parts.
example (E B : H →L[ℝ] H) (S₀ S₁ : Branch fun lam : ℝ => E + lam • B) (s : ℝ) :
    s/2 * (S₁.level (2/s^2) - S₀.level (2/s^2)) =
      s/2 * (⟪S₁.vec (2/s^2), E (S₁.vec (2/s^2))⟫ - ⟪S₀.vec (2/s^2), E (S₀.vec (2/s^2))⟫) +
        s/2 * (2/s^2 * (⟪S₁.vec (2/s^2), B (S₁.vec (2/s^2))⟫ -
          ⟪S₀.vec (2/s^2), B (S₀.vec (2/s^2))⟫)) :=
  mass_split S₀ S₁ s

-- A crossing of two levels. The hypotheses of the theorems above can be met,
-- and the cancellation is complete at lam = 1.
example {e₀ e₁ : H} (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (orth : ⟪e₀, e₁⟫ = 0) :
    ∃ S₀ S₁ : Branch fun lam : ℝ =>
        (innerSL ℝ e₁).smulRight e₁ + lam • (innerSL ℝ e₀).smulRight e₀,
      (∀ lam, S₁.level lam - S₀.level lam = 1 - lam) ∧
      (∀ lam, HasDerivAt (fun l => S₁.level l - S₀.level l) (-1) lam) ∧
      (∀ lam, ⟪S₁.vec lam, ((innerSL ℝ e₁).smulRight e₁) (S₁.vec lam)⟫ -
        ⟪S₀.vec lam, ((innerSL ℝ e₁).smulRight e₁) (S₀.vec lam)⟫ = 1) ∧
      (∀ lam, lam * (⟪S₁.vec lam, ((innerSL ℝ e₀).smulRight e₀) (S₁.vec lam)⟫ -
        ⟪S₀.vec lam, ((innerSL ℝ e₀).smulRight e₀) (S₀.vec lam)⟫) = -lam) :=
  ⟨lower h₀ orth, upper h₁ orth, crossing_gap h₀ h₁ orth, crossing_slope h₀ h₁ orth,
    crossing_electric h₀ h₁ orth, crossing_magnetic h₀ h₁ orth⟩

end Operators

/-! ## Laws for the mass -/

-- From the fraction to the slope.
example {μ K U s μ' δ : ℝ} (split : μ = K + U) (slope : s * μ' = K - U) (hδ : 0 < δ)
    (keep : -U ≤ (1-δ) * K) : s * μ' ≤ (2-δ)/δ * μ :=
  rate_of_fraction split slope hδ keep

-- A fixed surviving fraction gives a power law.
example {μ μ' K U : ℝ → ℝ} {s₁ s₀ δ : ℝ} (hδ : 0 < δ) (h1 : 0 < s₁) (h10 : s₁ ≤ s₀)
    (dμ : ∀ s ∈ Icc s₁ s₀, HasDerivAt μ (μ' s) s)
    (split : ∀ s ∈ Icc s₁ s₀, μ s = K s + U s)
    (slope : ∀ s ∈ Icc s₁ s₀, s * μ' s = K s - U s)
    (keep : ∀ s ∈ Icc s₁ s₀, -U s ≤ (1-δ) * K s) :
    μ s₀ * (s₁/s₀)^((2-δ)/δ) ≤ μ s₁ := fraction_bound hδ h1 h10 dμ split slope keep

-- The scaling fraction gives the scaling law.
example {μ μ' K U : ℝ → ℝ} {s₁ s₀ b₀ : ℝ} (hb : 0 < b₀) (h1 : 0 < s₁) (h10 : s₁ ≤ s₀)
    (dμ : ∀ s ∈ Icc s₁ s₀, HasDerivAt μ (μ' s) s)
    (split : ∀ s ∈ Icc s₁ s₀, μ s = K s + U s)
    (slope : ∀ s ∈ Icc s₁ s₀, s * μ' s = K s - U s)
    (keep : ∀ s ∈ Icc s₁ s₀, -U s ≤ (1 - 4*b₀*s/(1+2*b₀*s)) * K s) :
    μ s₀ * Real.exp (-(1/(2*b₀) * (1/s₁ - 1/s₀))) ≤ μ s₁ :=
  scaling_bound hb h1 h10 dμ split slope keep

-- The scaling law has exactly that fraction and meets the bound with equality.
example {μ K U b₀ s : ℝ} (hb : 0 < b₀) (hs : 0 < s) (split : μ = K + U)
    (slope : s * (μ / (2*b₀*s^2)) = K - U) :
    μ = 4*b₀*s/(1+2*b₀*s) * K ∧ -U = (1 - 4*b₀*s/(1+2*b₀*s)) * K :=
  scaling_parts hb hs split slope

example (A : ℝ) {b₀ s : ℝ} (hb : b₀ ≠ 0) (hs : s ≠ 0) :
    HasDerivAt (fun s => A * Real.exp (-(2*b₀*s)⁻¹))
      (A * Real.exp (-(2*b₀*s)⁻¹) / (2*b₀*s^2)) s := scalingLaw_deriv A hb hs

example (A : ℝ) {b₀ s₁ s₀ : ℝ} (hb : b₀ ≠ 0) (h1 : s₁ ≠ 0) (h0 : s₀ ≠ 0) :
    A * Real.exp (-(2*b₀*s₀)⁻¹) * Real.exp (-(1/(2*b₀) * (1/s₁ - 1/s₀))) =
      A * Real.exp (-(2*b₀*s₁)⁻¹) := scalingLaw_exact A hb h1 h0

-- A gap that closes at a positive coupling defeats every fixed fraction.
example {μ μ' K U : ℝ → ℝ} {c s₀ δ : ℝ} (hc : 0 < c) (hcs : c < s₀) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (dμ : ∀ s ∈ Ioc c s₀, HasDerivAt μ (μ' s) s)
    (split : ∀ s ∈ Ioc c s₀, μ s = K s + U s)
    (slope : ∀ s ∈ Ioc c s₀, s * μ' s = K s - U s)
    (pos : 0 < μ s₀) (closes : Tendsto μ (𝓝[>] c) (𝓝 0)) :
    ∃ s ∈ Ioc c s₀, (1-δ) * K s < -U s := closing hc hcs hδ hδ1 dμ split slope pos closes

-- The consequence of a bound on the stretching: f' ≥ -c f with c = Γ'.
example {f f' Γ c : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (df : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (dΓ : ∀ t ∈ Icc a b, HasDerivAt Γ (c t) t)
    (rate : ∀ t ∈ Icc a b, -(c t * f t) ≤ f' t) :
    f a * Real.exp (-(Γ b - Γ a)) ≤ f b := lower_flow hab df dΓ rate

-- Power laws, and the Ising law with its exact gap as a hypothesis.
example {μ K U s q : ℝ} (hs : s ≠ 0) (split : μ = K + U)
    (slope : s * (q * μ / s) = K - U) : K = (1+q)/2 * μ ∧ U = (1-q)/2 * μ :=
  power_parts hs split slope

example {f f' K U lam : ℝ} (hf : f = 2*(1-lam)) (hf' : f' = -2) (split : f = K + U)
    (slope : U = lam * f') : K = 2 ∧ U = -2*lam ∧ f = (1-lam) * K :=
  ising_parts hf hf' split slope
