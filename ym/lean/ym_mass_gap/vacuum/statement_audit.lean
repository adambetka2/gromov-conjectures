import ym_mass_gap.vacuum

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Vacuum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H) {x : H}

-- A chosen energy law or an assumed positive threshold would change the problem.
example (h : S.center x ≠ 0) :
    (detector S h).μ = (S.law (S.center x)).map (fun p => p 0) := rfl

example (h : S.center x ≠ 0) :
    ∀ᵐ e ∂(detector S h).μ, 0 < e := excited S h

example (h : S.center x ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    (detector S h).D t = (inner ℂ (S.center x) (S.T t (S.center x))).re :=
  correlation S h ht

example {P : Set H} (hd : Dense (Submodule.span ℂ P : Set H)) (δ : ℝ) :
    S.HasGap δ ↔ 0 < δ ∧ ∀ y ∈ P, ∀ hy : S.center y ≠ 0, δ ≤ (detector S hy).edge :=
  gap_iff S hd

variable {s : Bending.Spectrum} (E : Experiment s) (G : Geometry E) {t δ : ℝ}

-- Refinement occurs for each fixed time, before the large-time test.
example (live : s.Excited) :
    (∀ r : ℝ, r < δ → ∃ᶠ u in atTop, ∃ᶠ n in atTop,
      r * (E.cutoff n).M u ≤ E.split.bend n u + E.κ n/2 * (E.cutoff n).M u +
        E.split.vacuum n u) ↔ δ ≤ s.edge := E.survives_iff live

example (live : s.Excited) (ht : s.cut < t) :
    Tendsto (fun n => E.net n t / (E.cutoff n).M t) atTop
      (𝓝 (Response.second s t / s.N t)) := E.price_limit live ht

example (n : ℕ) (ht : s.cut < t) :
    8 * E.κ n / 9 * (E.cutoff n).M t + 22/15 * E.κ n ^ 2 * G.diagonal n t +
      E.split.vacuum n t ≤ E.net n t := G.lower n ht

example (n : ℕ) (ht : s.cut < t) :
    E.net n t = G.reduced n t + G.discarded n t := G.accounting n ht

example (ht : s.cut < t) (h : Tendsto (fun n => G.discarded n t) atTop atTop) :
    ∀ᶠ n in atTop, G.reduced n t < δ * (E.cutoff n).M t := G.obstruction ht h

example (F : Family S) :
    S.HasGap δ ↔ 0 < δ ∧ ∀ y, ∀ hy : y ∈ F.probes, ∀ h : S.center y ≠ 0,
      (F.read y hy h).Survives δ := F.gap_iff

example (F : Family S) (B : F.Blocks) (hd : 0 < δ)
    (test : ∀ y hy h, ∃ᶠ u in atTop, ∃ᶠ n in atTop,
      δ * ((F.read y hy h).cutoff n).M u ≤ (B y hy h).reduced n u) :
    S.HasGap δ := F.gauss_gap B hd test

example (F : Family S) (hk : Tendsto F.κ atTop atTop) (hx : x ∈ F.probes)
    (h : S.center x ≠ 0) (ht : 0 < t) :
    Tendsto (fun n => ((F.read x hx h).split.bend n t +
      (F.read x hx h).split.vacuum n t) / F.κ n) atTop
      (𝓝 (-(detector S h).M t / 2)) := F.compensation hk hx h ht

example (p : Prediction s t) (ht : s.cut < t) :
    Tendsto p.rate (𝓝[>] (0:ℝ)) (𝓝 (s.M t)) := p.slope ht

example (p : Prediction s t) (ht : s.cut < t) {h : ℝ} (hh : 0 < h) :
    Response.loss (p.U h) p.x (p.fit h) / h ≤ s.M t := p.rate_le ht hh

example (p : Prediction s t) {h : ℝ} (hh : 0 < h) (y : p.H) :
    p.rate h ≤ Response.loss (p.U h) p.x y / h := p.minimum hh y

example (F : Family S) (p : F.Predictions) {spacing : ℕ → ℝ}
    (test : F.PredictionTest p spacing δ) :
    F.Survives δ := F.of_prediction p test
