# PR Contract — `ym_mass_gap.rotation_shear` (Independent Attack Route 2: Quantum Rigidity & Flexibility)

- **Branch**: `neon/rotation-shear` (branched from `main` at `2ff9a74b2937d5c0d9568afd03dc26e5ec6252b1`)
- **Owned files (strict disjoint ownership — zero edits outside this scope)**:
  - `ym/lean/ym_mass_gap/rotation_shear.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/geometry.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/contraction.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/spectral_sum_rule.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/critical_window.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/two_mode_witness.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/falsification.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/statement_audit.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/audit.lean`
  - `ym/lean/ym_mass_gap/rotation_shear/PR_CONTRACT.md`
- **No shared files modified**: `checks/targets.tsv`, `lakefile.toml`, `readme.md`, `ym/readme.md`, `ym/lean/ym_mass_gap/final.lean`, and all existing modules are untouched.

## `checks/targets.tsv` Integration Entry (1 line, tab-separated)

```tsv
rotation-shear	ym_mass_gap.rotation_shear	ym/lean/ym_mass_gap/rotation_shear	here
```

---

## 1. Main Verified Signatures Wired to `Final`

### 1A. Rotation-Shear Contraction Engine → `Final.from_shear`
(`ym/lean/ym_mass_gap/rotation_shear/geometry.lean`, `contraction.lean`)

Exact constants (`ym/notes/rotation.md` §§2–5, eqs. (55)–(63)):
- `K_rot = 8^4 * (4 * π^2 / 3)`
- `lam_rot = (3 / (2 * π)) * √(13 / 2)`
- `contractionConst A O D = 16 * K_rot * min A (√(lam_rot * O * (3 * O + D)))`
- `dyadicScale ℓ j = 2 * ℓ * 8^j`

Verified geometric identities:
- `YMMassGap.RotationShear.K_rot_mul_leaf_lam`:
  `K_rot * 16 ^ 2 * lam_rot = 8 ^ 4 * Real.sqrt (13 / 2) * 16 ^ 2 * (2 * Real.pi)`
- `YMMassGap.RotationShear.sphere3_rotation_flux_integral`:
  `2 * Real.pi ^ 2 * (∫ t in (0 : ℝ)..1, Real.sqrt t) = 4 * Real.pi ^ 2 / 3`
- `YMMassGap.RotationShear.sphere3_angular_flux_weight`:
  exact Hopf `S³` mean weight `2π(3 O + D)` from `E|n₁² − n₂²| = E|2 n₁ n₂| = 1/π`, `E|n₁ n₃| = 1/(2π)`.
- `YMMassGap.RotationShear.polarization_frobenius_id` & `polarization_cost_bound`:
  for orthonormal `p, q ∈ ℝ⁴`, `∑_{i<k} (p_i q_k + p_k q_i)² = 1 − 2 ∑_i (p_i q_i)²` and
  `∑_{i<k} |p_i q_k + p_k q_i| + (1/2) ∑_i |p_i q_i| ≤ √(13/2)`.
- `YMMassGap.RotationShear.cell_bracketing_clearance`:
  1D cell-bracketing shift `s` giving clearance `≥ 1/4` from every seam `s + k` (`k ∈ ℤ`), exceeding every depth-`j` subtree radius `< 1/7` by `3/28`.

Wired continuum mass-gap theorems (calling `YMMassGap.Final.from_shear` directly):
```lean
theorem YMMassGap.RotationShear.mass_gap_of_rotation_shear_contraction
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (S : RotationShearSystem Q)
    (hb : contractionConst S.A S.O S.D < 1) :
    (∃ᶠ j : ℕ in atTop, ∃ m : ℝ, Final.AtMass Q m ∧ S.F.s₀ / 2 ^ j / 2 ≤ m) ∧
    (∃! m : ℝ, Final.AtMass Q m)

theorem YMMassGap.RotationShear.mass_gap_of_rotation_pair_trigger
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (S : RotationShearSystem Q)
    (hpair : S.O * (3 * S.O + S.D) < 1 / (lam_rot * (16 * K_rot) ^ 2)) :
    (∃ᶠ j : ℕ in atTop, ∃ m : ℝ, Final.AtMass Q m ∧ S.F.s₀ / 2 ^ j / 2 ≤ m) ∧
    (∃! m : ℝ, Final.AtMass Q m)

theorem YMMassGap.RotationShear.rotation_shear_lower_bounds_of_gapless
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (S : RotationShearSystem Q) (hgapless : ¬ Q.Massive) :
    1 ≤ contractionConst S.A S.O S.D ∧
    1 / (16 * K_rot) ≤ S.A ∧
    1 / (lam_rot * (16 * K_rot) ^ 2) ≤ S.O * (3 * S.O + S.D)
```

### 1B. 4D Källén–Lehmann Stress-Tensor Spectral Sum Rules
(`ym/lean/ym_mass_gap/rotation_shear/spectral_sum_rule.lean`)

Exact Ward-conserved decomposition `klKernel ρ₂ ρ₀ q = ρ₂ * spin2Tensor q + ρ₀ * spin0Tensor q`:
```lean
theorem YMMassGap.RotationShear.klKernel_ward (ρ₂ ρ₀ : ℝ) (q : X) (ν ρ σ : Index) :
    ∑ μ : Index, sign μ * q μ * klKernel ρ₂ ρ₀ q μ ν ρ σ = 0

theorem YMMassGap.RotationShear.klKernel_double_trace (ρ₂ ρ₀ : ℝ) (q : X) :
    doubleTrace (klKernel ρ₂ ρ₀ q) = 9 * (mink q q) ^ 2 * ρ₀

theorem YMMassGap.RotationShear.klKernel_axis_channel_identity (ρ₂ ρ₀ E p : ℝ) :
    9 * (E ^ 2 - p ^ 2) ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 0 1 0 1 =
      12 * (E ^ 2 - p ^ 2) * p ^ 2 * klKernel ρ₂ ρ₀ (axisMom E p) 1 2 1 2 +
      E ^ 2 * p ^ 2 * doubleTrace (klKernel ρ₂ ρ₀ (axisMom E p))

theorem YMMassGap.RotationShear.klKernel_axis_traceless_collapse (ρ₂ E p : ℝ) :
    3 * (E ^ 2 - p ^ 2) * klKernel ρ₂ 0 (axisMom E p) 0 1 0 1 =
      4 * p ^ 2 * klKernel ρ₂ 0 (axisMom E p) 1 2 1 2

theorem YMMassGap.RotationShear.theory_stress_not_traceless
    {g : Gauge} {R : Reference g} (Q : Theory R) :
    (¬ ∀ (P : Gromov.Physics.YangMills.YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x,
        ∑ i : Index, sign i * (Q.stress.B i i).val (g.jet P x) = 0) ∧
    (∃ f h : Test, Q.stress.connected f h ≠ 0)
```
Plus integrated spectral measure sum rule `integrated_kl_channel_sum_rule` and `spin0_pos_of_nonzero_trace_integral` (nonzero trace correlator forces `0 < M.μ₀ (Ioi 0)`).

### 1C. Critical Spacing Window → `Final.from_flexibility` & `Final.from_returns`
(`ym/lean/ym_mass_gap/rotation_shear/critical_window.lean`, `two_mode_witness.lean`)

Respects every obstruction in `ym/lean/ym_mass_gap/vacuum/assembly/spacing.lean` and proves the sharp converse and non-circular dynamical discharges across the exact critical window `h_n ~ κ_n⁻¹` to `κ_n^(-1/2)`:
```lean
theorem YMMassGap.RotationShear.SemigroupPrediction.gap_upper_quadratic
    {S : Spectrum} {t h : ℝ} (P : SemigroupPrediction S t)
    (ht : S.cut < t) (hh : 0 < h) :
    S.M t - P.toPrediction.rate h ≤
      (h ^ 2 / 3) * (third S t / S.D t) + (h ^ 3 / 2) * (fourth S t / S.D t)

theorem YMMassGap.RotationShear.predictionTest_of_semigroup_critical_window
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Sector H} (F : Vacuum.Family S) (p : SemigroupPredictions F)
    {spacing : ℕ → ℝ} {δ α : ℝ}
    (_hδ_nn : 0 ≤ δ) (_hα_nn : 0 ≤ α)
    (hk : Tendsto F.κ atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < spacing n ∧ δ ≤ F.κ n / 2)
    (hquad : Tendsto (fun n => F.κ n * spacing n ^ 2) atTop (𝓝 α))
    (hband : ∀ x, ∀ _ : x ∈ F.probes, ∀ h : S.center x ≠ 0,
      δ < (detector S h).edge - (α / 6) * (detector S h).edge ^ 2) :
    F.PredictionTest p.toPredictions spacing δ

theorem YMMassGap.RotationShear.intermediate_window_separates_semigroup_from_adversarial
    ... :
    (∀ δ_adv : ℝ, ¬ F.PredictionTest (adversarialPredictions F) spacing δ_adv) ∧
    F.PredictionTest p.toPredictions spacing δ'

theorem YMMassGap.RotationShear.mass_gap_of_dynamical_surplus_semigroup_window
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (p : SemigroupPredictions F)
    {spacing : ℕ → ℝ} {δ α C_dyn : ℝ} ... :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m

theorem YMMassGap.RotationShear.mass_gap_of_dynamical_surplus_linear_window
    {g : Gauge} {R : Reference g} (Q : Theory R)
    (F : Vacuum.Family Q.sector) (p : F.Predictions)
    {spacing : ℕ → ℝ} {δ c C_dyn : ℝ} ... :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m

theorem YMMassGap.RotationShear.mass_gap_of_nonmeagre_dynamical_surplus
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {E : Type*} [TopologicalSpace E]
    {A : E → Q.H} (hc : Continuous A) (ht : LocallyTotal A)
    {K : E → ℝ → ℕ → ℝ} {U : Set E} (hu : ¬ IsMeagre U)
    (hm : ∀ u ∈ U, ∀ t > 0,
      SelfRotor.Matches (K u t) (SelfRotor.diag Q.sector (Q.sector.center (A u)) t))
    (hsurp : ∀ u ∈ U, ∃ h : Q.sector.center (A u) ≠ 0,
      ∃ Ex : Experiment (detector Q.sector h), ∃ δ_u > 0,
        ∀ r < δ_u, ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop,
          (r - Ex.κ n / 2) * (Ex.cutoff n).M t ≤ Ex.split.bend n t + Ex.split.vacuum n t) :
    ∃! m : ℝ, Final.AtMass Q m
```
Nonvacuity & slope separation witness on the exact same 2-mode spectrum (`two_mode_witness.lean`):
- `twoModeSemigroupPrediction E₁ E₂ h1 h12 t` constructs an explicit 3D Hilbert `SemigroupPrediction` on `twoModeSpectrum E₁ E₂`.
- `twoMode_semigroup_vs_adversarial_slope` proves `(M − rate_semi h) / h → 0` while `(M − rate_adv h) / h → (second/D − M²)/2 > 0`.

---

## 2. Proven Falsification-First Counterexamples (`falsification.lean`)

### (a) Free Massless Maxwell (`U(1)`, traceless `T^μ_μ = 0`)
1. **Trace anomaly failure (`maxwell_traceless_fails_traceLaw`)**: any stress tensor matching `belinfantePlusTrace g 0` has identically zero quantum trace `T.trace f v = 0` and satisfies `¬ T.TraceLaw` (via `Stress.traceless_impossible`). In the Källén–Lehmann kernel, `ρ₀ = 0` collapses `3 s Π_{01,01} = 4 p² Π_{12,12}`.
2. **Rotation-shear floor (`maxwell_shear_floor_escapes_smallMean`, `maxwell_escapes_rotation_shear_contraction`)**: for `d_A ≥ 1` free photons (`shear.md §6`), `u(L) ≥ √(2 d_A / π⁴) > 1/10²⁵` for all `L > 0`, which rules out `u(L₀ 2^j) → 0`, rules out `Axis.SmallMean`, and forces `1 ≤ contractionConst S.A S.O S.D` (escaping `Final.from_shear`).
3. **Abelian bending collapse (`maxwell_abelian_WVal_zero`)**: collinear `U(1) ⊂ SU(2)` configurations have identically zero quartic valley potential `MatrixValley.WVal X = 0` (vs. `MatrixValley.gauss9_W = 18 > 0`).
4. **Gapless transverse dispersion (`maxwell_transverse_escapes_mass`)**: Abelian transverse plane waves obey `(1/2) ∑ (k_i e_j − k_j e_i)² = |k|²`, incompatible with any unscreened mass `M_eff > 0` as `k → 0⁺` (`Infrared.transverse_k_to_zero_incompatibility`).

### (b) Free Massless Scalar (`φ` in 4D)
1. **Conformal tracelessness (`free_scalar_improved_traceless`, `free_scalar_improved_trace_zero_on_shell`)**: the 4D Callan–Coleman–Jackiw improved stress tensor `Θ_{μν}` has exact trace `+φ □φ`, vanishing identically on-shell (`□φ = 0`).
2. **Conformal shear floor (`free_scalar_shear_floor_escapes_smallMean`)**: the scale-invariant scalar shear floor `u(L) ≥ √(1 / (6 π⁴)) > 1/10²⁵` defeats `Axis.SmallMean` and `contractionConst < 1`.
3. **Explicit gapless spectrum (`freeScalarSpectrum`, `freeScalarSpectrum_D`, `freeScalarSpectrum_escapes_flexibility_and_returns`, `gapless_probe_escapes_predictionTest`)**: `μ = volume|_{Ioi 0}` has `edge = 0`, `D(t) = 1/t`, fails `E.Survives δ` for all `δ > 0`, fails `SelfRotor.Drops K Δ` for all `Δ > 0`, and any `Vacuum.Family` containing a gapless probe (`edge = 0`) fails `F.PredictionTest p spacing δ` for every `p`, `spacing`, and `δ > 0`.

---

## 3. Exact Remaining Open Dynamical Inequalities on Continuum `T^E` Correlators

All structural, geometric, spectral, and critical-window reductions above are fully formalized with zero `sorry` and zero extra axioms. The remaining **open dynamical inputs** required to prove a continuum mass gap on a constructed 4D Yang–Mills `Theory R` are sharply isolated to either of the following two non-perturbative estimates:

1. **Rotation-Shear Contraction Input (`Final.from_shear`)**:
   Realize `S : RotationShearSystem Q` from the Euclidean stress-tensor `T^E` correlators of `Q` (with `SO(4)` binary-split bound `u(8 L) ≤ K_rot u(L)²`, scale-4 heat-padding monotonicity `u(L₂) ≤ (L₂/L₁)⁴ u(L₁)`, and `SelfRotor.Seen` identification of `F.K j`) and prove at **one** physical scale `ℓ > 0` either:
   - `A(ℓ) < 1 / (16 K_rot) = 3 / (2¹⁸ π²)`, or
   - `O(ℓ) (3 O(ℓ) + D(ℓ)) < 1 / (λ_rot (16 K_rot)²)`.

2. **Bending-vs-Vacuum Surplus Input (`Final.from_flexibility` / `Final.from_returns`)**:
   Realize cutoff `Vacuum.Experiment` decompositions (with 4-step physical `SemigroupPredictions F` if working up to `h_n = o(κ_n^(-1/2))` or `h_n ~ √(α/κ_n)`) and prove a non-circular cutoff surplus
   `E.split.bend n t + E.split.vacuum n t ≥ (C_dyn − κ_n / 2) · (E.cutoff n).M t`
   either:
   - uniformly with `δ + (α/6) · (third / N) < C_dyn` on a total family `F` in the critical window `κ_n h_n² → α` (`mass_gap_of_dynamical_surplus_semigroup_window`), or
   - with probe-dependent `δ_u > 0` on a nonmeagre subset `U` of a continuous locally-total family `A : E → Q.H` (`mass_gap_of_nonmeagre_dynamical_surplus`).

---

## 4. Verification Summary

- Command: `./checks/run.sh ym_mass_gap.rotation_shear ym/lean/ym_mass_gap/rotation_shear here` — **exited 0**
- Build: `lake build +ym_mass_gap.rotation_shear` succeeded cleanly (0 errors, 0 warnings in all new files)
- `statement_audit.lean` & `audit.lean`: passed with `-DwarningAsError=true`
- Checked theorem roots: **58** (`Uses axioms: propext, Classical.choice, Quot.sound`)
- Forbidden-token scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `set_option linter.`): **0 matches**
- Paranoid kernel replay (`lake check --from-export ... --paranoid`, 52,586 exported declarations):
  - **Lean paranoid kernel**: accepted
  - **con-leche kernel**: accepted 52,586 declarations (`--verified`)
  - **con-ron kernel**: accepted 52,586 declarations (`--verified`)
  - **Lean default kernel**: accepted
