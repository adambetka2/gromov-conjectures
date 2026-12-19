module

public import ym_mass_gap.clay_track.group_curvature
public import ym_mass_gap.clay_track.polymer_cluster
public import ym_mass_gap.clay_track.general_group_rigidity
public import ym_mass_gap.clay_track.clay_master_bridge

/-!
# Universal Clay Track Package (`ym_mass_gap.clay_track`)

Advancing the **universal all-compact-simple-group finite-box / complex-analyticity track**
(`YMMassGap.Torus` → `YMMassGap.Final.Problem tables`) — applicable to EVERY compact simple
gauge group `g : ContinuumTarget.Gauge` (`SU(N), SO(N), Sp(N), G₂, F₄, E₆, E₇, E₈`, including
centerless groups `G₂, F₄, E₈`) without center symmetry or continuum 2-point obstructions:

1. **`group_curvature.lean`**: Universal `3 ≤ g.d`, exact Ricci curvature
   `Ric_G = (g.ca / 4) g_G > 0` (vs `0` for Abelian `U(1)`), Lichnerowicz gap floor,
   1-loop asymptotic freedom & curvature RG drift `-g.ca / 32 < 0`, exact elementary
   Bernoulli inequality `1/θ - cot θ > θ/3` on `(0, π)`, exact non-asymptotic `S³`
   heat-kernel monotone likelihood ratio & decimation disorder (`β_new < β - 1/4` vs
   `U(1)` fixed line), and exact 4-fold Hölder decimation inequality.
2. **`polymer_cluster.lean`**: Abstract Complex Polymer Gas Theorem (Complex Shearer /
   Lovász Local Lemma, uniform degree-`D` criterion `1 / (e (D + 1))`), plus optimized
   local-factor non-vanishing theorem upgrading `YMMassGap.Torus.zero_free_disc` from
   `|z| M ≤ 1 / 2^77` to **`|z| M ≤ 1 / 12000`** (`> 10^{19}×` wider disc) for EVERY
   compact gauge group `G`.
3. **`general_group_rigidity.lean`**: First universal strong-coupling finite-box rigidity
   (`defect ≤ 1 / 1000`, `strong_coupling_test_passes`, `strong_coupling_uniform_gap_all_groups`,
   `strong_coupling_rigid_start`), exact parametric differentiation of compact Haar log-partition
   functions, and the universal general-`G` ladder theorems (`general_group_no_soft`,
   `general_group_length_bound`, generalizing `su2_no_soft` to EVERY compact simple `G`).
4. **`clay_master_bridge.lean`**: Wires all three modules (including canonical `Torus.Lie.adjoint`)
   directly into `YMMassGap.Final.Problem tables` via Track A (`from_strip`), Track B
   (`from_paths`), and Track C (`clay_mass_of_general_ladder`).
-/
