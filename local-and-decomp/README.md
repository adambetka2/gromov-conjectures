# Local Isometric Embeddings, Flat Torus Perturbations, Sharp Conformal Openness, and Gromov 75 Decompositions

This directory adds the `LocalDecomp` Lean 4 library (`Gromov.LocalDecomp`, registered in [`../lakefile.toml`](../lakefile.toml)), building on `77-microflexibility` and `de-leo-openness` without modifying any existing modules. Write $s_n = n(n+1)/2$.

## Summary of Formalized Results

### 1. Regular Flat Germs & Local $C^\infty$ Isometric / Pseudo-Riemannian Embeddings (Gromov p. 47)

- **Regular flat germs avoiding $\{b(j^L f_0) = 0\}$**:
  - $n = 1$ in $\mathbb{R}^2 = \mathbb{R}^{s_1+1}$: [`Gromov.LocalDecomp.universalRegularFlatGerm_one`](Gromov/LocalDecomp/FlatGermOne.lean), [`Gromov.LocalDecomp.regularFlatGerm_one`](Gromov/LocalDecomp/FlatGermOne.lean).
  - $n = 2$ in $\mathbb{R}^4 = \mathbb{R}^{s_2+1}$: explicit order-5 multiplier [`hopfMultiplier24`](Gromov/LocalDecomp/Multiplier24.lean) in `ideal 2 4`, verified nonvanishing on a flat Hopf surface in $S^3 \subset \mathbb{R}^4$, proving [`universalRegularFlatGerm_two`](Gromov/LocalDecomp/FlatGermTwo.lean) and [`regularFlatGerm_two`](Gromov/LocalDecomp/FlatGermTwo.lean).
  - General $n$ at the free dimension $\mathbb{R}^{s_n + n}$: [`regularFlatGerm_free`](Gromov/LocalDecomp/FreeFlatGerm.lean).
- **Local $C^\infty$ Euclidean isometric embeddings** ([`LocalEmbed.lean`](Gromov/LocalDecomp/LocalEmbed.lean)):
  - [`local_isometric_embedding_of_flat_germ`](Gromov/LocalDecomp/LocalEmbed.lean): given any `RegularFlatGerm n q`, spectral diagonalization + parabolic rescaling + `de-leo-openness`'s `Localized.lean` embeds every smooth Riemannian metric germ (including degenerate, vanishing, or sign-changing curvature) locally and smoothly into $\mathbb{R}^q$.
  - Unconditional corollaries: [`local_isometric_embedding_one`](Gromov/LocalDecomp/LocalEmbed.lean) ($\mathbb{R}^2$), [`local_isometric_embedding_two`](Gromov/LocalDecomp/LocalEmbed.lean) ($\mathbb{R}^4 = \mathbb{R}^{s_2+1}$), and [`local_isometric_embedding_free`](Gromov/LocalDecomp/LocalEmbed.lean) ($\mathbb{R}^{s_n+n}$).
- **Pseudo-Riemannian embeddings & immersions** ([`GenLocalized.lean`](Gromov/LocalDecomp/GenLocalized.lean), [`PseudoEmbed.lean`](Gromov/LocalDecomp/PseudoEmbed.lean)):
  - [`no_euclidean_indefinite`](Gromov/LocalDecomp/PseudoEmbed.lean): exact obstruction against Euclidean embeddings when signature $(p, m)$ has $m > 0$.
  - [`local_pseudo_embedding_of_flat_germ`](Gromov/LocalDecomp/PseudoEmbed.lean): signature-sharp local $C^\infty$ embedding from any `RegularPseudoFlatGerm p m q_+ q_-` via the abstract Nash–Moser engine [`GenLocalized.lean`](Gromov/LocalDecomp/GenLocalized.lean).
  - [`spacetimeLocalEmbed`](Gromov/LocalDecomp/SpacetimeGerm/Machine.lean) applies the preceding theorem to the regular flat germ constructed by seven null bends. Every smooth Lorentzian four-metric germ of that signature admits a local smooth isometric embedding into $\mathbb R^{10,1}$. Run `sh tools/verify-spacetime-germ.sh` from the repository root.
  - [`local_pseudo_embedding_doubling`](Gromov/LocalDecomp/PseudoEmbed.lean) & [`global_pseudo_immersion_doubling`](Gromov/LocalDecomp/PseudoEmbed.lean): unconditional local embeddings and compact-manifold global immersions of arbitrary smooth symmetric 2-tensors (indefinite or degenerate) into $\mathbb{R}^{s_n+1, s_n+1}$ for all $n \ge 1$.

### 2. Gromov's $T^3 \subset \mathbb{R}^6 \subset \mathbb{R}^7$ Flat Torus Perturbation Problem (Gromov Item 4, p. 5)

- **Obstructions & 7-dimensional flat approximations** ([`TorusObstruct.lean`](Gromov/LocalDecomp/TorusObstruct.lean)):
  - [`clifford_obstructed`](Gromov/LocalDecomp/TorusObstruct.lean): for all $n \ge 2$ and $q \ge 2n$, the standard Clifford torus $T^n \subset \mathbb{R}^{2n} \subset \mathbb{R}^q$ admits nontrivial $2\pi$-periodic symmetric kernel elements of $L_f^*$.
  - [`clifford_cylinder_obstructed`](Gromov/LocalDecomp/TorusObstruct.lean): every cylindrical isometric bending $T^3 \subset \mathbb{R}^6 \to \mathbb{R}^7$ remains obstructed with a nontrivial periodic adjoint kernel.
  - [`clifford_approx_flat_embedding`](Gromov/LocalDecomp/TorusObstruct.lean): genuinely 7-dimensional global smooth flat embeddings $T^3 \to \mathbb{R}^7$ exist arbitrarily $C^\infty$-close to the Clifford torus.
- **Perturbation realization theorems** ([`TorusPerturb.lean`](Gromov/LocalDecomp/TorusPerturb.lean)):
  - [`torus_perturbation_of_regular`](Gromov/LocalDecomp/TorusPerturb.lean): any `RegularFlatTorusImmersion n q f₀` (including any `UniversalRegularFlatTorus`) satisfies [`TorusPerturbationProperty`](Gromov/LocalDecomp/Statement.lean) — every sufficiently $C^\infty$-small metric perturbation on $T^n$ is smoothly induced near $f_0$.
  - Unconditional realizations: [`torus_one_regular_and_perturb`](Gromov/LocalDecomp/TorusPerturb.lean) ($T^1 \to \mathbb{R}^2$), [`torus_two_hopf_regular_and_perturb`](Gromov/LocalDecomp/TorusPerturb.lean) (closed flat Hopf torus $T^2 \to S^3 \subset \mathbb{R}^4 = \mathbb{R}^{s_2+1}$ constructed via IVT), [`torus_three_free_perturb`](Gromov/LocalDecomp/TorusPerturb.lean) ($T^3 \to \mathbb{R}^{12}$), and [`torus_free_flat_perturb`](Gromov/LocalDecomp/TorusPerturb.lean) ($T^n \to \mathbb{R}^{2n^2}$ for all $n \ge 1$).

### 3. Sharp Conformal Threshold ($q \ge s_n$) & Gromov 75 Metric Decompositions (p. 68)

- **Sharp conformal inversion & local openness threshold (unconditional for all $n \ge 1$)** ([`ConfLower.lean`](Gromov/LocalDecomp/ConfLower.lean), [`ConfPlan.lean`](Gromov/LocalDecomp/ConfPlan.lean), [`ConfCov.lean`](Gromov/LocalDecomp/ConfCov.lean), [`ConfSeedAux.lean`](Gromov/LocalDecomp/ConfSeedAux.lean), [`ConfGraph.lean`](Gromov/LocalDecomp/ConfGraph.lean), [`ConfSeed.lean`](Gromov/LocalDecomp/ConfSeed.lean), [`ConfAlgebra.lean`](Gromov/LocalDecomp/ConfAlgebra.lean), [`ConfRule.lean`](Gromov/LocalDecomp/ConfRule.lean), [`ConfOpen.lean`](Gromov/LocalDecomp/ConfOpen.lean)):
  - [`conformal_sharp_domain`](Gromov/LocalDecomp/ConfOpen.lean): chartwise conformal right inverse exists iff $q \ge s_n$.
  - [`conformal_sharp_nonempty`](Gromov/LocalDecomp/ConfOpen.lean): nonempty `ConformalInfinitesimal` family on $\mathbb{R}^n$ exists iff $q \ge s_n$.
  - [`conformal_sharp_threshold`](Gromov/LocalDecomp/ConfOpen.lean): for all $1 \le n \le q$, `GenericConformalInversionAndOpenness n q ↔ slots n ≤ q` across every smooth $n$-manifold.
  - [`conformal_goodSet_of_two_mul_le`](Gromov/LocalDecomp/ConfOpen.lean): full Whitney `GoodSet` (open and dense in all smooth maps) with `ConformalInfinitesimal` and `ConformalLocallyOpen` whenever $q \ge \max(s_n, 2n)$ (including $q = s_n$ for all $n \ge 3$).
- **Gromov 75 weighted pullback decompositions $g = \sum \psi_\nu^2 f_\nu^*\delta$** ([`Decomp75.lean`](Gromov/LocalDecomp/Decomp75.lean)):
  - [`decomp75_of_flat_germ`](Gromov/LocalDecomp/Decomp75.lean): any `RegularFlatGerm n q` yields an $(n+1)$-term global decomposition in $\mathbb{R}^q$ via colored cover refinement and normalized squared weights $\tau_i = \rho_i / \sqrt{\sum_k \rho_k^2}$, giving unconditional corollaries [`decomp75_one`](Gromov/LocalDecomp/Decomp75.lean) (2 terms in $\mathbb{R}^2$), [`decomp75_two`](Gromov/LocalDecomp/Decomp75.lean) (3 terms in $\mathbb{R}^4$), [`decomp75_free`](Gromov/LocalDecomp/Decomp75.lean) ($n+1$ terms in $\mathbb{R}^{s_n+n}$), and conditional [`decomp75_of_sharp_flat_germ`](Gromov/LocalDecomp/Decomp75.lean) ($n+1$ terms in $\mathbb{R}^{s_n+1}$).
  - [`decomp75_conformal_open`](Gromov/LocalDecomp/Decomp75.lean) & [`decomp75_conformal_open_goodSet`](Gromov/LocalDecomp/Decomp75.lean): 1-term global decompositions in $\mathbb{R}^{s_n}$ on strong Whitney open cones around generic conformal pullbacks for all $n \ge 1$.
  - [`local_decomp75_rank_one`](Gromov/LocalDecomp/Decomp75.lean) & [`decomp75_rank_one`](Gromov/LocalDecomp/Decomp75.lean): unconditional explicit rank-1 ($q_\nu = 1$) decompositions for all $n \ge 1$ ($n^2$ terms locally, $(n+1)n^2$ terms globally on any smooth $n$-manifold).

## Open Cases Left Here

- Constructing a regular flat germ $(B^n, \delta) \to \mathbb{R}^{s_n+1}$ (or proving a flat Gauss obstruction) for $n \ge 3$, starting at $n = 3$ in $\mathbb{R}^7$.
- Determining whether a regular flat smooth immersion $T^3 \to \mathbb{R}^7$ (and $T^n \to \mathbb{R}^{s_n+1}$ for $n \ge 3$) exists beyond the obstructed Clifford torus and all cylindrical bendings.

## Verification

From the repository root:

```sh
lake build LocalDecomp
lake env lean -DwarningAsError=true --root=local-and-decomp local-and-decomp/StatementAudit.lean
lake env lean -DwarningAsError=true --root=local-and-decomp local-and-decomp/Audit.lean
```

- [`StatementAudit.lean`](StatementAudit.lean) validates all 28 new statement definitions against Mathlib (`ContMDiff`, `fderiv`, `IsOpenMap`, strong Whitney topology, `Circle` / `Torus`, Green's identity, isometric cylindrical bendings, conformal first variation, bilinear weighted pullback sums).
- [`Audit.lean`](Audit.lean) checks `#print axioms` on all 58 main theorems — all depend only on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).
- All 58 roots exported via `leanexport` (64,444 transitive declarations) were accepted by the Lean paranoid kernel, `con-leche --verified`, `con-ron --verified`, and the default Lean kernel (`lake check --from-export ... --paranoid`).
