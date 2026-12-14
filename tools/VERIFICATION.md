# Verification record · 13 December 2026

[Precise targets](../77-microflexibility/STATEMENT.md) · [Lean definitions](../77-microflexibility/Gromov/Targets.lean) · [Joint result](../de-leo-openness/Gromov/Joint.lean) · [Sharp threshold](../77-microflexibility/Gromov/Threshold.lean)

## Reproduce

From the `math` directory, with Elan and Git available, run

```sh
LAKE_ARTIFACT_CACHE=0 LAKE_RESTORE_ARTIFACTS=0 LEAN_NUM_THREADS=5 ./verify.sh
```

[The bootstrap script](../bootstrap.sh) fetches a pinned dependency tree on first use and builds the library. [The verification script](../verify.sh) runs `lake env lean --root=77-microflexibility 77-microflexibility/Audit.lean`, extracts the names in [Audit.lean](../77-microflexibility/Audit.lean), exports those roots with their transitive dependencies using `leanexport`, and invokes `lake check --from-export … --paranoid`. It removes the temporary export on exit. Use a fresh copy without `.lake` or `.scratch` to rebuild dependencies too.

## Inputs

* [Lean 4.38.0-nightly-2026-12-13](https://github.com/leanprover/lean4-nightly/releases/tag/nightly-2026-12-13) on Apple Silicon. The compiler reports commit `98f26184b4d8308ee0c68a0f6eb1c894cff15e5f`. The SHA-256 of the downloaded `darwin_aarch64.tar.zst` archive matched the release digest `edfbaa5d979dabc6fa7ccabcbf889d092d26e5230eaf506ce5bfe89d1c40ae3a`.
* [Downstream snapshot](https://github.com/leanprover/downstream-lean4/tree/50675b4f6bbce9b2c9e91d8d1f5ab4499a5bced8) at `50675b4f6bbce9b2c9e91d8d1f5ab4499a5bced8`. [The local patch](../nightly.patch) adapts a pretty-printer call to its new return type and removes an ill-typed `PSigma.fintypePropProp` instance. These are the only changes to the dependency checkout. The Lean distribution is unmodified. Patch SHA-256 is `e1730c8f3a381b850156270e0d442ded75f041e4d7e7c7a82ff9827aeba49cd8`.
* The combined digest of the original Euclidean Lean sources and build inputs, excluding the later [extensions](EXTENSIONS.md), was `399e013c5c4ee28b052f7f73756bda71e3c33d6eaafdf214eb74e183bff40802`. We verified this digest immediately before separating the conjectures into folders on 14 December. It includes the old paths, Lake settings and verification script. We keep it here as a historical record.

[The research checkpoint](CHECKPOINT.md) records the current layout and the distinction between compiling Lean modules and replaying the exported proofs.

## Observed results

The final run rebuilt all 109 local modules from source, reusing the pinned dependencies. Of 142 audited roots, 141 reported only `propext`, `Classical.choice` and `Quot.sound`. The arithmetic result `Gromov.Universal.four_bound` reported no axioms. The project sources contain no `sorry`, `admit`, new axioms or `native_decide`.

The following excerpts are from the same run. The declaration count includes transitive dependencies from Lean and mathlib.

```text
Build completed successfully (7103 jobs).
'Gromov.Jets.RealChart.impossible_at_or_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gromov.Jets.RealChart.sharp_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gromov.Targets.microflexibility' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gromov.Targets.joint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gromov.Targets.sharp_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Gromov.Targets.sharp_joint_four' depends on axioms: [propext, Classical.choice, Quot.sound]
Uses axioms: propext, Classical.choice, Quot.sound
Lean paranoid kernel accepts the solution
con-leche: accepted 60140 declarations (--verified)
con-leche kernel accepts the solution
con-ron: accepted 60140 declarations (--verified)
con-ron kernel accepts the solution
Lean default kernel accepts the solution
```

The replay checks the formal derivations of the selected roots. Mathematical review should start with the definition of `Infinitesimal` and the quantifiers in `GoodSet` and `LocallyOpen` in [Targets.lean](../77-microflexibility/Gromov/Targets.lean). Correspondence to the published formulation and historical priority are separate questions.

## Source layout · 14 December 2026

We compared all 740 Lean files against the pre-move copy. The only subsequent source edits were two explicit parameter inclusions and a propositional rewrite in the separate [regional draft](../42-curved-targets/Gromov/Curved/Region/Program.lean). The other 739 files are byte-identical.

We built the eight entry points and `Gromov.Curved.Region.Program` together, then checked the declarations linked from the results table in a single Lean session. We also ran [`./verify-module.sh Theory`](../verify-module.sh) in the new layout. All four kernels accepted the 32,563 declarations in that export. We checked the 17 [`StatementAudit.lean`](../77-microflexibility/StatementAudit.lean) declarations again with warnings treated as errors. Our [extension table](EXTENSIONS.md#checking-the-results) records the scope of earlier kernel replays.

The digest of the reorganized Lean sources and build inputs is `d12fc0d8a5138060a434de8ae1e62cf6ccfd1ed9d778da5539716df96b658f8c`. To reproduce it from `math` we use

```sh
export LC_ALL=C
{
  find 42-curved-targets 76-rigidity 77-microflexibility 77-multiplicity de-leo-openness tools -name '*.lean' -type f
  printf '%s\n' lean-toolchain lakefile.toml lake-manifest.json nightly.patch bootstrap.sh verify.sh verify-module.sh
} | sort | xargs shasum -a 256 | shasum -a 256
```
