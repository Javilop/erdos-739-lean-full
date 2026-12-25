# Erdős #739: full Lean formalisation (work in progress)

This repository will hold the complete formal proof, in Lean 4, of the forcing half of
[Javilop/erdos-739-chromatic-interpolation](https://github.com/Javilop/erdos-739-chromatic-interpolation):
relative to a huge cardinal, a model of ZFC + GCH with centered ideals at every successor,
so that Galvin's statement holds there.

It builds on existing libraries (SerafimBatzoglou/supercompact-galvin, google-deepmind/formal-papers PaperLib,
xccElephant/zfc-forcing-lean), pinned to exact commits. Paper-specific code lives here. Generic new pieces go to
[Javilop/lean-forcing-toolkit](https://github.com/Javilop/lean-forcing-toolkit).

Status: work in progress. No result here should be read as complete until the README says so.

## Layout and build

| Path | Content | Owner |
| --- | --- | --- |
| `lakefile.toml`, `lake-manifest.json`, `.github/workflows/build.yml`, `ci/` | build, pins, axiom audit | WP-A |
| `E739/CI/` | smoke test: the bases imported together | WP-A |
| `E739/LargeCardinal/` | huge and almost-huge hypotheses, adapters to the toolkit (T1, T2, T5, T6) | WP-A |
| other `E739/<Dir>/` | one directory per work package (Layer 1 is vendored under `E739/Layer1/`) | WP-B, WP-C, WP-D |

Lake builds every module under `E739/` (`globs = ["E739.*"]`), so a new file needs no edit
to a shared root. Lean 4.36.0, Mathlib `fc4f59e`, and the bases are pinned to exact commits;
`ci/pins.py` fails the build if a direct dependency drifts from its pin. CI runs `lake build`,
rejects `sorry` outside files named `Stubs.lean`, and audits the axioms of every local
declaration (`ci/audit.sh`: only `propext`, `Classical.choice`, `Quot.sound`). Third-party
code is only built in GitHub Actions.

```sh
lake update        # only if lake-manifest.json is absent
lake exe mathlib/cache get
lake build
bash ci/audit.sh
```
