# Erdős #739: full Lean formalisation (work in progress)

This repository will hold the complete formal proof, in Lean 4, of the forcing half of
[Javilop/erdos-739-chromatic-interpolation](https://github.com/Javilop/erdos-739-chromatic-interpolation):
relative to a huge cardinal, a model of ZFC + GCH with centered ideals at every successor,
so that Galvin's statement holds there.

It builds on existing libraries (SerafimBatzoglou/supercompact-galvin, google-deepmind/formal-papers PaperLib,
xccElephant/zfc-forcing-lean), pinned to exact commits. Paper-specific code lives here. Generic new pieces go to
[Javilop/lean-forcing-toolkit](https://github.com/Javilop/lean-forcing-toolkit).

Status: work in progress. No result here should be read as complete until the README says so.
