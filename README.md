# The sharp entropy price of two prescribed harmonics

How small can the entropy production rate be when a stationary diffusion
must reproduce two specified cosine correlations? Appendix B of
[When the detector can carry the drive](paper/A62U4-002_Paid_calibration_v1_1.pdf)
gives a sharp answer in a small-mobility regime. This project formalizes
that answer, the lower bound and the smooth construction attaining the
measurements.

Time is measured in units of the mean lag. Let m be the mean mobility of
the observed angle and σ the stationary quadratic entropy rate. The
observations C₁ and C₂ use an independent exponential time. Suppose m
approaches zero through positive values, C₁ = 1/(1+m) eventually and
(1−C₂)/m approaches r with 0 < r < 4. Among all admissible models with
those exact measurements, the infimum of σ/m converges to the boundary
value H(r) of the closed convex upper epigraph in equation (10).
For any positive cost tolerance, each sufficiently late target can be
realized by one smooth strictly elliptic stationary diffusion on a
three-torus with σ/m at most H(r) plus that tolerance.

## Read the proof

* [Challenge](src/Challenge.lean) gives the standalone model and the seven
  statements for the comparator. The seven theorem placeholders belong
  only to this file.
* [Physical model](src/C201PhysicalModel.lean) gives the same definitions
  for the proof library. Both signed generators act on smooth periodic
  functions. Reversal acts on the entire window, including winding.
* [Lower bounds](src/NativePriceLower.lean) give the full-path KL bound,
  equation (11) and finite-mobility membership in the epigraph.
* [The price bound](src/NativePriceLimit.lean) controls the compatible cost
  set defined in the physical model and proves eventual nonemptiness.
  [The final theorem](src/NativePriceAppendixB.lean) proves convergence
  of its infimum and gives the smooth witnesses.
* [The coverage note](paper/APPENDIX_B_COVERAGE_20261219.md) gives the
  declaration map, hypotheses, proof differences and scope limits.

## Reproduce

Use the committed Lean toolchain and Lake manifest. Run these commands
from the project root with the matching Mathlib dependencies and the
Comparator tools for that Lean release.

```sh
lake build Solution Challenge
lake comparator --config comparator.json
```

The Solution build treats warnings as errors. The Comparator configuration
allows no unspecified definitions. The permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## Credits and license

Mark Gladden directed the research and selected the formalization.
Phaedrus assisted with the manuscript. OpenAI Codex agents developed
the Lean proofs and performed an independent source comparison.
The accompanying proof of Appendix B is separate from the finite-calibration
supplement mentioned on page 14. The project makes no priority or novelty claim.
See [formalization.yaml](formalization.yaml) for source relationships,
automation and review. The AbPh-owned Lean code, manuscript PDF and note
are licensed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for credits.
