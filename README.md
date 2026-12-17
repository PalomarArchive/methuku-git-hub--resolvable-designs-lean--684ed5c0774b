# Hitting times for resolvable designs in Lean

This repository develops Paper II, *Hitting times for resolvable designs of fixed index*. The checked result is the application in §2.2 at strength $t\ge 2$, conditional on Paper I, Lemma 2 and on the requisite forcing laws. **Paper II, Theorem 1 remains open.**

## The mathematical statement

A resolution partitions the blocks of a simple design into parallel classes. Each class partitions the point set. The classes are unlabelled. Write

$$
r_v=\frac{v\binom{n-1}{t-1}}{\binom{k-1}{t-1}}, \qquad M_v=\frac{v\binom nt}{\binom kt}.
$$

For $k>t\ge 2$ and $0<\gamma<1$, the goal for an increment $v$ is a design having at least $r_v^{(1-\gamma)M_v}$ resolutions. We require the packing to force this goal for **every** completion. This lets the rule from Paper I choose any qualifying design.

## Exact Lean statement

[Solution.lean](Solution.lean) proves

```lean
theorem applyLemmaI2 : Prescribing → ScheduledResolutions := scheduled_of_prescribing
```

[ScheduledResolutions](ResolvableDesigns/Application.lean) quantifies over $J$ before $K,u$. Its hypotheses include [ForcingLaws](ResolvableDesigns/Rounding.lean) for each stage. These laws must exist after every permitted point-degree prohibition. The conclusion supplies rules on prefixes, with one exceptional set and pairwise disjoint output designs. The fixed parameters include the schedule and the forbidden host before sampling.

### Proof entry point

* [Resolutions.lean](ResolvableDesigns/Resolutions.lean) defines resolutions, the count and the universal property of a packing. It imports only `OrdinaryDesigns.Shared` from Paper I.
* [Rounding.lean](ResolvableDesigns/Rounding.lean) proves that a real law of spread $1/(2Jn^{k-t})$ gives a nonempty list satisfying (2.1), with repetitions allowed. The proof labels each copy, bounds every nonempty test and handles the empty test separately.
* [Application.lean](ResolvableDesigns/Application.lean) applies this to the resolution count. The proof uses the unchanged `Designs.Prescribing` proposition as an explicit hypothesis. The proof of this proposition is still needed in Paper I.

The forcing laws themselves, the construction of Proposition 2, the strength-one grouping argument, simultaneous hitting times and the binomial corollary of Paper II are outside the checked result.

## Building and checking

[The Lake configuration](lakefile.toml) pins [Paper I](https://github.com/methuku-git-hub/ordinary-designs-lean/tree/cd77dee20e3d8a9cfe357e70b5cb1653981e2df9) as a Git dependency. Access to both private repositories is required. With that access and the pinned Lean toolchain, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 scripts/check_challenge.py
lake comparator
```

[Challenge.lean](Challenge.lean) is an independent statement snapshot containing one intentional comparison hole. The script checks the snapshot against the pinned Git source. The snapshot spells out the natural-number lattice instance in `delta` because the real-power import would otherwise select a different term. The comparison checks that the resulting definitions agree, including (2.1) and (2.2). No proof imports the challenge. The [Palomar submission guide](https://palomar-registry.org/how-to-submit) explains the separate import rules for the challenge and the solution.

Both the Lean kernel and NanoDa accepted this conditional statement in a local comparison with the sandbox disabled. This is work in progress. There has been no Palomar submission. The final comparison should cover the unconditional target after the proof dependencies are discharged.
