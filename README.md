# Hitting times for resolvable designs in Lean

This repository develops Paper II, *Hitting times for resolvable designs of fixed index*. **Theorem 1 is proved conditionally** at every strength $t\ge 1$. Paper I, Lemma 2 is proved unconditionally at the pinned revision. Paper II, Proposition 2 remains to be proved for the case $t\ge 2$. The formalization uses the same shared definitions and the full statement of Lemma I.2 from Paper I.

## Proof dependencies

| Result | Lean declaration | Input |
|---|---|---|
| Lemma I.2 | [`Designs.Prescribing`](https://github.com/methuku-git-hub/ordinary-designs-lean/blob/d3d738394250bceb411b56f2956e947066128d3f/OrdinaryDesigns/Shared.lean) | The sole mathematical input from Paper I |
| Proposition 2 | [`PropositionTwo`](ResolvableDesigns/Proposition.lean) | Open construction of the forcing law |
| Theorem 1 | [`main_of_prescribing_and_forcing`](ResolvableDesigns/TheoremOne.lean) | Lemma I.2 and Proposition 2 |
| Corollary 3 | [`corollary_of_main`](ResolvableDesigns/CorollaryThree.lean) | Theorem 1 alone |

## The mathematical statement

Under the degree bound on the forbidden family and $k\mid n$, Theorem 1 gives equality of the hitting times for a resolvable design and the minimum row degree, simultaneously at all admissible indices up to $h$. The online choices for any prescribed schedule are pairwise block-disjoint.

A resolution partitions the blocks of a simple design into parallel classes. Each class partitions the point set. The classes are unlabelled. Write

$$
r_v=\frac{v\binom{n-1}{t-1}}{\binom{k-1}{t-1}}, \qquad M_v=\frac{v\binom nt}{\binom kt}.
$$

For $k>t\ge 2$ and $0<\gamma<1$, the goal for an increment $v$ is a design having at least $r_v^{(1-\gamma)M_v}$ resolutions. We require the packing to force this goal for **every** completion. This lets the rule from Paper I choose any qualifying design.

## Exact Lean statement

[Solution.lean](Solution.lean) proves

```lean
theorem theoremOne : Prescribing → PropositionTwo → ResolvableMain :=
  main_of_prescribing_and_forcing

theorem applyLemmaI2 : Prescribing → ScheduledResolutions := scheduled_of_prescribing

theorem corollaryThree : ResolvableMain → Window ∧ SharpThreshold :=
  corollary_of_main
```

[`ResolvableMain`](ResolvableDesigns/Schedule.lean) fixes one system of rules before the error tolerance. It includes the resolution count at strength at least two. [`PropositionTwo`](ResolvableDesigns/Proposition.lean) allows arbitrary positive $\nu$ and $\epsilon$, has a separate host tolerance and requires the resolution count for every completion.

The intermediate statement [`ScheduledResolutions`](ResolvableDesigns/Application.lean) quantifies over $J$ before $K,u$. Its hypotheses include [ForcingLaws](ResolvableDesigns/Rounding.lean) for each stage. These laws must exist after every permitted point-degree prohibition. The conclusion supplies rules on prefixes, with one exceptional set and pairwise disjoint output designs. The fixed parameters include the schedule and the forbidden host before sampling.

### Using the proof from Paper I

The default build imports only the shared definitions from Paper I. To compose the results with the [unconditional proof](https://github.com/methuku-git-hub/ordinary-designs-lean/blob/d3d738394250bceb411b56f2956e947066128d3f/OrdinaryDesigns/LemmaTwo.lean), build `lake build OrdinaryDesigns.LemmaTwo Solution` and run `lake env lean` on a file containing the following code. The extra build compiles the proof of Lemma I.2 once and leaves the separate comparison of Paper II small.

```lean
import OrdinaryDesigns.LemmaTwo
import Solution

namespace Designs.Resolvable

theorem main_of_forcing : PropositionTwo → ResolvableMain :=
  theoremOne Designs.lemmaTwo

theorem corollary_of_forcing (h : PropositionTwo) : Window ∧ SharpThreshold :=
  corollaryThree (main_of_forcing h)

#print axioms main_of_forcing
#print axioms corollary_of_forcing

end Designs.Resolvable
```

### Proof entry point

* [Resolutions.lean](ResolvableDesigns/Resolutions.lean) defines resolutions, the count and the universal property of a packing. It imports only `OrdinaryDesigns.Shared` from Paper I.
* [Rounding.lean](ResolvableDesigns/Rounding.lean) proves that a real law of spread $1/(2Jn^{k-t})$ gives a nonempty list satisfying (2.1), with repetitions allowed. The proof labels each copy, bounds every nonempty test and handles the empty test separately.
* [Application.lean](ResolvableDesigns/Application.lean) applies this to the resolution count. The proof uses the unchanged `Designs.Prescribing` proposition as an explicit hypothesis. The pinned theorem `Designs.lemmaTwo` discharges this hypothesis directly.
* [Proposition.lean](ResolvableDesigns/Proposition.lean) takes $\nu=1/J$ and $\epsilon=1/(2J)$ and chooses one $K$ and one cutoff for all admissible indices up to $h$. It also derives existence of a resolution from the positive count.
* [Units.lean](ResolvableDesigns/Units.lean) and [Grouping.lean](ResolvableDesigns/Grouping.lean) handle strength one. Use the first required increments of a length-$h$ unit schedule. The rule recovers each earlier stopping rank by examining its current prefix and combines the corresponding matchings. This branch uses only Lemma I.2.
* [Schedule.lean](ResolvableDesigns/Schedule.lean) and [TheoremOne.lean](ResolvableDesigns/TheoremOne.lean) handle both strength ranges, take the union bound over schedules, recover the single-index hitting times and minimize the number of exceptional orderings.

The construction in §§3–13 needed to prove Proposition 2 is outstanding. No mathematical result about ordinary designs beyond the shared Lemma I.2 is invoked.

### Corollary 3

[Binomial](ResolvableDesigns/Binomial.lean) uses a one-stage schedule to identify the event at every prefix. The flag `strong` in `Contains` distinguishes existence of a resolvable design from existence with the additional resolution count for $t\ge 2$. The same host tolerance works for both.

[Window](ResolvableDesigns/Window.lean) states the uniform approximation by $\exp(-\Psi(p))$ and the complete-host limit $\exp(-e^{-x})$ for $k\mid n$ and admissible index. [NoDeficiency](ResolvableDesigns/NoDeficiency.lean) and [Critical](ResolvableDesigns/Critical.lean) supply the probability estimates. These modules include local proofs of the common calculations so the only Paper I import stays `OrdinaryDesigns.Shared`.

[ThresholdScale](ResolvableDesigns/ThresholdScale.lean) proves $\log N/B\sim t\,d!\log n/n^d$. [Threshold](ResolvableDesigns/Threshold.lean) proves convergence to zero and one on the two sides of any fixed relative window by monotonicity in $p$. [CorollaryThree](ResolvableDesigns/CorollaryThree.lean) assembles these statements from Theorem 1 alone.

## Building and checking

[The Lake configuration](lakefile.toml) pins [Paper I](https://github.com/methuku-git-hub/ordinary-designs-lean/tree/d3d738394250bceb411b56f2956e947066128d3f) as a Git dependency. Access to both private repositories is required. With that access and the pinned Lean toolchain, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v ResolvableDesigns OrdinaryDesigns.Shared Solution
python3 scripts/check_challenge.py
lake comparator
```

[Challenge.lean](Challenge.lean) is an independent statement snapshot containing three intentional comparison holes. The script checks the snapshot against the pinned Git source. The snapshot spells out the natural-number lattice instance in `delta` because the real-power import would otherwise select a different term. The comparison checks that the resulting definitions agree, including (2.1) and (2.2). No proof imports the challenge. The [Palomar submission guide](https://palomar-registry.org/how-to-submit) explains the separate import rules for the challenge and the solution.

The comparison targets are the three displayed implications. The local comparator uses the Lean kernel and NanoDa with the sandbox disabled. This is work in progress. There has been no Palomar submission. The final comparison should cover the unconditional target after the proof dependencies are discharged.

## Review and registration

The Lean development was written with OpenAI Codex from the supplied English manuscript. The comparisons concern the conditional statements above. Mathematical review against the manuscript remains a separate task.

The current private repository has no release licence or final submission metadata.
