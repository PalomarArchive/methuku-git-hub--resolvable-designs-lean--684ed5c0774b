# Hitting times for resolvable designs in random hypergraphs

This repository contains a Lean 4 and Mathlib formalization of Proposition 2, Theorem 1
and Corollary 3 of *Hitting times for resolvable designs in random hypergraphs*, by Dong
Yeap Kang, Hyunwoo Lee and Abhishek Methuku. The only result used from [Paper
I](https://github.com/methuku-git-hub/ordinary-designs-lean) is its prescribed-packing
lemma. [`WithPaperI.lean`](WithPaperI.lean) gives the unconditional results
`Designs.Resolvable.resolvable` and `Designs.Resolvable.window_and_threshold`.

[Exact Lean statement](#exact-lean-statement) · [Proof dependencies](#proof-dependencies) · [Proof guide](ProofGuide.md) · [Building](#building)

## Abstract

A resolution of a design is a partition of its blocks into parallel classes, each of which partitions the point set. Fix integers $k>t\ge 1$ and $\lambda\ge 1$, and suppose that $k\mid n$ and the necessary divisibility conditions for the existence of a $t\text{-}(n,k,\lambda)$ design hold. Expose the $k$-subsets of an $n$-element set in a uniformly random order. We prove that, with high probability, a resolvable simple $t\text{-}(n,k,\lambda)$ design first appears exactly when every $t$-set has been covered at least $\lambda$ times. In particular, this determines the hitting time for Kirkman triple systems when $n\equiv 3\pmod{6}$.

For $t\ge 2$ and any fixed $0<\varepsilon<1$, we show that with high probability some design present at this hitting time admits at least $r^{(1-\varepsilon)M}$ distinct resolutions, where $M$ is the number of blocks and $r$ is the number of blocks through a point. We also determine the sharp threshold and the limiting probability throughout the critical window in a binomial $k$-uniform hypergraph on $n$ vertices. For $t\ge 2$, the same limiting probability holds even when we impose this lower bound on the number of resolutions.

The key step for $t\ge 2$ is to construct sparse packings such that every completion to a design of index $\lambda$ admits this many resolutions. We obtain such a completion at the hitting time using the prescribed-packing lemma from our companion paper.

## The mathematical statement

Fix $k>t\ge 1$ and $h\ge 1$. A block is a $k$-subset of an $n$-element set and a row
is a $t$-subset. A simple design of index $v$ is a set of distinct blocks covering
each row exactly $v$ times. An index $v$ is admissible at order $n$ if

$$
\binom{k-j}{t-j}\mid v\binom{n-j}{t-j}\qquad(0\le j<t).
$$

Write $B=\binom{n-t}{k-t}$ and let $\Delta_j(F)$ be the maximum number of blocks of
$F$ containing a given $j$-set. Fix a forbidden family $F$ before sampling. Expose all
other blocks in a uniformly random order, writing $H_i$ for the first $i$ blocks.
Let $\tau_v$ be the first rank at which every row lies in at least $v$ exposed blocks.

An admissible schedule consists of positive admissible increments
$\lambda_1,\ldots,\lambda_s$ with $s\ge1$ and $h_s\le h$, where
$h_i=\lambda_1+\cdots+\lambda_i$.

**Theorem 1.** Fix $0<\gamma<1$. There exists $\eta>0$ such that whenever
$k\mid n$ and $\Delta_t(F)\le\eta B$, with high probability a resolvable design
of index $v$ first appears at $\tau_v<\infty$ simultaneously for all admissible
$1\le v\le h$. For each admissible schedule, one can choose pairwise block-disjoint
resolvable designs $D_i$ of indices $\lambda_i$ using only the ordered prefix
through $\tau_{h_i}$ at stage $i$.

For $t\ge2$ each chosen design of index $v$ can be required to have at least
$r_v^{(1-\gamma)M_v}$ resolutions, counting the classes as unlabelled, where

$$
r_v=\frac{v\binom{n-1}{t-1}}{\binom{k-1}{t-1}},
\qquad M_v=\frac{v\binom nt}{\binom kt}.
$$

**Proposition 2 (Forcing resolutions).** For any $\nu,\epsilon>0$, the proposition
gives a spread distribution on packings with maximum $(t-1)$-degree at most $\nu n$,
avoiding a prescribed family of sufficiently small maximum point degree. **Every**
completion at the specified index has the stated number of resolutions. This allows
the rule from Paper I to return any qualifying completion.

**Corollary 3.** Retain each allowed block independently with probability $p$.
If $B_e$ is the number of allowed blocks through row $e$, the probability of
containing a resolvable design of admissible index $v\le h$ is

$$
\exp\!\left(-\sum_e\Pr\!\left(\operatorname{Bin}(B_e,p)<v\right)\right)+o(1).
$$

The error is uniform in the host and $p\in[0,1]$. For $t\ge2$ the same estimate
holds with the lower bound on the number of resolutions. On the complete host the
threshold is asymptotic to $\log\binom nt/B\sim t(k-t)!\log n/n^{k-t}$.
The limiting probability at a fixed point $x$ of the critical window is $\exp(-e^{-x})$.

### Exact Lean statement

The following declarations are in `Designs.Resolvable`. [`ResolvableMain`](ResolvableChallenge.lean#L198)
includes the hitting times and the ordered-prefix rules for all admissible schedules.

```lean
def ResolvableMain : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ η : ℝ, 0 < η ∧
    ∃ Φ : (n : ℕ) → Family n k → (a : Schedule h) → Rules n k a,
      ∀ u : ℕ, 1 ≤ u → ∃ n₀ : ℕ, n₀ ≥ k ∧ ∀ n ≥ n₀, k ∣ n →
        ∀ F : Family n k, (delta t F : ℝ) ≤ η * B n k t →
          Except u F fun w =>
            Hits t h w ∧ ∀ a : Schedule h, Valid n k t a → Goal t γ a (Φ n F a) w
```

[`Target`](ResolvableChallenge.lean#L185) and [`Many`](ResolvableChallenge.lean#L164) specify the outcome at each stage.
[`Resolution`](ResolvableChallenge.lean#L150) represents a partition into unlabelled parallel classes.

```lean
def Resolution (D : Family n k) (R : Finset (Family n k)) : Prop :=
  (∀ C ∈ R, Parallel C) ∧ (R : Set (Family n k)).Pairwise Disjoint ∧ R.biUnion id = D

def Many (t v : ℕ) (γ : ℝ) (D : Family n k) : Prop :=
  ResolvableDesign t v D ∧
  (classes n k t v : ℝ) ^ ((1 - γ) * blocks n k t v : ℝ) ≤ (resolutionCount D : ℝ)

def Target (t v : ℕ) (γ : ℝ) (D : Family n k) : Prop :=
  ResolvableDesign t v D ∧ (2 ≤ t → Many t v γ D)
```

[`PropositionTwo`](ResolvableChallenge.lean#L170) quantifies over every permitted forbidden family.
The support `S` carries positive weights summing to one. The last clause quantifies
over all completions of every packing in that support.

```lean
def PropositionTwo : Prop :=
  ∀ k t v : ℕ, k > t → 2 ≤ t → 1 ≤ v →
    ∀ ν ε γ : ℝ, 0 < ν → 0 < ε → 0 < γ → γ < 1 →
      ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, k ∣ n → Admissible n k t v →
      ∀ F : Family n k, (delta 1 F : ℝ) ≤ η * (n : ℝ)^(k-1) →
        ∃ S : Finset (Family n k), ∃ w : S → ℝ,
          (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
          (∀ T : Family n k, (∑ i : S with T ⊆ i.val, w i) ≤
            (ε / (n : ℝ)^d k t)^T.card) ∧
          (∀ i : S, IsPacking t i.val ∧ Disjoint i.val F ∧
            (delta (t-1) i.val : ℝ) ≤ ν * n ∧
            ∀ D, IsDesign t v D → i.val ⊆ D →
              (classes n k t v : ℝ) ^ ((1-γ) * blocks n k t v : ℝ) ≤ (resolutionCount D : ℝ))
```

The definition of [`Prescribing`](ResolvableChallenge.lean#L126) in the independent comparison includes
the hypotheses and conclusions of Lemma I.2, including (2.1) and (2.2). The proof
imports the shared definition directly from Paper I.

In Corollary 3, [`Window`](ResolvableChallenge.lean#L247) combines the uniform approximation and the
complete-host limit. [`SharpThreshold`](ResolvableChallenge.lean#L269) gives the two sides of the threshold.
The flag `strong` selects the additional resolution count at strength at least two.

```lean
def Window : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
  ∀ γ : ℝ, 0 < γ → γ < 1 →
  ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ ∀ strong : Bool,
    Approximation k t h η (fun v => Contains t v γ strong) ∧ CompleteLimit k t h γ strong
```

### Proof dependencies

| Paper II | Mathematical input | Lean declaration |
|---|---|---|
| Proposition 2 | None | [`propositionTwo`](ResolvableDesigns/ThinGrid.lean) |
| Theorem 1, p. 3 | Lemma I.2 and the proof of Proposition 2 above | [`theoremOne`](ResolvableSolution.lean) |
| Corollary 3, p. 6 | Theorem 1 alone | [`corollaryThree`](ResolvableSolution.lean) |

### Proof entry point

[`ResolvableChallenge.lean`](ResolvableChallenge.lean) states the three comparison targets independently.
Its three intentional `sorry` placeholders are confined to this file.
[`ResolvableSolution.lean`](ResolvableSolution.lean) supplies the proofs in a separate environment.

```lean
theorem propositionTwo : PropositionTwo := Layout.propositionTwo

theorem theoremOne : Prescribing → ResolvableMain :=
  fun lemmaI2 => main_of_prescribing_and_forcing lemmaI2 propositionTwo

theorem corollaryThree : ResolvableMain → Window ∧ SharpThreshold :=
  corollary_of_main
```

The separate comparison of Paper II imports only `OrdinaryDesigns.Shared`.
[`WithPaperI.lean`](WithPaperI.lean) supplies the [proved lemma](https://github.com/methuku-git-hub/ordinary-designs-lean/blob/5cfa8c31c6c37b527ba1541de214ee1827c43cb7/OrdinaryDesigns/LemmaTwo.lean)
from the pinned dependency without changing its statement.

```lean
theorem resolvable : ResolvableMain := theoremOne Designs.lemmaTwo

theorem window_and_threshold : Window ∧ SharpThreshold := corollaryThree resolvable
```

At strength one the proof groups disjoint perfect matchings. At higher strength
it converts the probability law of Proposition 2 to the finite list in (2.1)
after each permitted prohibition, then applies Lemma I.2.

The [proof guide](ProofGuide.md) traces the intermediate results and explains
where the formal argument differs from the manuscript.

## Building

The project uses Lean `v4.35.0`, pinned in [`lean-toolchain`](lean-toolchain),
and Mathlib pinned in [`lake-manifest.json`](lake-manifest.json). With
[Elan](https://github.com/leanprover/elan) and Git installed, run

```bash
git clone https://github.com/methuku-git-hub/resolvable-designs-lean.git
cd resolvable-designs-lean
lake exe cache get
lake build
lake build ResolvableChallenge ResolvableSolution
lake env lean Audit.lean
lake env python3 scripts/check_challenge.py
```

To include the proof from Paper I and check the unconditional statements, run

```bash
lake build WithPaperI
lake env lean AuditBoth.lean
```

## Verification

The [comparison configuration](comparator.json) names the three statements above.
Run `lake comparator` on a system with the required sandbox. The only permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`. The [axiom audit](Audit.lean)
also covers intermediate results. To replay the compiled proof modules, run

```bash
lake env leanchecker -v ResolvableDesigns OrdinaryDesigns.Shared ResolvableSolution
lake env leanchecker -v WithPaperI
```

The local comparisons used Lean’s kernel, NanoDa and con-ron with the Comparator
sandbox disabled. A proof check establishes the Lean statements. The correspondence
with the manuscript is a separate mathematical question.

## Sources and attribution

The mathematical source is *Hitting times for resolvable designs in random hypergraphs*,
by Dong Yeap Kang, Hyunwoo Lee and Abhishek Methuku. The [metadata](formalization.yaml)
identifies the manuscript by its source hash and maps the results to their Lean declarations.

Abhishek Methuku is the formalization author and responsible maintainer.
OpenAI Codex was used extensively under human direction for Lean formalization,
proof development, verification and statement comparison.

## License and further reading

The Lean code is licensed under [Apache 2.0](LICENSE). See the [proof guide](ProofGuide.md)
and the companion repository for [Paper I](https://github.com/methuku-git-hub/ordinary-designs-lean).
