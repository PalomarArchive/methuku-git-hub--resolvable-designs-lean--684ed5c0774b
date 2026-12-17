# Hitting times for resolvable designs in random hypergraphs

*Dong Yeap Kang, Hyunwoo Lee and Abhishek Methuku*

**Paper II · Lean 4 formalization**

Proposition 2, Theorem 1 and Corollary 3 are proved in Lean with Mathlib. The only mathematical input from Paper I is its proved Lemma 2. [Proof dependencies](#proof-dependencies) · [Lean statements](#exact-lean-statement) · [Guide to Proposition 2](#proposition-2)

## Abstract

A resolution of a design is a partition of its blocks into parallel classes, each of which partitions the point set. Fix integers $k>t\ge 1$ and $\lambda\ge 1$, and suppose that $k\mid n$ and the necessary divisibility conditions for the existence of a $t\text{-}(n,k,\lambda)$ design hold. Expose the $k$-subsets of an $n$-element set in a uniformly random order. We prove that, with high probability, a resolvable simple $t\text{-}(n,k,\lambda)$ design first appears exactly when every $t$-set has been covered at least $\lambda$ times. In particular, this determines the hitting time for Kirkman triple systems when $n\equiv 3\pmod{6}$.

For $t\ge 2$ and any fixed $0<\varepsilon<1$, we show that with high probability some design present at this hitting time admits at least $r^{(1-\varepsilon)M}$ distinct resolutions, where $M$ is the number of blocks and $r$ is the number of blocks through a point. We also determine the sharp threshold and the limiting probability throughout the critical window in a binomial $k$-uniform hypergraph on $n$ vertices. For $t\ge 2$, the same limiting probability holds even when we impose this lower bound on the number of resolutions.

The key step for $t\ge 2$ is to construct sparse packings such that every completion to a design of index $\lambda$ admits this many resolutions. We obtain such a completion at the hitting time using the prescribed-packing lemma from our companion paper.

## Proof dependencies

[ResolvableSolution.lean](ResolvableSolution.lean) states the dependence on Lemma I.2 explicitly. [WithPaperI.lean](WithPaperI.lean) supplies its proof directly and gives the unconditional conclusions.

| Result | Lean declaration | Mathematical input |
|---|---|---|
| Lemma I.2 | [`Designs.lemmaTwo`](https://github.com/methuku-git-hub/ordinary-designs-lean/blob/e4a4edc70aa6726e2ad593f347c168ab0da0a26c/OrdinaryDesigns/LemmaTwo.lean) | Proved in Paper I |
| Proposition 2 | [`propositionTwo`](ResolvableDesigns/ThinGrid.lean) | None |
| Theorem 1 | [`theoremOne`](ResolvableSolution.lean) | Lemma I.2 and the proof of Proposition 2 above |
| Corollary 3 | [`corollaryThree`](ResolvableSolution.lean) | Theorem 1 alone |

## The mathematical statement

Under the degree bound on the forbidden family and $k\mid n$, Theorem 1 gives equality of the hitting times for a resolvable design and the minimum row degree, simultaneously at all admissible indices up to $h$. The online choices for any prescribed schedule are pairwise block-disjoint.

A resolution partitions the blocks of a simple design into parallel classes. Each class partitions the point set. The classes are unlabelled. Write

$$
r_v=\frac{v\binom{n-1}{t-1}}{\binom{k-1}{t-1}}, \qquad M_v=\frac{v\binom nt}{\binom kt}.
$$

For $k>t\ge 2$ and $0<\gamma<1$, the goal for an increment $v$ is a design having at least $r_v^{(1-\gamma)M_v}$ resolutions. We require the packing to force this goal for **every** completion. This lets the rule from Paper I choose any qualifying design.

## Exact Lean statement

[ResolvableSolution.lean](ResolvableSolution.lean) proves the following three statements in `Designs.Resolvable`.

```lean
theorem propositionTwo : PropositionTwo := Layout.propositionTwo

theorem theoremOne : Prescribing → ResolvableMain :=
  fun lemmaI2 => main_of_prescribing_and_forcing lemmaI2 propositionTwo

theorem corollaryThree : ResolvableMain → Window ∧ SharpThreshold :=
  corollary_of_main
```

[`ResolvableMain`](ResolvableDesigns/Schedule.lean) fixes one system of rules before the error tolerance. It includes the resolution count at strength at least two. [`PropositionTwo`](ResolvableDesigns/Proposition.lean) allows arbitrary positive $\nu$ and $\epsilon$, has a separate host tolerance and requires the resolution count for every completion.

The intermediate statement [`ScheduledResolutions`](ResolvableDesigns/Application.lean) quantifies over $J$ before $K,u$. Its hypotheses include [ForcingLaws](ResolvableDesigns/Rounding.lean) for each stage. These laws must exist after every permitted point-degree prohibition. The conclusion supplies rules on prefixes, with one exceptional set and pairwise disjoint output designs. The fixed parameters include the schedule and the forbidden host before sampling.

### Using the proof from Paper I

The default build imports [the shared definitions and statement](https://github.com/methuku-git-hub/ordinary-designs-lean/blob/e4a4edc70aa6726e2ad593f347c168ab0da0a26c/OrdinaryDesigns/Shared.lean) so that Paper II can be checked separately. The additional target [WithPaperI](WithPaperI.lean) imports the proof of Lemma I.2. It uses the same `Designs.Prescribing` with no translation.

```lean
theorem resolvable : ResolvableMain := theoremOne Designs.lemmaTwo

theorem window_and_threshold : Window ∧ SharpThreshold := corollaryThree resolvable
```

To build both proofs together and see the dependencies of these declarations, run

```sh
lake build WithPaperI
lake env lean AuditBoth.lean
lake env leanchecker -v WithPaperI
```

### Proof entry point

* [Resolutions.lean](ResolvableDesigns/Resolutions.lean) defines resolutions, the count and the universal property of a packing. It imports only `OrdinaryDesigns.Shared` from Paper I.
* [Rounding.lean](ResolvableDesigns/Rounding.lean) proves that a real law of spread $1/(2Jn^{k-t})$ gives a nonempty list satisfying (2.1), with repetitions allowed. The proof labels each copy, bounds every nonempty test and handles the empty test separately.
* [Application.lean](ResolvableDesigns/Application.lean) applies this to the resolution count. The proof uses the unchanged `Designs.Prescribing` proposition as an explicit hypothesis. The pinned theorem `Designs.lemmaTwo` discharges this hypothesis directly.
* [Proposition.lean](ResolvableDesigns/Proposition.lean) takes $\nu=1/J$ and $\epsilon=1/(2J)$ and chooses one $K$ and one cutoff for all admissible indices up to $h$. It also derives existence of a resolution from the positive count.
* [Units.lean](ResolvableDesigns/Units.lean) and [Grouping.lean](ResolvableDesigns/Grouping.lean) handle strength one. Use the first required increments of a unit schedule of length $h$. The rule recovers each earlier stopping rank by examining its current prefix and combines the corresponding matchings. This branch uses only Lemma I.2.
* [Schedule.lean](ResolvableDesigns/Schedule.lean) and [TheoremOne.lean](ResolvableDesigns/TheoremOne.lean) handle both strength ranges, take the union bound over schedules, recover the single-index hitting times and minimize the number of exceptional orderings.

### Proposition 2

[ThinGrid](ResolvableDesigns/ThinGrid.lean) proves Proposition 2 for all $k>t\ge 2$. The construction fixes a sparse packing before its completion is known. For every completion the same blocks allow the exchanges needed to finish a resolution. Counting the possible colourings of blocks outside the packing gives the lower bound on the number of resolutions.

[SymbolicPlan](ResolvableDesigns/SymbolicPlan.lean) reduces this construction to a family of choices that works for every rearrangement of the designated cells preserving the row and column counts. The [rectangle list](#rectangle-decompositions) represents these rearrangements. The [local choices](#choices-on-paths), [routing](#routing-the-choices) and [assignment of points and colours](#placing-the-paths) realise all of them using one set of central blocks and exchange requests.

The sampling steps are proved. [SampleCentres](ResolvableDesigns/SampleCentres.lean) handles the central blocks, and [RequestLaw](ResolvableDesigns/RequestLaw.lean) handles the grouping and implementation of individual requests. [FromRequests](ResolvableDesigns/FromRequests.lean) combines the two random families, and [FromExtension](ResolvableDesigns/FromExtension.lean) shows that this flexible extension suffices for Proposition 2.

The reduction goes through [the spare cells](#spare-cells) and [BeforeCompletion](ResolvableDesigns/BeforeCompletion.lean). The conditions in `Colour.Built` concern data fixed before the completion. Once these conditions hold the partial matching and final correction work for every design containing the packing. [Histories](ResolvableDesigns/Histories.lean) gives an alternative sufficient condition in terms of sampling histories. Only Lemma I.2 is needed from Paper I.

For the resolution count in §3.1, [DesignSize](ResolvableDesigns/DesignSize.lean) counts flags and [SmallPacking](ResolvableDesigns/SmallPacking.lean) bounds the proportion of blocks in the packing. [ColourTest](ResolvableDesigns/ColourTest.lean) tests all blocks outside the packing at once. [Named](ResolvableDesigns/Named.lean) bounds the number of labellings of an unlabelled resolution by $r^r$. This suffices in place of $r!$ since $nr=kM$. [ResolutionBound](ResolvableDesigns/ResolutionBound.lean) and [Preparation](ResolvableDesigns/Preparation.lean) show that the losses from labelling, the packing and the constant in the probability estimate together cost at most $\gamma M$ in the exponent for all sufficiently large $n$.

For the reserve in §7, [ReserveLaw](ResolvableDesigns/ReserveLaw.lean) proves a variant with explicit constants. Give every point $m=\lfloor\delta n^{t-1}\rfloor$ turns as a root. Each turn chooses a legal block through that point uniformly. [LossBudget](ResolvableDesigns/LossBudget.lean) and [RootChoice](ResolvableDesigns/RootChoice.lean) show that enough choices remain, and [RootAdvance](ResolvableDesigns/RootAdvance.lean) reserves capacity for later turns. A block can be selected on at most $km$ turns. [GreedyRun](ResolvableDesigns/GreedyRun.lean) proves the joint bound. The resulting packing has $nm$ blocks and point degrees between $m$ and $(1+\mathrm{auxCap}(k))m$. The density can be taken small enough for any prescribed spread coefficient and $(t-1)$-degree tolerance. [AfterReserve](ResolvableDesigns/AfterReserve.lean) combines the law with a subsequent construction that may depend on the reserve. The spare cell construction below uses these degree bounds.

For the small coefficient in §13, [TwoStages](ResolvableDesigns/TwoStages.lean) separates the point sample from the block sample within each batch. [BatchOrder](ResolvableDesigns/BatchOrder.lean) estimates the probability of a fixed assignment of tests to batches by eliminating the last batch first. [PrefixWeights](ResolvableDesigns/PrefixWeights.lean) sums the possible assignments in test order. A single history consistent with a prefix bounds the cost of all next choices. [RootVisits](ResolvableDesigns/RootVisits.lean) and [BatchPoints](ResolvableDesigns/BatchPoints.lean) separate the cost of a block with one prescribed point from that of a block with none. The [batch construction](#sampling-all-batches-of-exchanges) below proves the sampling and visit estimates for schedules satisfying the stated bounds.

[PastSpread](ResolvableDesigns/PastSpread.lean) and [StageUnion](ResolvableDesigns/StageUnion.lean) combine successive bounds without an independence assumption. [OutputLaw](ResolvableDesigns/OutputLaw.lean) collects histories giving the same output and normalises after restricting to successful histories. [Histories](ResolvableDesigns/Histories.lean) applies these estimates to the reserve, central blocks and batches. The coefficient can be chosen arbitrarily small if the construction supplies these hypotheses.

### Permutation estimate

[PermutationEstimate](ResolvableDesigns/PermutationEstimate.lean) proves the permutation lemma in §4. Given any $\sigma>0$, for all sufficiently large $q$ the sum of the relative entropies of the row marginals, multiplied by $1-\sigma$, is at most the relative entropy of the law on permutations. Each reference law is uniform.

[CodeMass](ResolvableDesigns/CodeMass.lean) exposes the images of a permutation in a fixed order. At each row the code assigns mass in proportion to its marginal on the symbols still available. The total mass over all permutations is at most one. [OfferMean](ResolvableDesigns/OfferMean.lean) averages the available mass over the order by interchanging two rows. [OfferLog](ResolvableDesigns/OfferLog.lean) and [CrossEntropy](ResolvableDesigns/CrossEntropy.lean) deduce the logarithmic inequality on the support of the law. [RankDefect](ResolvableDesigns/RankDefect.lean) bounds the error in the tangent approximation using a harmonic sum and an elementary lower bound on relative entropy. [RowDefect](ResolvableDesigns/RowDefect.lean) sums the estimate, cancelling the linear term in each row.

### Counting colourings with prescribed omissions

[MaskCount](ResolvableDesigns/MaskCount.lean) proves the estimate for the product $H_Z S_{w,Z}$ in §4 with an explicit error, including the case of zero colourings. The number of colours $q$ is chosen in terms of $k$ alone. For a prescribed set of cells at each point, $H_Z$ counts the simple families with the corresponding point degrees. The second factor sums the squares of the numbers of exact colourings over these families.

[FamilyBound](ResolvableDesigns/FamilyBound.lean) labels the incidences at each point. [PartitionBound](ResolvableDesigns/PartitionBound.lean) counts partitions by ordering both the parts and their elements. [DoubleColour](ResolvableDesigns/DoubleColour.lean) and [PairEncoding](ResolvableDesigns/PairEncoding.lean) recover a pair of colourings from the local permutations and one partition per colour pair. [EmpiricalBound](ResolvableDesigns/EmpiricalBound.lean) controls the number of permutations with a given empirical law. [Perturbation](ResolvableDesigns/Perturbation.lean) proves the quadratic error bound even at zero. [MaskScale](ResolvableDesigns/MaskScale.lean) applies the permutation estimate to this law at the points where every colour is in use. [DoubleCost](ResolvableDesigns/DoubleCost.lean) combines the counts and cancels the factorials from labelling the incidences.

### Prescribed omissions

[OmissionLemma](ResolvableDesigns/OmissionLemma.lean) proves the prescribed-omissions lemma in §4. For fixed $k$ choose $q$ before the accuracy parameter $\omega$. The set $F$ has size between $\rho M$ and $\beta M$ on a ground set of size $M$. Each word specifies one colour to omit at every point of $F$. Under the point-degree bound on the forbidden family, the proof gives a random linear family avoiding it, with spread at most $C_k/M^{k-1}$. For at least an $\exp(-\omega |F|)$ fraction of the words the family admits an exact colouring outside the prescribed omissions and a common set of leftover cells. [PointForbidden](ResolvableDesigns/PointForbidden.lean) gives the per-column conclusion. [PrescribedOmissions](ResolvableDesigns/PrescribedOmissions.lean) also proves a version with a bound on the total number of forbidden blocks.

The proof uses independent uniform partitions. [TrimColumns](ResolvableDesigns/TrimColumns.lean) sets aside fewer than $k$ points per column to obtain divisibility. [PartitionExact](ResolvableDesigns/PartitionExact.lean) gives the exact count, [PartitionAtom](ResolvableDesigns/PartitionAtom.lean) bounds the probability of retaining a prescribed set of blocks and [EraseColours](ResolvableDesigns/EraseColours.lean) proves spread after erasing the colours. [DropConflict](ResolvableDesigns/DropConflict.lean) removes forbidden blocks and both sides of each collision. [CollisionBound](ResolvableDesigns/CollisionBound.lean) and [RecordLoss](ResolvableDesigns/RecordLoss.lean) bound the expected number of leftover cells.

[BadRecord](ResolvableDesigns/BadRecord.lean) applies Cauchy–Schwarz to the count above. [CancelTerms](ResolvableDesigns/CancelTerms.lean) cancels the first-order cost of prescribing the omissions. [RecordBound](ResolvableDesigns/RecordBound.lean) bounds the number of possible leftovers. [GoodRecords](ResolvableDesigns/GoodRecords.lean) proves that at least half of the probability mass remains. [RetainedMasks](ResolvableDesigns/RetainedMasks.lean) conditions once and [MaskParameters](ResolvableDesigns/MaskParameters.lean) checks the order of the parameter choices.

### Local exchanges

[IndependentExchanges](ResolvableDesigns/IndependentExchanges.lean) proves the proposition in §6 for every $k\ge 2$. For any sufficiently large auxiliary set of size $M$, any permitted list of disjoint root pairs outside the set and any forbidden family satisfying (6.1), the proof gives a random linear family of spread $C/M^{k-1}$. Each root occurs exactly once, and every auxiliary point lies in at most $q$ blocks. All simultaneous choices in (6.2) work on the same blocks and the same internal cells. The constants depend only on $k$.

[TileSwitch](ResolvableDesigns/TileSwitch.lean) implements the switches on smaller tiles. Each tile has two parts of size $k-1$ and two single points. At an active tile, adjoining one root to each large part gives two blocks. The two orientations exchange the colours on the large parts while the omissions at the single points stay fixed. [ExchangeTile](ResolvableDesigns/ExchangeTile.lean) gives a path of five omission patterns joining the orientations. Consecutive patterns differ on one whole block. At an inactive tile that block can fill the changing omissions in either pattern.

[PathSections](ResolvableDesigns/PathSections.lean) and [PathChoices](ResolvableDesigns/PathChoices.lean) prove that if at least $(24/5)^m$ of the words on $m$ tiles can be realised, at least $m/12$ positions can independently choose either endpoint, with a single fixed edge at every other position. [TileColour](ResolvableDesigns/TileColour.lean) and [ExchangeExact](ResolvableDesigns/ExchangeExact.lean) check the sets of cells exactly. [RootPlacement](ResolvableDesigns/RootPlacement.lean) assigns distinct active tiles to root pairs. If $m\ge 48$ and the number of pairs and the number of exclusions per pair are each at most $m/48$, the law on assignments has spread $48/m$.

[CleanGround](ResolvableDesigns/CleanGround.lean) samples sets of $2k$ points and controls exclusions at every pair. [CoreLaw](ResolvableDesigns/CoreLaw.lean) uses prescribed omissions to supply the common family and the required number of words in [TileSwitch](ResolvableDesigns/TileSwitch.lean). [SwitchLinear](ResolvableDesigns/SwitchLinear.lean) checks linearity. The two single points keep the omission counts divisible by $k$, so this proof bypasses the separate residue matching in §5.

For the probability bound, [GroupRealisation](ResolvableDesigns/GroupRealisation.lean) groups the extra blocks in a test by their root pair or by their individual closing block. [RealisedBound](ResolvableDesigns/RealisedBound.lean) charges the distinct sets of $2k$ points that must contain the groups. [ForcedLocation](ResolvableDesigns/ForcedLocation.lean) shows that even a single tested block through a root determines the tile assigned to that pair. [JointCost](ResolvableDesigns/JointCost.lean) and [CombineSwitch](ResolvableDesigns/CombineSwitch.lean) combine these bounds with the spread of the common family, allowing its law to depend on the sampled tiles.

### Rectangle decompositions

Section 8 asks for a list fixed before choosing the target matrix. Each rectangle is the difference of the two diagonals of a two-by-two submatrix.

* [IntegralFlow](ResolvableDesigns/IntegralFlow.lean) proves the integral cut criterion by reducing total shortage. [FlowRounding](ResolvableDesigns/FlowRounding.lean) gives rounding with edge-dependent lower and upper bounds. [MatrixSplitting](ResolvableDesigns/MatrixSplitting.lean) splits a balanced integer matrix into balanced layers while preserving its zero pattern.
* [SparseGraph](ResolvableDesigns/SparseGraph.lean) constructs graphs of degree at most 256 from sixteen permutations with eight copies of each edge. [ExpandTrial](ResolvableDesigns/ExpandTrial.lean) bounds the probability of a small image union. [ProductFlow](ResolvableDesigns/ProductFlow.lean) uses the two graphs on the sides of a full product. A matrix bounded by four needs coefficients of magnitude at most eight on pairs of edges.
* [SplitTraffic](ResolvableDesigns/SplitTraffic.lean) divides simultaneous requests between two layers, balancing both sources and destinations. [RoutingLaw](ResolvableDesigns/RoutingLaw.lean) applies this recursively on the binary cube, so the routing is deterministic. [CycleSums](ResolvableDesigns/CycleSums.lean) splits the remaining circulation into local circulations. [GroupRectangles](ResolvableDesigns/GroupRectangles.lean) obtains one set of coefficient bounds for every allowed change on the group indices.
* [BalancedLayers](ResolvableDesigns/BalancedLayers.lean) lifts the group totals to pairs of positions. [BlockProducts](ResolvableDesigns/BlockProducts.lean) decomposes the residual matrix into two families of balanced products with entries of magnitude at most two and four, respectively.

[RectangleList](ResolvableDesigns/RectangleList.lean) proves the combined list theorem for $g=2^m$ groups. The list is represented by a finite set of rectangles with nonnegative integer multiplicities, with both signs available for each copy. [RestrictedProduct](ResolvableDesigns/RestrictedProduct.lean) bounds the contribution from each full product. [LiftPositions](ResolvableDesigns/LiftPositions.lean) uses the same group list at every pair of positions. [PaddedFrame](ResolvableDesigns/PaddedFrame.lean) combines the contributions and also counts the extra occurrence for each marked cell.

[NumberClasses](ResolvableDesigns/NumberClasses.lean) pads the groups using the size of the smallest group. Each number class contains between $g$ and $4g$ real items. [FoldFrame](ResolvableDesigns/FoldFrame.lean) and [FoldCosts](ResolvableDesigns/FoldCosts.lean) sum rows and columns with a common image. This recovers the original matrix, with at most four preimages per item. Writing $d=\lfloor 3pg\rfloor$, the resulting cost per point and opposite number class, or per colour and opposite number class, is at most $16(40(m+1)^3+1048577)d$. Each colour has at most $4100g$ partners in the list.

### Choices on paths

[SwitchStar](ResolvableDesigns/SwitchStar.lean) implements a local choice by interchanging two colours. One central block has a distinguished colour and each arm has its own colour. The chosen arm interchanges its colour with the distinguished block. At each of the other $k-1$ positions a single exchange per arm restores the same cells for every choice. [ChoiceRoots](ResolvableDesigns/ChoiceRoots.lean) handles the prescribed points. [ArmChoices](ResolvableDesigns/ArmChoices.lean) proves both choices for any finite set of arms. One path uses its outer cells and all the others use their middle cells, or one path uses its middle cell and all the others use their outer cells.

[CentralScript](ResolvableDesigns/CentralScript.lean) combines these choices before sampling. [RootAccounting](ResolvableDesigns/RootAccounting.lean) bounds the load at the roots and the number of possible uses of a colour. [ExtraCells](ResolvableDesigns/ExtraCells.lean) and [CentralPositions](ResolvableDesigns/CentralPositions.lean) extend the construction over the sampled points. [ExactReplies](ResolvableDesigns/ExactReplies.lean) recovers the exact covering property from the integer counts of covered cells. [OneReply](ResolvableDesigns/OneReply.lean) and [LocalBounds](ResolvableDesigns/LocalBounds.lean) use one valid reply to bound all multiplicities. At a fixed point the requests must use distinct cells in that reply.

### Routing the choices

[MarkedInputs](ResolvableDesigns/MarkedInputs.lean) supplies the path for each actual marked cell. [PathCycle](ResolvableDesigns/PathCycle.lean) treats the four paths of a rectangle together. [Copies](ResolvableDesigns/Copies.lean) uses $2m$ copies of a rectangle with cost $m$. For a coefficient $w$ the positive pattern is used on $m+w$ of them. [InitialBalance](ResolvableDesigns/InitialBalance.lean) proves that the change at every index is zero after including the actual cells. The number of paths in each state at that index is independent of the target.

[ChoiceDiagram](ResolvableDesigns/ChoiceDiagram.lean) replaces the permutation network of §9 by a bounded-degree graph. Put two places on every edge, initially one assigned to each endpoint. Moving one place along an edge realises a signed unit of flow. [BinaryRoutes](ResolvableDesigns/BinaryRoutes.lean) and [FixedAllocation](ResolvableDesigns/FixedAllocation.lean) use the expansion estimate from §8 to keep the total allocation at each vertex fixed. [Connections](ResolvableDesigns/Connections.lean) turns the allocation into a matching. [DiagramChoice](ResolvableDesigns/DiagramChoice.lean) proves that exactly one arm is selected on the left and exactly one omitted on the right.

[Synchronized](ResolvableDesigns/Synchronized.lean) implements both ends of every internal path. [DiagramPaths](ResolvableDesigns/DiagramPaths.lean) bounds the number of private colours by $263427$ times the number of input paths. [ConnectionCosts](ResolvableDesigns/ConnectionCosts.lean) bounds the load in each colour. [FreshRows](ResolvableDesigns/FreshRows.lean) records the remaining point choices by listing their required colours.

### Placing the paths

[CellSymbols](ResolvableDesigns/CellSymbols.lean) and [SymbolCount](ResolvableDesigns/SymbolCount.lean) index the paths at all the cells together. [AllCells](ResolvableDesigns/AllCells.lean) proves the exact identity for the cells covered, for each choice of target. [WholeDemand](ResolvableDesigns/WholeDemand.lean) bounds the total use of a colour by adding the contributions from the input paths and the routing graphs.

[PartnerClasses](ResolvableDesigns/PartnerClasses.lean) bounds the number of possible partners of a colour independently of $n$. [LocalWidths](ResolvableDesigns/LocalWidths.lean) uses the incidence bounds of the rectangle list to control the demand in each number class. [AssignColours](ResolvableDesigns/AssignColours.lean) chooses private colours within the appropriate classes, and [AssignPoints](ResolvableDesigns/AssignPoints.lean) assigns auxiliary points while keeping the required cells free. [PlaceAllPaths](ResolvableDesigns/PlaceAllPaths.lean) checks the load bounds on every row and column.

[FiniteConstruction](ResolvableDesigns/FiniteConstruction.lean) combines the choices for all targets. [CubeGrid](ResolvableDesigns/CubeGrid.lean) takes $g=2^j$ groups and density $p=1/j^4$. The rectangle bound grows cubically in $j$ after dividing by $\lfloor 3pg\rfloor$. Hence its cost divided by $g$ tends to zero. [ThinGrid](ResolvableDesigns/ThinGrid.lean) fixes $j$ before taking $n$ sufficiently large.

### Sampling central blocks

[CentralPattern](ResolvableDesigns/CentralPattern.lean) fixes one root for each central block, including those for which the manuscript samples every point. The pattern bounds the number of blocks with any given root, the number involving any given colour and the number of reserved cells in each column. [CentralLoss](ResolvableDesigns/CentralLoss.lean) and [CentralRoom](ResolvableDesigns/CentralRoom.lean) count the legal choices through a root after previous placements. [CentralState](ResolvableDesigns/CentralState.lean) leaves room for all later roots. [CentralDraw](ResolvableDesigns/CentralDraw.lean) bounds the probability of including a prescribed family of blocks. For each tested block only its own $k$ points can be roots.

### Grouping the exchange requests

[RequestLaw](ResolvableDesigns/RequestLaw.lean) chooses a positive density tolerance before the bound on the number of colour partners and the bound on repeated uses of a point-colour pair. Subject to these bounds, the same packing implements every compatible choice of the requested exchanges.

* [RequestSplit](ResolvableDesigns/RequestSplit.lean) groups the requests separately for each ordered colour pair. With multiplicity at most $d$, at most $2d$ groups are excluded by the two roots of the next request. [RequestCapacity](ResolvableDesigns/RequestCapacity.lean) counts full groups separately.
* [HelperColours](ResolvableDesigns/HelperColours.lean) takes helper colours from a cyclic interval starting at the first requested colour. [PrimaryLoad](ResolvableDesigns/PrimaryLoad.lean) and [RequestSchedule](ResolvableDesigns/RequestSchedule.lean) bound the resulting loads. Each colour draws on the primary loads of at most $q+1$ colours.
* [ExchangeReplies](ResolvableDesigns/ExchangeReplies.lean) shows that grouping the requests preserves all compatible choices and the precise set of cells they cover.

### Sampling all batches of exchanges

[ScheduleLaw](ResolvableDesigns/ScheduleLaw.lean) proves a sampling theorem for the batches in §§10 and 13. A schedule fixes the root pairs, the two colours to be exchanged and the helper colours for each batch. [ScheduleBudget](ResolvableDesigns/ScheduleBudget.lean) states the bounds on this schedule, the reserved cells, the previous packing and the forbidden family. Under these hypotheses the construction gives a random extension of spread at most $\epsilon/n^{k-t}$ and maximum point degree at most $\epsilon n^{t-1}$. The schedule tolerance is chosen before the fraction $a$ of points to be sampled in each batch. [BatchColours](ResolvableDesigns/BatchColours.lean) proves that every compatible simultaneous choice of the exchanges can be realised on those same blocks with a common set of additional cells.

* [ProductMoment](ResolvableDesigns/ProductMoment.lean) and [ProductTails](ResolvableDesigns/ProductTails.lean) prove a bounded differences estimate for independent finite experiments. [RandomLink](ResolvableDesigns/RandomLink.lean) applies it to each forbidden link. [AuxiliaryLaw](ResolvableDesigns/AuxiliaryLaw.lean) samples points independently, conditions on the link and size tests, and takes a subset of size $\lfloor an\rfloor$. A prescribed set of $j$ points is included with probability at most $(8a)^j$.
* [AvailableRows](ResolvableDesigns/AvailableRows.lean) counts points excluded by roots, past reservations and the cap on internal uses. [ForbiddenDegree](ResolvableDesigns/ForbiddenDegree.lean) bounds the loss from rows already covered. [ExchangeEntry](ResolvableDesigns/ExchangeEntry.lean) then applies the independent exchanges proposition. [BatchProgress](ResolvableDesigns/BatchProgress.lean) checks that the new blocks preserve the packing and respect all earlier reservations.
* [JournalLaw](ResolvableDesigns/JournalLaw.lean) bounds joint tests on points and on blocks when every move can depend on earlier choices. [VisitTests](ResolvableDesigns/VisitTests.lean) proves the simultaneous visit estimates for all sets of at most $k$ points, with or without a prescribed root. [AdaptiveBatches](ResolvableDesigns/AdaptiveBatches.lean) uses the assignment count of §13 and retains at least half the probability mass. [BatchPrice](ResolvableDesigns/BatchPrice.lean) shows how the powers of $a$ cancel.
* [DegreeTail](ResolvableDesigns/DegreeTail.lean) obtains a small maximum $(t-1)$-degree directly from a sufficiently small spread coefficient. This estimate can be applied after combining the central blocks and the batches.

### Spare cells

[SpareArrays](ResolvableDesigns/SpareArrays.lean) proves the array construction in §7 with explicit tolerances. The point groups and colour groups have sizes between half and twice their respective averages. [CyclicArray](ResolvableDesigns/CyclicArray.lean) assigns a mark to each sum of group indices modulo $g$. The two marks give disjoint boards $Y$ and $Z$. [PatternBound](ResolvableDesigns/PatternBound.lean) controls intersections, and [PointGroups](ResolvableDesigns/PointGroups.lean) and [GroupQuota](ResolvableDesigns/GroupQuota.lean) give the point groups and the subset of $Z$ whose row counts are the reserve degrees.

[RichLists](ResolvableDesigns/RichLists.lean) collects the list and intersection estimates. [StableSlack](ResolvableDesigns/StableSlack.lean) checks that enough capacity survives the correction steps. [Correctable](ResolvableDesigns/Correctable.lean) verifies the integer bounds including rounding. Given a flexible extension, [BoardComplement](ResolvableDesigns/BoardComplement.lean) and [RestDensity](ResolvableDesigns/RestDensity.lean) prove the exact balance and density conditions on the main board. [CompletedBoard](ResolvableDesigns/CompletedBoard.lean) combines these facts before any completion is chosen.

### Colouring an arbitrary completion

[AlmostColour](ResolvableDesigns/AlmostColour.lean) proves the conclusion of §11 under the balance and density bounds [`LargeBoard`](ResolvableDesigns/DenseBoard.lean). The permitted proportion of holes can be any fixed positive number at most one. The order cutoff is uniform over the choices of array and completion.

[PairBalance](ResolvableDesigns/PairBalance.lean) counts the blocks through any pair of points. [CellCorrection](ResolvableDesigns/CellCorrection.lean) defines the linear correction on matrices supported on the available cells and summing to zero at each point. [CellError](ResolvableDesigns/CellError.lean) compares it with the operator on the entire design. The common term in each column is bounded by summing down the column. [CellInverse](ResolvableDesigns/CellInverse.lean) obtains surjectivity in finite dimension. [CellWeights](ResolvableDesigns/CellWeights.lean) proves positivity and both exact sum identities.

[WeightedGraph](ResolvableDesigns/WeightedGraph.lean) tracks the weight at each vertex by testing the other vertices in its incident edges. This test is defined even after the vertex itself is removed. [EdgeLoss](ResolvableDesigns/EdgeLoss.lean) bounds the error from multiple intersections using the pair weights. [MeanLoss](ResolvableDesigns/MeanLoss.lean) applies the same calculation to every tracked family. The greedy process allows an empty step. [ExpLoss](ResolvableDesigns/ExpLoss.lean) and [Tracking](ResolvableDesigns/Tracking.lean) control both signs of every deviation by an exponential moment estimate. [PotentialRun](ResolvableDesigns/PotentialRun.lean) conditions on the successful runs once, retaining the probability bound for any set of prescribed edges.

[TrackSets](ResolvableDesigns/TrackSets.lean) treats rows and columns with different normalisations. [MatchScale](ResolvableDesigns/MatchScale.lean) permits polynomially many tests. [ColourEdges](ResolvableDesigns/ColourEdges.lean) gives one vertex to each block and each available cell. An edge consists of a block and the cells used by assigning it a particular colour. [ColourPairs](ResolvableDesigns/ColourPairs.lean) bounds every weighted codegree. [MatchedPaint](ResolvableDesigns/MatchedPaint.lean) recovers a proper partial colouring with the chosen block–colour pairs. The resulting partial matching feeds into [NearColouring](ResolvableDesigns/NearColouring.lean).

### Completing a resolution

The proof of the count only needs to record colours outside the prepared packing. [Tickets](ResolvableDesigns/Tickets.lean) shows that after these colours have been chosen, any valid deterministic completion suffices. This permits a different final correction from §12 of the manuscript.

[PatchTasks](ResolvableDesigns/PatchTasks.lean) treats uncovered cells and uncoloured blocks together. A cell is covered by a reserve block and an uncoloured block uses a colour available at all its points. A chosen block and colour determine the request they answered. [PatchDraw](ResolvableDesigns/PatchDraw.lean) uses this uniqueness to bound joint probabilities. [PatchOutput](ResolvableDesigns/PatchOutput.lean) bounds the loss of spare cells in each row and column.

[Provision](ResolvableDesigns/Provision.lean) specifies bounds to check before a completion is known. At each point [HoleSizes](ResolvableDesigns/HoleSizes.lean) equates the number of uncoloured blocks through it with the number of uncovered cells in its row. [StableBounds](ResolvableDesigns/StableBounds.lean) shows that the lists remaining after the greedy choices still meet the hypotheses of the quota argument below. [PatchFinish](ResolvableDesigns/PatchFinish.lean) combines these steps.

[QuotaScale](ResolvableDesigns/QuotaScale.lean) proves a list-colouring theorem for exact colour quotas under explicit bounds on list sizes, overlaps and conflicts. [QuotaReach](ResolvableDesigns/QuotaReach.lean) and [QuotaCut](ResolvableDesigns/QuotaCut.lean) start with a largest partial colouring. A colour is reachable if we can make room there by moving blocks among reachable colours. An uncoloured block would force a set of reachable colours with every move into that set blocked. [QuotaSides](ResolvableDesigns/QuotaSides.lean) bounds the number of list incidences across this cut. [QuotaPairs](ResolvableDesigns/QuotaPairs.lean) uses the pairwise list intersections to contradict that bound.

[ReserveColour](ResolvableDesigns/ReserveColour.lean) applies this argument to blocks that conflict when they share a point. [LastCells](ResolvableDesigns/LastCells.lean) obtains the required row counts from the design degrees. [QuotaFinish](ResolvableDesigns/QuotaFinish.lean) then applies [the exchange property](ResolvableDesigns/Flexible.lean) to the remaining cells. The hypothesis [`Ready`](ResolvableDesigns/QuotaFinish.lean) includes the list bounds from the preceding stages. The probability bound for the resulting resolution follows from the partial matching and the greedy colouring of the remaining blocks outside the packing.

### Corollary 3

[Binomial](ResolvableDesigns/Binomial.lean) uses a one-stage schedule to identify the event at every prefix. The flag `strong` in `Contains` distinguishes existence of a resolvable design from existence with the additional resolution count for $t\ge 2$. The same host tolerance works for both.

[Window](ResolvableDesigns/Window.lean) states the uniform approximation by $\exp(-\Psi(p))$ and the complete-host limit $\exp(-e^{-x})$ for $k\mid n$ and admissible index. [NoDeficiency](ResolvableDesigns/NoDeficiency.lean) and [Critical](ResolvableDesigns/Critical.lean) supply the probability estimates. These modules include local proofs of the common calculations so the only Paper I import stays `OrdinaryDesigns.Shared`.

[ThresholdScale](ResolvableDesigns/ThresholdScale.lean) proves $\log N/B\sim t\,d!\log n/n^d$. [Threshold](ResolvableDesigns/Threshold.lean) proves convergence to zero and one on the two sides of any fixed relative window by monotonicity in $p$. [CorollaryThree](ResolvableDesigns/CorollaryThree.lean) assembles these statements from Theorem 1 alone.

## Building and checking

[The Lake configuration](lakefile.toml) pins [Paper I](https://github.com/methuku-git-hub/ordinary-designs-lean/tree/e4a4edc70aa6726e2ad593f347c168ab0da0a26c) as a Git dependency. With the pinned Lean toolchain and access to both repositories, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v ResolvableDesigns OrdinaryDesigns.Shared ResolvableSolution
lake env python3 scripts/check_challenge.py
lake comparator
```

[ResolvableChallenge.lean](ResolvableChallenge.lean) is an independent statement snapshot containing three intentional comparison holes. The script checks the snapshot against the pinned Git source. It also checks that Lake resolves both comparison modules in this repository. Their names are distinct from Paper I’s comparison modules. The snapshot spells out the natural-number lattice instance in `delta` because the real-power import would otherwise select a different term. The comparison checks that the resulting definitions agree, including (2.1) and (2.2). No proof imports the challenge. The [Palomar submission guide](https://palomar-registry.org/how-to-submit) explains the separate import rules for the challenge and the solution.

The targets are Proposition 2, Theorem 1 assuming Lemma I.2, and Corollary 3 assuming Theorem 1. The separate build of [WithPaperI](#using-the-proof-from-paper-i) checks the unconditional results without adding Paper I’s proof to the default comparison. The local comparator uses the Lean kernel and NanoDa with the sandbox disabled. This does not establish a hosted verification time.

## Formalization and review

Abhishek Methuku is the formalizer and maintainer of this Lean project. The authors of the mathematical paper are Dong Yeap Kang, Hyunwoo Lee and Abhishek Methuku.

OpenAI Codex developed the Lean proofs from the supplied English manuscript under human direction, compared the statements, ran local checks and prepared this guide. The proofs of local exchanges, routing and the final correction use alternative arguments, as described above. Independent human review of the correspondence with the manuscript has not been recorded.

The Lean code is released under the [Apache License 2.0](LICENSE). [Project metadata](formalization.yaml) records the mathematical sources, the scope of the formalization and the role of automation. Local checks are separate from [Palomar verification](https://palomar-registry.org/how-to-submit).
