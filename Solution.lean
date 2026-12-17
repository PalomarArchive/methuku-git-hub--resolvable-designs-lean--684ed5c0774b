module

public import ResolvableDesigns.ThinGrid
public import ResolvableDesigns.TheoremOne
public import ResolvableDesigns.CorollaryThree

public section
namespace Designs.Resolvable

/-- Paper II, Section 2.2, conditional schedule statement for strength at least two. -/
theorem applyLemmaI2 : Prescribing → ScheduledResolutions := scheduled_of_prescribing

/-- Paper II, Proposition 2. The packing works for every completion. -/
theorem propositionTwo : PropositionTwo := Layout.propositionTwo

/-- Paper II, Theorem 1. The only input from Paper I is Lemma 2. -/
theorem theoremOne : Prescribing → ResolvableMain :=
  fun lemmaI2 => main_of_prescribing_and_forcing lemmaI2 propositionTwo

/-- Paper II, Corollary 3, assuming only Theorem 1. -/
theorem corollaryThree : ResolvableMain → Window ∧ SharpThreshold :=
  corollary_of_main

end Designs.Resolvable
