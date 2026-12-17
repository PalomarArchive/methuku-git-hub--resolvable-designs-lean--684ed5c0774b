module

public import ResolvableDesigns.TheoremOne
public import ResolvableDesigns.CorollaryThree

public section
namespace Designs.Resolvable

/-- Paper II, Section 2.2, conditional schedule statement for strength at least two. -/
theorem applyLemmaI2 : Prescribing → ScheduledResolutions := scheduled_of_prescribing

/-- Paper II, Theorem 1 from its two stated inputs. -/
theorem theoremOne : Prescribing → PropositionTwo → ResolvableMain :=
  main_of_prescribing_and_forcing

/-- Paper II, Corollary 3, assuming only Theorem 1. -/
theorem corollaryThree : ResolvableMain → Window ∧ SharpThreshold :=
  corollary_of_main

end Designs.Resolvable
