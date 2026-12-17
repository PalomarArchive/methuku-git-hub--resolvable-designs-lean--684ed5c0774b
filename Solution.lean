module

public import ResolvableDesigns.TheoremOne

public section
namespace Designs.Resolvable

/-- Paper II, Section 2.2, conditional schedule statement for strength at least two. -/
theorem applyLemmaI2 : Prescribing → ScheduledResolutions := scheduled_of_prescribing

/-- Paper II, Theorem 1 from its two stated inputs. -/
theorem theoremOne : Prescribing → PropositionTwo → ResolvableMain :=
  main_of_prescribing_and_forcing

end Designs.Resolvable
