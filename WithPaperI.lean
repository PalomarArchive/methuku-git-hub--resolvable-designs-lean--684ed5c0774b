module

public import ResolvableSolution
public import OrdinaryDesigns.LemmaTwo

public section
namespace Designs.Resolvable

/-- Paper II, Theorem 1 with the proof of Lemma I.2 from the pinned dependency. -/
theorem resolvable : ResolvableMain := theoremOne Designs.lemmaTwo

/-- Paper II, Corollary 3 with all inputs discharged. -/
theorem window_and_threshold : Window ∧ SharpThreshold := corollaryThree resolvable

end Designs.Resolvable
