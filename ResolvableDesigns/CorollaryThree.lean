module

public import ResolvableDesigns.NoDeficiency
public import ResolvableDesigns.Threshold

@[expose] public section
namespace Designs.Resolvable
open Filter Topology Real Finset
open scoped Classical
noncomputable section

variable {k t h v : ℕ}


/-- The threshold assertion of Paper II, Corollary 3. -/
def SharpThreshold : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    Tendsto (fun n => scale k t n / elementaryScale k t n) atTop (𝓝 1) ∧
    ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ strong : Bool,
      Crossing k t h (fun n v => k ∣ n ∧ Admissible n k t v)
        (fun v => Contains t v γ strong)

theorem sharp_of_window (win : Window) : SharpThreshold := by
  intro k t h hk ht hh
  refine ⟨scale_ratio hk ht,?_⟩
  intro γ hg hg' strong
  obtain ⟨_,_,_,both⟩ := win k t h hk ht hh γ hg hg'
  apply crossing_of_limit hk ht
  · rintro n v G H inc ⟨D,sub,good⟩
    exact ⟨D,sub.trans inc,good⟩
  intro x ε he
  obtain ⟨n₀,a⟩ := (both strong).2 x ε he
  exact ⟨n₀,fun n hn v hv vh valid => a n hn valid.1 v hv vh valid.2⟩

/-- Both interpretations of the event follow from the same theorem on
ordered prefixes. -/
theorem corollary_of_main (main : ResolvableMain) : Window ∧ SharpThreshold := by
  have win := window_of_estimates main no_deficiency critical_mean
  exact ⟨win,sharp_of_window win⟩

end
end Designs.Resolvable
