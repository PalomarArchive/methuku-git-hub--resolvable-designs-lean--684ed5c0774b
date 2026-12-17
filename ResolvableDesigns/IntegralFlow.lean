module

public import ResolvableDesigns.TightCut

@[expose] public section
namespace Designs.Resolvable.Routing.Graph
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E]
variable {G : Graph V E} {s : Finset V} {x y v : V} {i : E} {f g l u : E → ℤ} {b : V → ℤ}
variable [Fintype V]

def shortage (G : Graph V E) (f : E → ℤ) (b : V → ℤ) :=
  ∑ v, (b v - G.div f v).toNat

theorem decreases (low : G.div f x < b x) (high : b y < G.div f y)
    (z : ∀ v, G.div g v = G.div f v + unit x v - unit y v) :
    G.shortage g b < G.shortage f b := by
  have ne : x ≠ y := by rintro rfl;omega
  apply sum_lt_sum
  · intro v _
    rw [z,unit,unit]
    split_ifs with h e e
    · omega
    · omega
    · subst v;omega
    · omega
  · refine ⟨x,mem_univ _,?_⟩
    rw [z,unit,unit,ite_eq_left rfl,ite_eq_right ne]
    omega

theorem restore (h : G.Covers l u b) (bal : ∑ v, b v = 0)
    {f : E → ℤ} (a : Inside l u f) :
    ∃ g, Inside l u g ∧ G.div g = b := by
  by_cases e : ∃ v, G.div f v < b v
  · obtain ⟨x,p⟩ := e
    obtain ⟨y,w,g,z,r⟩ := move h a p
    have := decreases p w r
    exact restore h bal z
  · push Not at e
    refine ⟨f,a,?_⟩
    funext v
    refine le_antisymm (le_of_not_gt fun z => ?_) (e v)
    have s := sum_lt_sum (s := univ) (fun i _ => e i) ⟨v,mem_univ _,z⟩
    rw [bal,total] at s
    exact lt_irrefl _ s
termination_by G.shortage f b

/-- Cut criterion for integral signed flows with lower and upper
capacities. The witness is obtained by reducing the total shortage. -/
theorem integral (h : G.Covers l u b) (bal : ∑ v, b v = 0)
    (le : ∀ i, l i ≤ u i) :
    ∃ g, Inside l u g ∧ G.div g = b :=
  restore h bal (f := l) (fun i => ⟨le_rfl,le i⟩)

end
end Designs.Resolvable.Routing.Graph
