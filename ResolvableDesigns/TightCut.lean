module

public import ResolvableDesigns.FlowMoves
import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section
namespace Designs.Resolvable.Routing.Graph
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E]
variable {G : Graph V E} {s : Finset V} {x y v : V} {i : E} {f g l u : E → ℤ} {b : V → ℤ}
variable [Fintype V]

theorem max_reach (G : Graph V E) (a : Inside l u f) (x : V) :
    ∃ s, x ∈ s ∧ G.Reach l u f x s ∧
      (∀ i, G.start i ∈ s → G.stop i ∉ s → f i = u i) ∧
      (∀ i, G.stop i ∈ s → G.start i ∉ s → f i = l i) := by
  let A := univ.filter fun s : Finset V => x ∈ s ∧ G.Reach l u f x s
  have ne : A.Nonempty := ⟨{x},mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,G.begin_reach a x⟩⟩
  obtain ⟨s,v,w⟩ := exists_max_image A Finset.card ne
  obtain ⟨p,h⟩ := (mem_filter.mp v).2
  have z (y) (m : y ∉ s) (b : G.Reach l u f x (insert y s)) : False := by
    have e := w _ (mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem p,b⟩)
    rw [card_insert_of_notMem m] at e
    omega
  refine ⟨s,p,h,?_,?_⟩
  · intro i j k
    exact le_antisymm (a i).2 (le_of_not_gt fun l => z _ k (h.more (i := i) j k
      (a := 1) (Or.inl ⟨rfl,rfl,rfl,l⟩)))
  · intro i j k
    exact le_antisymm (le_of_not_gt fun l => z _ k (h.more (i := i) j k
      (a := -1) (Or.inr ⟨rfl,rfl,rfl,l⟩))) (a i).1

theorem tight (G : Graph V E) (a : Inside l u f) (x : V) :
    ∃ s, x ∈ s ∧ G.Reach l u f x s ∧ ∑ v ∈ s, G.div f v = G.cut l u s := by
  obtain ⟨s,p,g,out,inn⟩ := G.max_reach a x
  refine ⟨s,p,g,?_⟩
  rw [net,cut]
  apply sum_congr rfl
  intro i _
  split_ifs with h k k
  · omega
  · have := out i h k
    omega
  · have := inn i k h
    omega
  · omega

theorem move (h : G.Covers l u b) (a : Inside l u f) (low : G.div f x < b x) :
    ∃ y, b y < G.div f y ∧ ∃ g, Inside l u g ∧
      ∀ v, G.div g v = G.div f v + unit x v - unit y v := by
  obtain ⟨s,p,r,e⟩ := G.tight a x
  have z : ∃ y ∈ s, b y < G.div f y := by
    by_contra! no
    exact (sum_lt_sum no ⟨x,p,low⟩).not_ge ((h s).trans_eq e.symm)
  obtain ⟨y,m,l⟩ := z
  obtain ⟨g,w,_,k⟩ := r y m
  exact ⟨y,l,g,w,k⟩

end
end Designs.Resolvable.Routing.Graph
