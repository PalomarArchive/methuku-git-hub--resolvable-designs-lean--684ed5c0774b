module

public import ResolvableDesigns.WeightedSets

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {V β : Type} [DecidableEq V] {b : ℕ} {c : ℝ}

structure Graph (V β : Type) where
  U : Finset V
  E : Finset β
  pts : β → Finset V
  w : β → ℝ

namespace Graph
variable {H : Graph V β} {M : Finset β} {A T : Finset V} {v : V}

def edges (H : Graph V β) (A : Finset V) := H.E.filter fun f => H.pts f ⊆ A
def incident (H : Graph V β) (A : Finset V) (x : V) :=
  (H.edges A).filter fun f => x ∈ H.pts f
def through (H : Graph V β) (A : Finset V) (x : V) := ∑ f ∈ H.incident A x, H.w f
def codeg (H : Graph V β) (x y : V) :=
  ∑ f ∈ H.E with x ∈ H.pts f ∧ y ∈ H.pts f, H.w f

structure Unit (H : Graph V β) (b : ℕ) (c : ℝ) : Prop where
  size : ∀ f ∈ H.E, (H.pts f).card = b
  sub : ∀ f ∈ H.E, H.pts f ⊆ H.U
  pos : ∀ f ∈ H.E, 0 < H.w f
  total : ∀ x ∈ H.U, (∑ f ∈ H.E with x ∈ H.pts f, H.w f) = 1
  pair : ∀ x y, x ≠ y → H.codeg x y ≤ c

/-- Track even after x is deleted. Only the other points in an incident
edge determine whether its weight is counted. -/
def link (H : Graph V β) (b : ℕ) (x : V) : Sets V where
  ι := β
  index := H.E.filter fun f => x ∈ H.pts f
  pts f := (H.pts f).erase x
  w := H.w
  rank := b-1

theorem Unit.mass (a : H.Unit b c) (h : v ∈ H.U) : (H.link b v).mass = 1 := a.total v h

theorem Unit.test (a : H.Unit b c) (hc : 0 ≤ c) (hv : v ∈ H.U) :
    (H.link b v).Test H.U b c := by
  have mem (f : β) (hf : f ∈ H.E.filter (fun f => v ∈ H.pts f)) : f ∈ H.E ∧ v ∈ H.pts f := mem_filter.mp hf
  refine ⟨Nat.sub_le _ _,?_,?_,?_,?_,(a.mass hv).le⟩
  · intro f hf
    change f ∈ H.E.filter (fun f => v ∈ H.pts f) at hf
    obtain ⟨g,m⟩ := mem f hf
    exact (card_erase_of_mem m).trans (congrArg (·-1) (a.size f g))
  · intro f hf
    change f ∈ H.E.filter (fun f => v ∈ H.pts f) at hf
    exact (erase_subset _ _).trans (a.sub f (mem f hf).1)
  · intro f hf
    change f ∈ H.E.filter (fun f => v ∈ H.pts f) at hf
    exact (a.pos f (mem f hf).1).le
  · intro y
    change (∑ f ∈ H.E.filter (fun f => v ∈ H.pts f) with
      y ∈ (H.pts f).erase v, H.w f) ≤ c
    by_cases e : v = y
    · subst y
      simpa using hc
    · rw [filter_filter]
      refine le_trans ?_ (a.pair v y e)
      unfold codeg
      apply le_of_eq
      apply sum_congr _ (fun _ _ => rfl)
      exact filter_congr fun f _ => and_congr_right fun _ =>
        ⟨mem_of_mem_erase,fun h => mem_erase.mpr ⟨Ne.symm e,h⟩⟩

theorem link_value (H : Graph V β) (b : ℕ) (mem : v ∈ A) :
    (H.link b v).value A = H.through A v := by
  have eq : (H.link b v).alive A = H.incident A v := by
    change ((H.E.filter fun f => v ∈ H.pts f).filter fun f => (H.pts f).erase v ⊆ A) = _
    ext f
    simp only [incident,edges,mem_filter]
    refine ⟨fun ⟨⟨e,h⟩,s⟩ => ⟨⟨e,?_⟩,h⟩,fun ⟨⟨e,h⟩,s⟩ =>
      ⟨⟨e,s⟩,(erase_subset _ _).trans h⟩⟩
    intro x hx
    by_cases ne : x = v
    · exact ne.symm ▸ mem
    · exact s (mem_erase.mpr ⟨ne,hx⟩)
  rw [Sets.value,eq]
  rfl

end Graph

end
end Designs.Resolvable.Nibble
