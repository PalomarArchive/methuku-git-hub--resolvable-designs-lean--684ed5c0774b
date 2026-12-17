module

public import ResolvableDesigns.MatchScale
public import ResolvableDesigns.DenseBoard
public import ResolvableDesigns.NearColouring

@[expose] public section
namespace Designs.Resolvable.Colour
open Finset Designs.Resolvable.Patch Designs.Resolvable.Greedy
open Designs.Resolvable.Fractional Designs.Resolvable.Nibble
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k} {P R : Family n k}
  {p : Weights n k r} {G : Record n k r} {j : Fin r}

abbrev Vertex (n k r : ℕ) := Face n k ⊕ (Fin n × Fin r)
abbrev Edge (n k r : ℕ) := Face n k × Fin r

def points (e : Edge n k r) : Finset (Vertex n k r) :=
  ({e.1} : Family n k).disjSum (e.1.val.image fun x => (x,e.2))

@[simp] theorem block_mem (e : Edge n k r) :
    Sum.inl T ∈ points e ↔ T = e.1 := by simp [points]

@[simp] theorem cell_mem (e : Edge n k r) :
    Sum.inr (x,i) ∈ points e ↔ x ∈ e.1.val ∧ i = e.2 := by
  simp [points,eq_comm]

theorem point_size (e : Edge n k r) : (points e).card = k+1 := by
  rw [points,card_disjSum,card_singleton,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
    e.1.property,add_comm]

def boardCells (B : Board n r) : Finset (Fin n × Fin r) :=
  univ.filter fun z => z.1 ∈ B z.2

def graph (A : Family n k) (B : Board n r) (p : Weights n k r) :
    Graph (Vertex n k r) (Edge n k r) where
  U := A.disjSum (boardCells B)
  E := univ.filter fun z => z.1 ∈ A ∧ z.2 ∈ palette B z.1
  pts := points
  w z := p z.1 z.2

@[simp] theorem edge {e : Edge n k r} :
    e ∈ (graph A B p).E ↔ e.1 ∈ A ∧ e.2 ∈ palette B e.1 := by simp [graph]

theorem points_sub (e : Edge n k r) (he : e ∈ (graph A B p).E) :
    points e ⊆ (graph A B p).U := by
  obtain ⟨a,b⟩ := edge.mp he
  rintro (T|⟨x,i⟩) h
  · rw [(block_mem _).mp h]
    exact inl_mem_disjSum.mpr a
  · obtain ⟨m,rfl⟩ := cell_mem e |>.mp h
    exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp b).2 m⟩)

theorem unit_total (w : UnitWeights A B p) :
    ∀ z ∈ (graph A B p).U,
      (∑ e ∈ (graph A B p).E with z ∈ points e, (graph A B p).w e) = 1 := by
  rintro (T|⟨x,i⟩) m
  · have g : T ∈ A := inl_mem_disjSum.mp m
    refine Eq.trans ?_ (w.blocks T g)
    refine sum_bij' (fun e _ => e.2) (fun i _ => (T,i)) ?_ ?_ ?_ ?_ ?_
    · intro e h
      obtain ⟨he,mem⟩ := mem_filter.mp h
      rw [(block_mem e).mp mem]
      exact (edge.mp he).2
    · exact fun j hj => mem_filter.mpr ⟨edge.mpr ⟨g,hj⟩,(block_mem _).mpr rfl⟩
    · exact fun e h => Prod.ext ((block_mem _).mp (mem_filter.mp h).2) rfl
    · exact fun _ _ => rfl
    · intro e h
      rw [(block_mem e).mp (mem_filter.mp h).2]
      rfl
  · have g : x ∈ B i := (mem_filter.mp (inr_mem_disjSum.mp m)).2
    refine Eq.trans ?_ (w.cells i x g)
    unfold mass
    refine sum_bij' (fun e _ => e.1) (fun T _ => (T,i)) ?_ ?_ ?_ ?_ ?_
    · intro e h
      obtain ⟨he,mem⟩ := mem_filter.mp h
      obtain ⟨u,v⟩ := (cell_mem e).mp mem
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(edge.mp he).1,u⟩,v.symm ▸ (edge.mp he).2⟩
    · intro T ht
      obtain ⟨u,v,q⟩ := live_mem ht
      exact mem_filter.mpr ⟨edge.mpr ⟨u,q⟩,(cell_mem _).mpr ⟨v,rfl⟩⟩
    · exact fun e h => Prod.ext rfl (((cell_mem e).mp (mem_filter.mp h).2).2)
    · exact fun _ _ => rfl
    · intro e h
      rw [((cell_mem e).mp (mem_filter.mp h).2).2]
      rfl

end
end Designs.Resolvable.Colour
