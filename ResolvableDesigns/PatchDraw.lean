module

public import ResolvableDesigns.FillHole

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u v a d s l : ℕ} {z : Face n k × Fin r}

/-- Simultaneously fill all holes and colour all remaining ordinary blocks.
Each recorded choice identifies its request, so every set of tested choices
has the joint bound from the smallest menu. -/
theorem Supply.draw (p : Supply H Y R E b c u v a s d l) :
    ∃ g : Draw (Record n k r), g.Spread (l : ℝ)⁻¹ ∧
      ∀ j, State H Y R E b c ∅ (g.value j) := by
  refine requests (demands H E) (menu R Y) (unique p.away p.dis)
    (State H Y R E b c) (start _ _ _ _ _ _) (by positivity) ?_
  intro S sub G h t ht
  have good : ∃ A ⊆ menu R Y t, l ≤ A.card ∧ ∀ z ∈ A, Safe G b c t z := by
    rcases t with ⟨x,i⟩|T
    · exact p.for_hole h sub ht
    · exact p.for_block h sub ht
  obtain ⟨A,inc,size,safe⟩ := good
  exact ⟨A,inc,card_pos.mp (p.lp.trans_le size),
    (by simpa using one_div_le_one_div_of_le (Nat.cast_pos.mpr p.lp : (0 : ℝ) < l) (Nat.cast_le.mpr size)),
    fun z hz => h.advance sub ht (inc hz) (safe z hz)⟩

def selected (G : Record n k r) := G.image Prod.fst

theorem State.paint (h : State H Y R E b c S G) :
    Paint (selected G) (H ⊔ Y) (given G) := by
  constructor
  · ext T
    constructor
    · intro m
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp m
      exact mem_image_of_mem _ (given_mem.mp hi)
    · intro m
      obtain ⟨⟨U,i⟩,a,e⟩ := mem_image.mp m
      change U = T at e
      subst U
      exact mem_biUnion.mpr ⟨i,mem_univ _,given_mem.mpr a⟩
  · intro i j T m e
    by_contra ne
    exact (h.proper _ (given_mem.mp m) _ (given_mem.mp e)
      (fun a => ne (congrArg Prod.snd a))).1 rfl
  · intro i T m U e ne
    exact (h.proper _ (given_mem.mp m) _ (given_mem.mp e)
      (fun a => ne (congrArg Prod.fst a))).2 rfl
  · intro i T m
    obtain ⟨⟨x,j⟩|U,hu,a⟩ := mem_biUnion.mp (h.legal (given_mem.mp m))
    · obtain ⟨u,rfl⟩ := menu_hole.mp a
      intro y hy
      by_cases e : y = x
      · subst y
        exact mem_union.mpr (Or.inl (hole.mp (mem_sdiff.mp hu).1))
      exact mem_union.mpr (Or.inr ((mem_filter.mp u).2.2 (mem_erase.mpr ⟨e,hy⟩)))
    · obtain ⟨ha,rfl⟩ := menu_block.mp a
      exact fun _ hy => mem_union.mpr (Or.inr ((mem_filter.mp ha).2 hy))

theorem State.allowed (h : State H Y R E b c S G) : selected G ⊆ R ∪ E := by
  intro T m
  obtain ⟨⟨B,i⟩,a,e⟩ := mem_image.mp m
  change B = T at e
  subst B
  obtain ⟨⟨x,j⟩|U,hu,g⟩ := mem_biUnion.mp (h.legal a)
  · exact mem_union.mpr (Or.inl (mem_filter.mp (menu_hole.mp g).1).1)
  · obtain ⟨_,rfl⟩ := menu_block.mp g
    exact mem_union.mpr (Or.inr (block.mp (mem_sdiff.mp hu).1))

end
end Designs.Resolvable.Patch
