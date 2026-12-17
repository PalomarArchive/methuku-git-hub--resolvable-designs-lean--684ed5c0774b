module

public import ResolvableDesigns.BinaryRoutes

@[expose] public section
namespace Designs.Resolvable.Network
open Finset
open scoped Classical
noncomputable section

open Routing Rectangles
variable {V E Ω : Type} [Fintype V] [Fintype E] {G : Graph V E}
  {s : Ω → V → Bool} {f : E → ℤ}

def options (G : Graph V E) (x : V) : Finset (Ticket V E) :=
  insert (.inl x) (((G.atVertex x) ×ˢ univ).image Sum.inr)

omit [Fintype V] in
theorem can_use (G : Graph V E) (f : E → ℤ) (t : Ticket V E) :
    t ∈ options G (assign G f t) := by
  rcases t with x|⟨i,_|_⟩
  · exact mem_insert_self _ _
  · apply mem_insert_of_mem
    refine mem_image.mpr ⟨_,mem_product.mpr ⟨Graph.mem_vertex.mpr ?_,mem_univ _⟩,rfl⟩
    simp only [assign]; split <;> simp
  · apply mem_insert_of_mem
    refine mem_image.mpr ⟨_,mem_product.mpr ⟨Graph.mem_vertex.mpr ?_,mem_univ _⟩,rfl⟩
    simp only [assign]; split <;> simp

theorem limited (g : G.Sparse) (x) : (options G x).card ≤ 513 := by
  apply (card_insert_le _ _).trans
  apply (Nat.add_le_add_right card_image_le _).trans
  rw [card_product,card_univ,Fintype.card_bool]
  have := g.deg x
  omega

theorem clients (G : Graph V E) (t : Ticket V E) :
    (univ.filter (fun x => t ∈ options G x)).card ≤ 2 := by
  rcases t with x|⟨i,b⟩
  · have s : (univ.filter (fun y => (.inl x : Ticket V E) ∈ options G y)) ⊆ {x} := by
      intro y v
      rcases mem_insert.mp (mem_filter.mp v).2 with h|h
      · exact mem_singleton.mpr (Sum.inl.inj h).symm
      obtain ⟨_,_,e⟩ := mem_image.mp h
      contradiction
    exact (card_le_card s).trans (by simp)
  · have s : (univ.filter (fun y => (.inr (i,b) : Ticket V E) ∈ options G y)) ⊆
        {G.start i,G.stop i} := by
      intro y v
      rcases mem_insert.mp (mem_filter.mp v).2 with h|h
      · contradiction
      obtain ⟨u,d,e⟩ := mem_image.mp h
      have v := Sum.inr.inj e
      subst u
      rw [mem_insert,mem_singleton]
      exact (Graph.mem_vertex.mp (mem_product.mp d).1).imp Eq.symm Eq.symm
    exact (card_le_card s).trans ((card_insert_le _ _).trans (by simp))

theorem allocation (a : Fixed s) (g : G.Sparse) (θ : Ω) :
    ∃ (q : V → ℕ) (u : Ω → Ticket V E → V),
      (∀ x, q x ≤ 513) ∧ (∀ ω t, t ∈ options G (u ω t)) ∧
      ∀ ω x, (univ.filter (fun t => available (s ω) t ∧ u ω t = x)).card = q x := by
  choose f p h using a.reroute g.exp θ
  let q := fun x => (atPoint G (s θ) (f θ) x).card
  refine ⟨q,fun ω => assign G (f ω),?_,fun _ => can_use _ _,?_⟩
  · intro x
    apply le_trans _ (limited g x)
    apply card_le_card
    intro t b
    exact (mem_filter.mp b).2.2 ▸ can_use G (f θ) t
  · intro ω x
    apply Int.ofNat_injective
    change ((atPoint G (s ω) (f ω) x).card:ℤ) = ((atPoint G (s θ) (f θ) x).card:ℤ)
    rw [count _ _ (p ω),count _ _ (p θ),h ω,h θ]
    dsimp only; omega

end
end Designs.Resolvable.Network
