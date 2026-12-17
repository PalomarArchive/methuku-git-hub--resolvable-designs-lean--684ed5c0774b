module

public import ResolvableDesigns.ExtraMatching

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q l d : ℕ} {V : Finset (Fin n)} {R : Roots n l}
  {x : Fin n} {u : Fin l} {T : Face n k} {A : Face n (2*k)}
  {B D : Family n k} {G : Family n (2*k)} {ε η β ρ : ℝ}
  {a : Plan m} {L : Fin l → Finset (Fin m)} {H : Finset (Fin l × Fin m)}
  {f : Fin 3 → Fin q} {U : Face n k} {C : Board n q}
  {Y : Tiles k m V} {hk : 1 ≤ k} {i j : Fin m}

theorem Tiles.Core.linear (h : Y.Core f D C) (A : Batch n k m)
    (tile : A.tile = Y.tile) (outside : ∀ i, Disjoint V (A.job i).roots)
    (p : IsPacking 2 D) (hk : 1 ≤ k) : IsPacking 2 (D ∪ A.extra hk) := by
  apply Finset.sup_le
  intro v _
  have l (T : Face n k) (t : T ∈ D) (x : v.val ⊆ T.val) (U : Face n k) (u : U ∈ A.extra hk)
      (y : v.val ⊆ U.val) : False := by
    have b := (card_le_card (subset_inter x y)).trans (h.cross A tile outside t u)
    rw [v.property] at b
    omega
  apply card_le_one.mpr
  intro T m U u
  obtain ⟨a,b⟩ := mem_filter.mp m
  obtain ⟨c,d⟩ := mem_filter.mp u
  rcases mem_union.mp a with a|a <;> rcases mem_union.mp c with c|c
  · have z : degree D v.val ≤ 1 := (degree_le_delta D v).trans p
    exact card_le_one.mp z T (mem_filter.mpr ⟨a,b⟩) U (mem_filter.mpr ⟨c,d⟩)
  · exact (l T a b U c d).elim
  · exact (l U c d T a b).elim
  · by_contra ne
    obtain ⟨x,m⟩ := card_pos.mp (by rw [v.property];decide : 0 < v.val.card)
    exact disjoint_left.mp (A.matching hk _ a _ c ne) (b m) (d m)

theorem Tiles.Selected.close_safe (s : Y.Selected hk G B) (h : T.val ⊆ (Y.tile i).ground) :
    T ∉ B := by
  intro t
  have v := h.trans (Y.valid i)
  exact s.safe i (mem_biUnion.mpr ⟨T,mem_inter.mpr ⟨t,Omissions.mem_within.mpr v⟩,
    mem_filter.mpr ⟨mem_univ _,h,Y.valid i⟩⟩)

theorem root_bad (t : T ∈ B) (h : x ∈ T.val) (s : T.val.erase x ⊆ A.val)
    (g : A.val ⊆ V) : A ∈ atRoot B V x :=
  mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨t,h,s.trans g⟩,mem_filter.mpr ⟨mem_univ _,s,g⟩⟩

end
end Designs.Resolvable.Exchange
