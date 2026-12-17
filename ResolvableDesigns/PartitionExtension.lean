module

public import ResolvableDesigns.UniformParts

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Entropy
variable {n k m r M : ℕ} {S R : Finset (Fin n)} {D E : Family n k}
  {T A : Face n k}

theorem Matching.sub (h : Matching D) (g : E ⊆ D) : Matching E :=
  fun T ht A ha ne => h T (g ht) A (g ha) ne

theorem Matching.diff (h : Matching D) (g : E ⊆ D) :
    points (D \ E) = points D \ points E := by
  ext x
  unfold points
  rw [mem_sdiff]
  constructor
  · intro m
    obtain ⟨T,t,v⟩ := mem_biUnion.mp m
    obtain ⟨t,a⟩ := mem_sdiff.mp t
    refine ⟨mem_biUnion.mpr ⟨T,t,v⟩,?_⟩
    intro u
    obtain ⟨A,b,w⟩ := mem_biUnion.mp u
    exact disjoint_left.mp (h T t A (g b) (by rintro rfl;exact a b)) v w
  · rintro ⟨m,u⟩
    obtain ⟨T,t,v⟩ := mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨T,mem_sdiff.mpr ⟨t,fun y => u (mem_biUnion.mpr ⟨T,y,v⟩)⟩,v⟩

def extensions (S : Finset (Fin n)) (E : Family n k) :=
  (perfect k S).filter fun D => E ⊆ D

theorem extension_bound (S : Finset (Fin n)) (E : Family n k) :
    (extensions S E).card ≤ (perfect k (S \ points E)).card := by
  apply card_le_card_of_injOn (fun D => D \ E)
  · intro D h
    obtain ⟨m,g⟩ := mem_filter.mp h
    obtain ⟨u,rfl⟩ := mem_perfect.mp m
    exact mem_perfect.mpr ⟨u.sub sdiff_subset,u.diff g⟩
  · intro D h D' h' e
    change D \ E = D' \ E at e
    rw [← sdiff_union_of_subset (mem_filter.mp h).2,
      ← sdiff_union_of_subset (mem_filter.mp h').2,e]

theorem rest_size (hk : 1 ≤ k) (s : S.card = m*k) (h : (extensions S E).Nonempty) :
    ∃ r : ℕ, (S \ points E).card = r*k ∧ r+E.card=m := by
  obtain ⟨D,w⟩ := h
  obtain ⟨t,g⟩ := mem_filter.mp w
  obtain ⟨u,rfl⟩ := mem_perfect.mp t
  refine ⟨(D \ E).card,?_,?_⟩
  · rw [← u.diff g,(u.sub sdiff_subset).card]
  · rw [card_sdiff_add_card_eq_card g]
    exact Nat.eq_of_mul_eq_mul_right hk (u.card.symm.trans s)

theorem uniform_spread (hk : 1 ≤ k) (hp : 0 < M) (h : M ≤ 2*S.card)
    (s : S.card = m*k) (E : Family n k) :
    ((extensions S E).card:ℝ) ≤ (perfect k S).card * rate k M ^ E.card := by
  rcases (extensions S E).eq_empty_or_nonempty with e|u
  · rw [e,card_empty,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (rate_pos k hp).le _)
  obtain ⟨r,v,t⟩ := rest_size hk s u
  refine (Nat.cast_le.mpr (extension_bound S E)).trans ?_
  rw [perfect_count,perfect_count]
  exact ratio_spread hk hp h s v t

end
end Designs.Resolvable.Omissions
