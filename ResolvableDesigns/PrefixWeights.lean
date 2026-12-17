module

public import ResolvableDesigns.Assignment

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

variable {Ω ι α β : Type} [DecidableEq ι] [DecidableEq α] [DecidableEq β]

/-- Count assignments in test order. The estimate for a fixed assignment
may be proved in any order, for example in the order of sampling.
A single witness for the prefix bounds the sum over *all* next batches. -/
theorem prefix_weights (G : Finset Ω) (w : Ω → ℝ) (hw : ∀ x ∈ G, 0 ≤ w x)
    (B : Ω → Finset (β × ι)) (A : β → Finset ι)
    (U : β → ι → Finset α) (V : Ω → Finset α)
    (legal : ∀ x ∈ G, ∀ y ∈ B x, y.2 ∈ A y.1 ∧ U y.1 y.2 ⊆ V x)
    {a p q : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (fixed : ∀ H, (∑ x ∈ G with H ⊆ B x, w x) ≤ p^H.card * a^(need U H).card)
    (visits : ∀ x ∈ G, ∀ b, (∑ i ∈ A b, a^(U b i \ V x).card) ≤ q)
    (T : Finset β) (H : Finset (β × ι)) (dis : ∀ b ∈ T, ∀ i, (b,i) ∉ H) :
    (∑ x ∈ G with event B H T x, w x) ≤ p^H.card * a^(need U H).card * (p*q)^T.card := by
  induction T using Finset.induction_on generalizing H with
  | empty => simpa [event] using fixed H
  | @insert b T hb ih =>
    by_cases ex : ∃ x ∈ G, H ⊆ B x
    · obtain ⟨x,hx,sub⟩ := ex
      have inside : need U H ⊆ V x := by
        intro z hz
        obtain ⟨y,hy,h⟩ := mem_biUnion.mp hz
        exact (legal x hx y (sub hy)).2 h
      have step : (∑ i ∈ A b, a^(U b i \ need U H).card) ≤ q := by
        refine le_trans (sum_le_sum fun i _ => ?_) (visits x hx b)
        exact pow_le_pow_of_le_one ha ha'
          (card_le_card (sdiff_subset_sdiff (Subset.refl _) inside))
      apply le_trans (cover G w hw (A b) (event B H (insert b T))
        (fun i => event B (insert (b,i) H) T) ?_)
      · rw [card_insert_of_notMem hb,pow_succ]
        calc
          _ ≤ ∑ i ∈ A b, (p^H.card * a^(need U H).card * (p*q)^T.card * p) *
              a^(U b i \ need U H).card := by
            apply sum_le_sum
            intro i _
            have fr : (b,i) ∉ H := dis b (mem_insert_self _ _) i
            have rem : ∀ d ∈ T, ∀ j, (d,j) ∉ insert (b,i) H := by
              intro d hd j hm
              rcases mem_insert.mp hm with e|e
              · have db := congrArg Prod.fst e
                exact hb ((show d = b from db) ▸ hd)
              · exact dis d (mem_insert_of_mem hd) j e
            refine (ih _ rem).trans_eq ?_
            rw [card_insert_of_notMem fr,need_size,pow_succ,pow_add]
            ring
          _ ≤ _ := by
            rw [← mul_sum]
            apply (mul_le_mul_of_nonneg_left step (by positivity)).trans_eq
            ring
      · intro y hy hy'
        obtain ⟨⟨d,i⟩,hi,e⟩ := mem_image.mp (hy'.2 (mem_insert_self _ _))
        change d = b at e
        subst d
        exact ⟨i,(legal y hy _ hi).1,insert_subset hi hy'.1,(subset_insert _ _).trans hy'.2⟩
    · have nil : G.filter (event B H (insert b T)) = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun x hx =>
          ex ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
      rw [nil,sum_empty]
      positivity

theorem batch_spread (G : Finset Ω) (w : Ω → ℝ) (hw : ∀ x ∈ G, 0 ≤ w x)
    (B : Ω → Finset (β × ι)) (A : β → Finset ι)
    (U : β → ι → Finset α) (V : Ω → Finset α)
    (legal : ∀ x ∈ G, ∀ y ∈ B x, y.2 ∈ A y.1 ∧ U y.1 y.2 ⊆ V x)
    {a p q : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (fixed : ∀ H, (∑ x ∈ G with H ⊆ B x, w x) ≤ p^H.card * a^(need U H).card)
    (visits : ∀ x ∈ G, ∀ b, (∑ i ∈ A b, a^(U b i \ V x).card) ≤ q)
    (T : Finset β) :
    (∑ x ∈ G with T ⊆ (B x).image Prod.fst, w x) ≤ (p*q)^T.card := by
  simpa [event,need] using prefix_weights G w hw B A U V legal ha ha' hp hq
    fixed visits T ∅ (by simp)

end
end Designs.Resolvable.Batches
