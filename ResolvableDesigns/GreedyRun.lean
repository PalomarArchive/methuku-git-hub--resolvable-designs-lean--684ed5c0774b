module

public import ResolvableDesigns.OneChoice

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {β ρ : Type} [DecidableEq β]

theorem branch_bound (s : Finset β) (ne : s.Nonempty) (d : s → Draw (Finset β))
    (p q : β → ℝ) (hp : ∀ b, 0 ≤ p b) (hq : ∀ b, 0 ≤ q b)
    (cost : ∀ b ∈ s, (s.card : ℝ)⁻¹ ≤ p b)
    (future : ∀ i : s, ∀ T : Finset β, (d i).prob (T ⊆ ·) ≤ ∏ b ∈ T, q b) (T : Finset β) :
    (branch s ne d insert).prob (T ⊆ ·) ≤ ∏ b ∈ T, (p b + q b) := by
  rw [prob_branch]
  refine le_trans ?_ (one_choice s ne p q hp hq cost T)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sum_attach s (fun i => ∏ b ∈ T.erase i, q b)]
  change (∑ i : s, (d i).prob (fun R => T ⊆ insert i.val R)) ≤
    ∑ i : s, ∏ b ∈ T.erase i.val, q b
  apply sum_le_sum
  intro i _
  apply le_trans _ (future i (T.erase i.val))
  apply Draw.prob_le
  intro R h b hb
  exact (mem_insert.mp (h (mem_of_mem_erase hb))).resolve_left (ne_of_mem_erase hb)

/-- The auxiliary state records which requests remain. A request is
chosen before the block. The block set is allowed to depend on the past. -/
theorem run (ok : ℕ → ρ → Finset β → Prop) (q : ρ → β → ℝ)
    (hq : ∀ r b, 0 ≤ q r b)
    (step : ∀ j r G, ok (j+1) r G →
      ∃ r' : ρ, ∃ s : Finset β, s.Nonempty ∧ (∀ b ∈ s, ok j r' (insert b G)) ∧
        ∃ p : β → ℝ, (∀ b, 0 ≤ p b) ∧ (∀ b ∈ s, (s.card : ℝ)⁻¹ ≤ p b) ∧
          ∀ b, p b + q r' b ≤ q r b)
    (j : ℕ) (r : ρ) (G : Finset β) (start : ok j r G) :
    ∃ d : Draw (Finset β), (∀ i, ∃ r', ok 0 r' (G ∪ d.value i)) ∧
      ∀ T : Finset β, d.prob (T ⊆ ·) ≤ ∏ b ∈ T, q r b := by
  induction j generalizing r G with
  | zero =>
    refine ⟨Draw.pure ∅,fun _ => ⟨r,by simpa [Draw.pure]⟩,?_⟩
    intro T
    rcases T.eq_empty_or_nonempty with e|ne
    · subst T
      unfold Draw.prob
      simp only [empty_subset,filter_true,Draw.mass,prod_empty,le_refl]
    · simpa [Draw.pure,Draw.prob,ne.ne_empty] using prod_nonneg (s := T) (fun b _ => hq r b)
  | succ j ih =>
    obtain ⟨r',s,ne,good,p,hp,cost,add⟩ := step j r G start
    choose d finish later using fun i : s => ih r' (insert i.val G) (good i.val i.property)
    refine ⟨branch s ne d insert,?_,?_⟩
    · rintro ⟨i,u⟩
      obtain ⟨r₀,h⟩ := finish i u
      refine ⟨r₀,?_⟩
      change ok 0 r₀ (G ∪ insert i.val ((d i).value u))
      simpa [insert_union,union_insert] using h
    · intro T
      apply (branch_bound s ne d p (q r') hp (hq r') cost later T).trans
      exact prod_le_prod₀ (fun b _ => add_nonneg (hp b) (hq r' b)) (fun b _ => add b)

end
end Designs.Resolvable.Greedy
