module

public import ResolvableDesigns.DrawBind
public import ResolvableDesigns.OutputLaw

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {β : Type} [DecidableEq β] {p q : ℝ}

/-- Accumulate the costs of successive stages, allowing the second stage
to be chosen from the complete first history. -/
theorem add_spread {d : Draw (Finset β)} {e : d.Ω → Draw (Finset β)}
    (hq : 0 ≤ q) (a : d.Spread p) (b : ∀ i, (e i).Spread q) :
    (d.bind e (· ∪ ·)).Spread (p+q) := by
  intro T
  let D := d.bind e (fun x y => (x,y))
  have joint (U V : Finset β) : D.prob (fun z => U ⊆ z.1 ∧ V ⊆ z.2) ≤
      p^U.card * q^V.card := by
    unfold D
    rw [Draw.prob_bind]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (a U) (pow_nonneg hq V.card))
    rw [Draw.prob,sum_filter,sum_mul]
    apply sum_le_sum
    intro i _
    by_cases h : U ⊆ d.value i
    · simp only [h,true_and,ite_eq_left]
      exact mul_le_mul_of_nonneg_left (b i V) (d.pos i).le
    · simp [Draw.prob,h]
  refine (Batches.cover univ D.w (fun x _ => (D.pos x).le) T.powerset
    (fun x => T ⊆ (D.value x).1 ∪ (D.value x).2)
    (fun U x => U ⊆ (D.value x).1 ∧ T \ U ⊆ (D.value x).2) ?_).trans ?_
  · intro x _ sub
    refine ⟨T ∩ (D.value x).1,mem_powerset.mpr inter_subset_left,inter_subset_right,?_⟩
    intro z hz
    obtain ⟨m,h⟩ := mem_sdiff.mp hz
    exact (mem_union.mp (sub m)).resolve_left (fun l => h (mem_inter.mpr ⟨m,l⟩))
  · have eq := Finset.prod_add (fun _ => p) (fun _ => q) T
    simp only [prod_const] at eq
    rw [eq]
    exact sum_le_sum (fun U _ => joint U (T \ U))

theorem empty_spread (hp : 0 ≤ p) : (Draw.pure (∅ : Finset β)).Spread p := by
  intro T
  rcases T.eq_empty_or_nonempty with h|h
  · subst T
    simp only [Draw.prob,empty_subset,filter_true,Draw.mass,card_empty,pow_zero,le_refl]
  · simpa [Draw.prob,Draw.pure,h.ne_empty] using pow_nonneg hp T.card

theorem retain (d : Draw (Finset β)) (goal : Finset β → Prop) (hp : 0 ≤ p)
    (spread : d.Spread p) (mass : 1/2 ≤ d.prob goal) :
    ∃ e : Draw (Finset β), e.Spread (2*p) ∧ ∀ i, goal (e.value i) := by
  let G := univ.filter (fun i => goal (d.value i))
  have s : 1 ≤ 2*∑ i ∈ G, d.w i := by
    change 1/2 ≤ ∑ i ∈ G, d.w i at mass
    linarith
  have u (T : Finset β) : (∑ i ∈ G with T ⊆ d.value i, d.w i) ≤ p^T.card :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ G))
      (fun i _ _ => (d.pos i).le)) (spread T)
  obtain ⟨S,w,pos,one,tst,ok⟩ := Batches.output_law G d.w d.value
    (fun i _ => d.pos i) s hp u goal (fun i hi => (mem_filter.mp hi).2)
  exact ⟨⟨S,Subtype.val,w,pos,one⟩,tst,ok⟩

end
end Designs.Resolvable.Nibble
