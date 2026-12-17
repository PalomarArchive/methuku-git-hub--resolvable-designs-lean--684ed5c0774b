module

public import ResolvableDesigns.BatchJournal

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling
variable {ι : Type} [DecidableEq ι] {n k t m : ℕ} {a b c p : ℝ}
  {A : Finset ι} {i j : ι} {T : Face n k} {D : Family n k} {U V : Finset (Fin n)}
  {B : ι → Finset (Fin n)} {H : Finset (Face n k × ι)}

theorem one_stage {α β γ : Type} (d : Draw α) (e : d.Ω → Draw β) (f : α → β → γ)
    (P : γ → Prop) [DecidablePred P] (Q : α → Prop) [DecidablePred Q]
    (L : β → Prop) [DecidablePred L] (ha : 0 ≤ a)
    (h : d.prob Q ≤ p) (g : ∀ j, (e j).prob L ≤ a)
    (sub : ∀ j y, P (f (d.value j) y) → Q (d.value j) ∧ L y) :
    (d.bind e f).prob P ≤ p*a := by
  rw [Draw.prob_bind]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h ha)
  rw [Draw.prob,sum_filter,sum_mul]
  apply sum_le_sum
  intro j _
  by_cases z : Q (d.value j)
  · rw [ite_eq_left z]
    exact mul_le_mul_of_nonneg_left ((Draw.prob_le _ _ _ (fun y v => (sub j y v).2)).trans
      (g j)) (d.pos j).le
  · rw [ite_eq_right z,zero_mul,Draw.prob,filter_false_of_mem
      (fun _ _ v => z (sub j _ v).1),sum_empty,mul_zero]

variable {d : Draw (Journal ι n k)} {e : d.Ω → Draw (Entry n k)}

def nextEntry (d : Draw (Journal ι n k)) (i : ι) (e : d.Ω → Draw (Entry n k)) :=
  d.bind e (fun s y => s.add i y)

theorem add_points (h : PointCost d Journal.points a) (ha : 0 ≤ a)
    (g : ∀ j, EntryBound B i (e j) a p) :
    PointCost (nextEntry d i e) Journal.points a := by
  intro I U
  by_cases m : i ∈ I
  · have z := one_stage d e (fun s y => s.add i y) (fun s => ∀ j ∈ I, U ⊆ s.points j)
      (fun s => ∀ j ∈ I.erase i, U ⊆ s.points j) (fun y => U ⊆ y.1)
      (pow_nonneg ha _) (h (I.erase i) U) (fun j => (g j).1 U) (by
        intro j y v
        refine ⟨?_,by simpa [Journal.add] using v i m⟩
        intro r w
        simpa only [Journal.add,Function.update_of_ne (ne_of_mem_erase w)] using
          v r (mem_erase.mp w).2)
    rw [← pow_succ,card_erase_add_one m] at z
    exact z
  · have z := one_stage d e (fun s y => s.add i y) (fun s => ∀ j ∈ I, U ⊆ s.points j)
      (fun s => ∀ j ∈ I, U ⊆ s.points j) (fun _ => True)
      zero_le_one (h I U) (fun j => by rw [Draw.prob,filter_true,(e j).mass]) (by
        intro j y v
        refine ⟨?_,trivial⟩
        intro r w
        have ne : r ≠ i := fun h => m (h ▸ w)
        simpa only [Journal.add,Function.update_of_ne ne] using v r w)
    rwa [mul_one] at z

end
end Designs.Resolvable.Batches
