module

public import ResolvableDesigns.BatchStepBound
public import ResolvableDesigns.BatchSplit

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling
variable {ι : Type} [DecidableEq ι] {n k t m : ℕ} {a b c p : ℝ}
  {A : Finset ι} {i j : ι} {T : Face n k} {D : Family n k} {U V : Finset (Fin n)}
  {B : ι → Finset (Fin n)} {H : Finset (Face n k × ι)}
variable {d : Draw (Journal ι n k)} {e : d.Ω → Draw (Entry n k)}

def FixedCost (d : Draw (Journal ι n k)) (B : ι → Finset (Fin n)) (a p : ℝ) :=
  ∀ H, d.prob (fun x => H ⊆ x.blocks) ≤ p^H.card * a^(need (required B) H).card

theorem add_blocks (h : FixedCost d B a p) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (g : ∀ j, EntryBound B i (e j) a p)
    (l : ∀ j, (d.value j).Legal A B) (hi : i ∉ A) :
    FixedCost (nextEntry d i e) B a p := by
  intro H
  have z := one_stage d e (fun s y => s.add i y) (fun s => H ⊆ s.blocks)
    (fun s => prior i H ⊆ s.blocks) (fun y => slice i H ⊆ y.2) (by positivity)
    (h (prior i H)) (fun j => (g j).2 (slice i H)) (by
      intro j y v
      constructor
      · rintro ⟨T,r⟩ w
        obtain ⟨m,u⟩ := mem_filter.mp w
        exact (mem_union.mp (v m)).resolve_right (fun a => u (mem_mark.mp a).2)
      · intro T m
        have u := mem_union.mp (v (mem_slice.mp m))
        exact (mem_mark.mp (u.resolve_left
          (fun a => hi (mem_filter.mp (l j _ a).1).1))).1)
  rw [split_count i H,split_need B i H,pow_add,pow_add]
  exact z.trans_eq (mul_mul_mul_comm _ _ _ _)

structure Sound (d : Draw (Journal ι n k)) (A : Finset ι)
    (B : ι → Finset (Fin n)) (a p : ℝ) : Prop where
  cost : PointCost d Journal.points a
  fixed : FixedCost d B a p
  legal : ∀ j, (d.value j).Legal A B

theorem pure_prob {α : Type} (x : α) (P : α → Prop) [DecidablePred P] :
    (Draw.pure x).prob P = if P x then 1 else 0 := by
  rw [Draw.prob,sum_filter]
  exact Fintype.sum_unique (fun _ : Unit => if P x then (1:ℝ) else 0)

theorem pure_bound {α : Type} (x : α) (P : α → Prop) [DecidablePred P]
    {z : ℝ} (hz : 0 ≤ z) (h : P x → 1 ≤ z) : (Draw.pure x).prob P ≤ z := by
  rw [pure_prob]
  by_cases e : P x
  · rw [ite_eq_left e]; exact h e
  · rw [ite_eq_right e]; exact hz

theorem initial (B : ι → Finset (Fin n)) (ha : 0 ≤ a) (hp : 0 ≤ p) :
    Sound (Draw.pure (Journal.empty ι n k)) ∅ B a p := by
  refine ⟨?_,?_,fun j z m => (notMem_empty _ m).elim⟩
  · intro I U
    refine pure_bound _ _ (by positivity) ?_
    intro h
    rcases I.eq_empty_or_nonempty with rfl|⟨i,m⟩
    · simp
    · rw [show U = ∅ from subset_empty.mp (h i m)]
      simp
  · intro H
    refine pure_bound _ _ (by positivity) ?_
    intro h
    rw [show H = ∅ from subset_empty.mp h]
    simp [need]

theorem Sound.next (s : Sound d A B a p) (hi : i ∉ A) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (g : ∀ j, EntryBound B i (e j) a p)
    (l : ∀ j z T, T ∈ ((e j).value z).2 →
      (T.val ∩ B i).card ≤ 1 ∧ T.val \ B i ⊆ ((e j).value z).1) :
    Sound (nextEntry d i e) (insert i A) B a p :=
  ⟨add_points s.cost ha g,add_blocks s.fixed ha hp g s.legal hi,
    fun j => (s.legal j.1).extend hi (l j.1 j.2)⟩

end
end Designs.Resolvable.Batches
