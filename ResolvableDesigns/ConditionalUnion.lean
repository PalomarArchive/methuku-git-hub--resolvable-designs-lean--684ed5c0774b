module

public import ResolvableDesigns.DrawBind

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Greedy
variable {α β : Type} [DecidableEq β] {p q : ℝ}

/-- Choose an environment, then a core, then an extension. Only the
average over environments of the conditional extension bound is needed. -/
theorem conditional_union (d : Draw α) (e : d.Ω → Draw (Finset β))
    (a : ∀ i, (e i).Ω → Draw (Finset β)) (cost : α → Finset β → ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (se : ∀ i, (e i).Spread p)
    (sa : ∀ i j U, (a i j).prob (U ⊆ ·) ≤ cost (d.value i) U)
    (avg : ∀ U, (∑ i, d.w i * cost (d.value i) U) ≤ q^U.card) :
    (d.bind (fun i => (e i).bind (a i) (· ∪ ·)) (fun _ y => y)).Spread (2*max p q) := by
  intro T
  let D := d.bind (fun i => (e i).bind (a i) Prod.mk) (fun _ y => y)
  refine Batches.union_spread univ D.w (fun x _ => (D.pos x).le)
    (fun z => (D.value z).1) (fun z => (D.value z).2) ?_ T
  intro U V _
  have inner (i : d.Ω) :
      ((e i).bind (a i) Prod.mk).prob (fun z => U ⊆ z.1 ∧ V ⊆ z.2) ≤
        p^U.card * cost (d.value i) V := by
    have ne : Nonempty (e i).Ω := by
      by_contra! h
      have t := (e i).mass
      simp at t
    have pos : 0 ≤ cost (d.value i) V :=
      le_trans (sum_nonneg fun x _ => ((a i ne.some).pos x).le) (sa i ne.some V)
    rw [Draw.prob_bind]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (se i U) pos)
    rw [Draw.prob,sum_filter,sum_mul]
    apply sum_le_sum
    intro j _
    by_cases h : U ⊆ (e i).value j
    · simp only [h,true_and,ite_eq_left]
      exact mul_le_mul_of_nonneg_left (sa i j V) ((e i).pos j).le
    · simp [Draw.prob,h]
  change D.prob (fun z => U ⊆ z.1 ∧ V ⊆ z.2) ≤ _
  unfold D
  rw [Draw.prob_bind]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (inner i) (d.pos i).le).trans ?_
  simp_rw [mul_left_comm (d.w _) (p^U.card)]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (avg V) (pow_nonneg hp _)).trans
    (mul_le_mul (pow_le_pow_left₀ hp (le_max_left _ _) _)
      (pow_le_pow_left₀ hq (le_max_right _ _) _) (pow_nonneg hq _)
      (pow_nonneg (hp.trans (le_max_left _ _)) _))

end
end Designs.Resolvable.Exchange
