module

public import ResolvableDesigns.FiniteDraw
public import ResolvableDesigns.StageUnion

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type}

/-- First perform d, then an experiment chosen separately for each history. -/
def Draw.bind (d : Draw α) (e : d.Ω → Draw β) (f : α → β → γ) : Draw γ where
  Ω := Σ i : d.Ω, (e i).Ω
  value z := f (d.value z.1) ((e z.1).value z.2)
  w z := d.w z.1 * (e z.1).w z.2
  pos z := mul_pos (d.pos z.1) ((e z.1).pos z.2)
  mass := by rw [Fintype.sum_sigma]; simp only [← mul_sum,Draw.mass,mul_one]

theorem Draw.prob_bind (d : Draw α) (e : d.Ω → Draw β) (f : α → β → γ)
    (P : γ → Prop) [DecidablePred P] :
    (d.bind e f).prob P =
      ∑ i, d.w i * (e i).prob (fun b => P (f (d.value i) b)) := by
  rw [Draw.prob,sum_filter]
  change (∑ z : (Σ i : d.Ω, (e i).Ω), if P (f (d.value z.1) ((e z.1).value z.2))
    then d.w z.1 * (e z.1).w z.2 else 0) = _
  simp only [Draw.prob,sum_filter,Fintype.sum_sigma,mul_sum,mul_ite,mul_zero]

def Draw.Spread [DecidableEq β] (d : Draw (Finset β)) (q : ℝ) : Prop :=
  ∀ T : Finset β, d.prob (T ⊆ ·) ≤ q^T.card

theorem Draw.Spread.join [DecidableEq β] {d : Draw (Finset β)} {e : d.Ω → Draw (Finset β)}
    {q : ℝ} (hq : 0 ≤ q) (a : d.Spread q) (b : ∀ i, (e i).Spread q) :
    (d.bind e (· ∪ ·)).Spread (2*q) := by
  intro T
  let D := d.bind e (fun x y => (x,y))
  refine Batches.union_spread univ D.w (fun x _ => (D.pos x).le)
    (fun z => (D.value z).1) (fun z => (D.value z).2) ?_ T
  intro U V _
  change D.prob (fun z => U ⊆ z.1 ∧ V ⊆ z.2) ≤ _
  unfold D
  rw [prob_bind]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (a U) (pow_nonneg hq V.card))
  rw [prob,sum_filter,sum_mul]
  apply sum_le_sum
  intro i _
  by_cases h : U ⊆ d.value i
  · simp only [h,true_and,ite_eq_left]
    exact mul_le_mul_of_nonneg_left (b i V) (d.pos i).le
  · simp [prob,h]

end
end Designs.Resolvable.Greedy
