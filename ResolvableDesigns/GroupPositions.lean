module

public import ResolvableDesigns.FoldCosts
public import ResolvableDesigns.SpareArrays

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing ArrayPlan
variable {n r g m : ℕ} {p : ℝ} {V E : Type} [Fintype V] [Fintype E]
  {X : Fin n → Fin g} {K : Board n r} {G : Graph V E}

omit [Fintype V] in
theorem number_groups (e : V ≃ Fin g) (a : Sized X) (hg : 0 < g) :
    ∃ l, Nonempty (Numbering (fun x => e.symm (X x)) (Fin l)) := by
  obtain ⟨i,_,h⟩ := exists_min_image (univ : Finset (Fin g))
    (fun j => (pre X {j}).card) ⟨⟨0,hg⟩,mem_univ _⟩
  refine ⟨(pre X {i}).card,number _ ?_⟩
  intro v
  have f : (univ.filter fun x => e.symm (X x) = v) = pre X {e v} := by
    ext; simp [pre,Equiv.symm_apply_eq]
  rw [f]
  refine ⟨h (e v) (mem_univ _),Nat.le_of_mul_le_mul_left ?_ hg⟩
  apply (a (e v)).2.trans
  apply (Nat.mul_le_mul_left 2 (a i).1).trans
  exact le_of_eq (by ring)

def mask (e : V ≃ Fin g) (J : Fin g → Finset (Fin g)) (z : V × V) : ℤ :=
  if e z.1 ∈ J (e z.2) then 1 else 0

def amount (p : ℝ) (g : ℕ) : ℤ := ⌊3*p*g⌋₊

theorem mask_row (e : V ≃ Fin g) (J : Fin g → Finset (Fin g)) (x : V) :
    load Prod.fst (mask e J) x = ((univ.filter fun i => e x ∈ J i).card:ℤ) := by
  rw [load,Fintype.sum_prod_type,sum_eq_single x]
  · have z := Fintype.sum_equiv e (fun y => mask e J (x,y))
      (fun j => if e x ∈ J j then (1:ℤ) else 0) (fun _ => rfl)
    simpa [unit,← sum_filter] using z
  · intro y _ h
    simp [unit,Ne.symm h]
  · simp

theorem mask_col (e : V ≃ Fin g) (J : Fin g → Finset (Fin g)) (y : V) :
    load Prod.snd (mask e J) y = ((J (e y)).card:ℤ) := by
  have z := Fintype.sum_equiv e (fun x => mask e J (x,y))
    (fun i => if i ∈ J (e y) then (1:ℤ) else 0) (fun _ => rfl)
  have s : ∑ i, (if i ∈ J (e y) then (1:ℤ) else 0) = ((J (e y)).card:ℤ) := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp
  simpa [load,unit,Fintype.sum_prod_type,mul_ite] using z.trans s

theorem mask_load (e : V ≃ Fin g) (J : Fin g → Finset (Fin g))
    (u : ∀ j, ((J j).card:ℝ) ≤ 3*p*g)
    (a : ∀ j, ((univ.filter fun i => j ∈ J i).card:ℝ) ≤ 3*p*g) :
    Traffic Prod.fst Prod.snd (mask e J) (amount p g) := by
  refine ⟨fun i => by unfold mask;split <;> decide,?_,?_⟩
  · intro x
    rw [mask_row,amount]
    exact_mod_cast Nat.le_floor (a _)
  · intro y
    rw [mask_col,amount]
    exact_mod_cast Nat.le_floor (u _)

end
end Designs.Resolvable.Rectangles
