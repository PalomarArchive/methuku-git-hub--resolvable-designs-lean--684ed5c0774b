module

public import ResolvableDesigns.OrderSwap

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {i j x : Fin q}
  {p : Fin q → Fin q → ℝ} {o w : Order q} {m : ℕ}

/-- The available mass for the next image and the probability paid
for that image. The larger ranks are exposed first. -/
def offer (p : Fin q → Fin q → ℝ) (o w : Order q) (i : Fin q) :=
  ∑ j ∈ remaining o i, p i (w j)

def pay (p : Fin q → Fin q → ℝ) (o w : Order q) (i : Fin q) :=
  p i (w i) / offer p o w i

def prefixCode (p : Fin q → Fin q → ℝ) (o : Order q) (m : ℕ) (w : Order q) :=
  ∏ x with m ≤ (o x).val, pay p o w x

theorem offer_change (le : o j ≤ o i) (earlier : o i ≤ o x) :
    offer p o (change i j w) x = offer p o w x :=
  swap_set ((remain_iff _).mpr earlier) ((remain_iff _).mpr (le.trans earlier))
    (fun u => p x (w u))

theorem prefix_change (le : o j ≤ o i) :
    prefixCode p o ((o i).val+1) (change i j w) = prefixCode p o ((o i).val+1) w := by
  apply prod_congr rfl
  intro x hx
  have e : o i < o x := (mem_filter.mp hx).2
  have u : x ≠ i := fun eq => e.ne (congrArg o eq.symm)
  have v : x ≠ j := fun eq => (le.trans_lt e).ne (congrArg o eq.symm)
  rw [pay,pay,offer_change le e.le]
  simp [change,Equiv.swap_apply_of_ne_of_ne u v]

theorem prefix_decompose (p : Fin q → Fin q → ℝ) (o w : Order q) (i : Fin q) :
    prefixCode p o (o i).val w =
    prefixCode p o ((o i).val+1) w * pay p o w i := by
  have eq : (univ.filter fun x => (o i).val ≤ (o x).val) =
      insert i (univ.filter fun x => (o i).val+1 ≤ (o x).val) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    have g : (o i).val = (o x).val ↔ x = i :=
      ⟨fun h => (o.injective (Fin.ext h)).symm,by rintro rfl;rfl⟩
    omega
  unfold prefixCode
  rw [eq,prod_insert (by simp),mul_comm]

theorem pay_total (p : Fin q → Fin q → ℝ) (o w : Order q) (i : Fin q) :
    ∑ j ∈ remaining o i, pay p o (change i j w) i ≤ 1 := by
  have e (j : Fin q) (h : j ∈ remaining o i) :
      pay p o (change i j w) i = p i (w j) / offer p o w i := by
    rw [pay,offer_change ((remain_iff _).mp h) le_rfl]
    simp [change]
  rw [sum_congr rfl e]
  simp only [div_eq_mul_inv,← sum_mul]
  change offer p o w i * (offer p o w i)⁻¹ ≤ 1
  by_cases h : offer p o w i = 0
  · simp [h]
  · rw [mul_inv_cancel₀ h]

end
end Designs.Resolvable.Entropy
