module

public import ResolvableDesigns.Resolutions
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t h v j : ℕ} {a : Schedule h}

theorem positive (a : Schedule h) (i : Stage a) : 1 ≤ step a i := a.property.2.1 i

theorem level_bounds (i : Stage a) : step a i ≤ level a i ∧ level a i ≤ h := by
  unfold level
  rw [← sum_filter]
  exact ⟨single_le_sum (f := step a) (fun _ _ => Nat.zero_le _)
    (mem_filter.mpr ⟨mem_univ _,le_rfl⟩),
    (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans a.property.2.2⟩

theorem successive {i l : Stage a} (lt : i < l) : level a i + step a l ≤ level a l := by
  have le (j : Stage a) (_ : j ∈ (univ : Finset (Stage a))) :
      (if j ≤ i then step a j else 0) + (if j = l then step a l else 0) ≤
        if j ≤ l then step a j else 0 := by
    by_cases e : j = l
    · simp [e,not_le.mpr lt]
    by_cases h : j ≤ i
    · simp [e,h,(h.trans lt.le)]
    simp [e,h]
  have s := sum_le_sum le
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)] at s
  exact s

abbrev units (h : ℕ) (hh : 1 ≤ h) : Schedule h :=
  ⟨⟨⟨h,Nat.lt_succ_self _⟩,fun _ => ⟨1,Nat.lt_succ_of_le hh⟩⟩,hh,fun _ => le_rfl,by
    change (∑ _ : Fin h, 1) ≤ h
    simp⟩

theorem unit_level (hh : 1 ≤ h) (j : Fin h) :
    level (units h hh) j = j.val+1 := by
  change (∑ i : Fin h, if i ≤ j then 1 else 0) = _
  rw [← sum_filter]
  have eq : univ.filter (fun i : Fin h => i ≤ j) = Iic j := by ext; simp
  simp [eq,Fin.card_Iic]

theorem valid_units (hh : 1 ≤ h) (kn : k ∣ n) : Valid n k 1 (units h hh) := by
  intro i j hj
  have e : j = 0 := by omega
  change L k 1 j ∣ 1 * (n-j).choose (1-j)
  simpa [e,L] using kn

def slot (i : Stage a) (j : Fin (step a i)) : Fin h :=
  ⟨level a i - step a i + j.val,by
    obtain ⟨b,c⟩ := level_bounds i
    omega⟩

theorem slot_le (i : Stage a) (j : Fin (step a i)) : (slot i j).val + 1 ≤ level a i := by
  have := (level_bounds i).1
  unfold slot
  simp only
  omega

theorem slot_ne {i l : Stage a} (ne : i ≠ l) (x : Fin (step a i)) (y : Fin (step a l)) :
    slot i x ≠ slot l y := by
  intro eq
  have e := congrArg Fin.val eq
  have b := slot_le i x
  have c := slot_le l y
  rcases lt_or_gt_of_ne ne with lt | lt
  · have := successive lt
    unfold slot at e b c
    simp only at e b c
    omega
  have := successive lt
  unfold slot at e b c
  simp only at e b c
  omega

theorem group (D : Fin v → Family n k) (hv : 1 ≤ v) (ok : ∀ i, IsDesign 1 1 (D i))
    (dj : Pairwise fun i j => Disjoint (D i) (D j)) :
    ResolvableDesign 1 v (univ.biUnion D) := by
  refine ⟨⟨hv,fun e => ?_⟩,univ.image D,?_,?_,by rw [image_biUnion]; rfl⟩
  · unfold degree
    rw [filter_biUnion]
    have pair : (↑(univ : Finset (Fin v)) : Set (Fin v)).PairwiseDisjoint
        (fun i => (D i).filter fun T => e.val ⊆ T.val) :=
      fun _ _ _ _ ne => (dj ne).mono (filter_subset _ _) (filter_subset _ _)
    rw [card_biUnion pair]
    change (∑ i, degree (D i) e.val) = v
    simp [(fun i => (ok i).2 e)]
  · intro C hc x
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact (ok i).2 ⟨{x},card_singleton _⟩
  intro C hc C' hc' ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hc
  obtain ⟨j,_,rfl⟩ := mem_image.mp hc'
  exact dj (fun e => ne (congrArg D e))

/-- Recover an earlier stopping rank from the prefix available now. -/
def stop (v : ℕ) (w : History n k) := if h : ∃ r, Tau 1 v w r then h.choose else 0

theorem stopped {w : History n k} {r j : ℕ} (τ : Tau 1 v w r) (le : r ≤ j) :
    (w.take j).take (stop v (w.take j)) = w.take r := by
  have eq (i : ℕ) (hi : i ≤ j) : H (w.take j) i = H w i := by
    rw [H,List.take_take,min_eq_left hi]
    rfl
  have time : Tau 1 v (w.take j) r := by
    refine ⟨by rw [List.length_take]; exact le_min le τ.1,by rw [eq r le]; exact τ.2.1,?_⟩
    intro i hi
    rw [eq _ (hi.le.trans le)]
    exact τ.2.2 i hi
  have h : ∃ s, Tau 1 v (w.take j) s := ⟨r,time⟩
  have er : h.choose = r := le_antisymm
    (le_of_not_gt fun lt => h.choose_spec.2.2 _ lt time.2.1)
    (le_of_not_gt fun lt => time.2.2 _ lt h.choose_spec.2.1)
  rw [stop,dite_eq_left h,er,List.take_take,min_eq_left le]

end
end Designs.Resolvable
