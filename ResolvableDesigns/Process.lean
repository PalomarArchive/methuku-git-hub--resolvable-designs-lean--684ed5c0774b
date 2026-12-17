module

public import ResolvableDesigns.Resolutions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

public section
namespace Designs.Resolvable
open Finset

variable {n k t v j h : ℕ}

theorem degree_mono {D G : Family n k} (sub : D ⊆ G) (U : Finset (Fin n)) :
    degree D U ≤ degree G U :=
  card_le_card (filter_subset_filter _ sub)

theorem degree_le_delta (D : Family n k) (e : Face n j) :
    degree D e.val ≤ delta j D :=
  le_sup (f := fun U : Face n j => degree D U.val) (mem_univ e)

@[simp] theorem delta_empty : delta j (∅ : Family n k) = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold delta
  exact Finset.sup_le fun e _ => by simp [degree]

theorem orders_card (F : Family n k) :
    (orders F).card = (allowed F).card.factorial := by
  unfold orders
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (nodup_toList _)),
    List.length_permutations, length_toList]

theorem mem_orders {w : History n k} {F : Family n k} :
    w ∈ orders F ↔ w.Nodup ∧ w.toFinset = allowed F := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro p
    refine ⟨p.nodup_iff.mpr (nodup_toList _), ?_⟩
    ext x
    rw [List.mem_toFinset, p.mem_iff, mem_toList]
  · rintro ⟨nd, e⟩
    apply (List.perm_ext_iff_of_nodup nd (nodup_toList _)).mpr
    intro x
    rw [← List.mem_toFinset, e, mem_toList]

theorem H_mono (w : History n k) {i j : ℕ} (le : i ≤ j) :
    H w i ⊆ H w j := by
  intro x hx
  exact List.mem_toFinset.mpr ((List.take_sublist_take_left (l := w) le).subset
    (List.mem_toFinset.mp hx))

theorem choose_grows (c l : ℕ) (hl : 0 < l) : c ≤ (c+l).choose l := by
  induction c with
  | zero => exact Nat.zero_le _
  | succ c ih =>
    rw [Nat.succ_add, Nat.choose_succ_left _ _ hl]
    have pos := Nat.choose_pos (show l - 1 ≤ c + l by omega)
    omega

end Designs.Resolvable
