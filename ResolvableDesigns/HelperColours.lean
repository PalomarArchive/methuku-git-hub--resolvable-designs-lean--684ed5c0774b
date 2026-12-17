module

public import ResolvableDesigns.RequestSplit
import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section
namespace Designs.Resolvable.Requests
open Finset
open scoped Classical
noncomputable section

open Batches Greedy Exchange
variable {ι : Type} {n k t q m r h H d : ℕ} {x : Fin n} {y : Fin r}
  {s S : Finset ι} {u v : ι} {K : Board n r} {F G D : Family n k}
  {a κ δ ε γ : ℝ}
variable {R : ι → Request n r} {c : Key r} {b : Bin r} {f : ι → ℕ} {j : ℕ}
variable [NeZero r]

def window (hr : q ≤ r) (i : Fin r) :=
  (univ : Finset (Fin q)).image fun z => i + Fin.castLE hr z

def origins (hr : q ≤ r) (y : Fin r) :=
  insert y ((univ : Finset (Fin q)).image fun z => y - Fin.castLE hr z)

omit [NeZero r] in
theorem origins_size (hr : q ≤ r) (y : Fin r) : (origins hr y).card ≤ q+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans_eq (by simp)) _)

omit [NeZero r] in
theorem window_size (hr : q ≤ r) (i : Fin r) : (window hr i).card = q := by
  have inj : Function.Injective (fun z : Fin q => i + Fin.castLE hr z) := by
    intro u v w
    have t : Fin.castLE hr u = Fin.castLE hr v := add_left_cancel w
    exact Fin.ext (congrArg (@Fin.val r) t)
  rw [window,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

/-- Each pair obtains helpers from a cyclic interval. Thus the load of
a colour is charged to primary loads at at most q+1 colours. -/
theorem helpers (hq : 2 ≤ q) (hr : q ≤ r) (c : Key r) :
    ∃ (names : Fin q ↪ Fin r) (tones : Fin 3 → Fin q),
      names ∘ tones = paintPair c ∧
      ∀ y ∈ univ.image names, ∃ z ∈ origins hr y, has c z := by
  let P : Finset (Fin r) := {c.1,c.2}
  have lp : P.card ≤ q := (card_le_two).trans hq
  have le : q ≤ (P ∪ window hr c.1).card :=
    (window_size hr _).symm.le.trans (card_le_card subset_union_right)
  obtain ⟨V,sub,big,size⟩ := exists_subsuperset_card_eq subset_union_left lp le
  let e : Fin q ≃ ↥V := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  let names : Fin q ↪ Fin r := e.toEmbedding.trans (Function.Embedding.subtype fun z => z ∈ V)
  have w (i : Fin 3) : paintPair c i ∈ V := sub (by unfold paintPair;split <;> simp [P])
  let tones := fun i => e.symm ⟨paintPair c i,w i⟩
  refine ⟨names,tones,?_,?_⟩
  · funext i
    exact congrArg Subtype.val (e.apply_symm_apply ⟨paintPair c i,w i⟩)
  · intro y g
    obtain ⟨i,_,rfl⟩ := mem_image.mp g
    rcases mem_union.mp (big (show names i ∈ V from (e i).property)) with a|a
    · exact ⟨_,mem_insert_self _ _,by simpa [has,P] using a⟩
    obtain ⟨j,_,l⟩ := mem_image.mp a
    exact ⟨c.1,mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,(eq_sub_iff_add_eq.mpr l).symm⟩),
      Or.inl rfl⟩

end
end Designs.Resolvable.Requests
