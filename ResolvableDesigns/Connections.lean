module

public import ResolvableDesigns.FixedAllocation

@[expose] public section
namespace Designs.Resolvable.Network
open Finset
open scoped Classical
noncomputable section

open Routing Rectangles
variable {V E Ω : Type} [Fintype V] [Fintype E] {G : Graph V E}
  {s : Ω → V → Bool} {f : E → ℤ}
variable {B T : Type} [Fintype B] [Fintype T]

/-- The right nodes are tickets. One input path ends at each marked
right node. All the other paths run from left nodes to right nodes. -/
structure Diagram (V B T : Type) where
  input : V → T
  stage : B → Finset T

def serves (s : V → Bool) (a : V → T) (t : T) := ∀ v, a v = t → s v = false

structure Supports (D : Diagram V B T) (s : Ω → V → Bool) : Prop where
  inputs : Function.Injective D.input
  left : Fintype.card B ≤ 513 * Fintype.card V
  right : Fintype.card T ≤ 257 * Fintype.card V
  outdeg : ∀ b, (D.stage b).card ≤ 513
  indeg : ∀ t, (univ.filter fun b => t ∈ D.stage b).card ≤ 1026
  routing : ∀ ω, ∃ u : B → T, Function.Injective u ∧
    (∀ b, u b ∈ D.stage b) ∧ (∀ t, (∃ b, u b = t) ↔ serves (s ω) D.input t)

omit [Fintype V] in
theorem lift_slots (a : T → V) (use : T → Prop) (q : V → ℕ)
    (h : ∀ v, (univ.filter fun t => use t ∧ a t = v).card = q v) :
    ∃ u : (Σ v, Fin (q v)) → T, Function.Injective u ∧
      (∀ b, a (u b) = b.1) ∧ ∀ t, (∃ b, u b = t) ↔ use t := by
  let S := fun v => univ.filter fun t => use t ∧ a t = v
  let e (v) : Fin (q v) ≃ ↥(S v) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (h v))).symm
  let u := fun b : Σ v, Fin (q v) => (e b.1 b.2).val
  have z (b) : use (u b) ∧ a (u b) = b.1 := (mem_filter.mp (e b.1 b.2).property).2
  refine ⟨u,?_,fun b => (z b).2,?_⟩
  · rintro ⟨v,i⟩ ⟨w,j⟩ m
    have r : v = w := (z _).2.symm.trans ((congrArg a m).trans (z _).2)
    subst w
    exact congrArg (Sigma.mk v) ((e v).injective (Subtype.ext m))
  · intro t
    constructor
    · rintro ⟨b,rfl⟩
      exact (z b).1
    · intro v
      obtain ⟨i,l⟩ := (e (a t)).surjective ⟨t,mem_filter.mpr ⟨mem_univ _,v,rfl⟩⟩
      exact ⟨⟨a t,i⟩,congrArg Subtype.val l⟩

theorem sum_slots (q : V → ℕ) (p : ∀ v, q v ≤ 513) :
    Fintype.card (Σ v, Fin (q v)) ≤ 513*Fintype.card V := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (sum_le_sum fun i _ => p i).trans_eq (by simp [mul_comm])

theorem slot_bound (G : Graph V E) (q : V → ℕ) (p : ∀ v, q v ≤ 513) (t : Ticket V E) :
    (univ.filter fun b : Σ v, Fin (q v) => t ∈ options G b.1).card ≤ 1026 := by
  let F (v) := (univ : Finset (Fin (q v))).image (Sigma.mk (β := fun v => Fin (q v)) v)
  let C := univ.filter fun x => t ∈ options G x
  have z : (univ.filter fun b : Σ v, Fin (q v) => t ∈ options G b.1) ⊆ C.biUnion F := by
    rintro ⟨v,i⟩ b
    exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp b).2⟩,
      mem_image_of_mem _ (mem_univ i)⟩
  apply (card_le_card z).trans
  apply card_biUnion_le.trans
  have h (v) : (F v).card ≤ 513 := card_image_le.trans (by simpa using p v)
  apply (sum_le_sum (fun v _ => h v)).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (clients G t)

end
end Designs.Resolvable.Network
