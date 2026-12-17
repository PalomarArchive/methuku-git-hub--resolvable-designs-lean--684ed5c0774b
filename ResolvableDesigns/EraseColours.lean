module

public import ResolvableDesigns.ColumnBounds

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k q M : ℕ} {S : Board n q} {V F : Finset (Fin n)}
  {A Z : Board n q} {c d : Colouring n k q} {D E : Family n k}

def allocate (D : Family n k) (f : D → Fin q) : Colouring n k q :=
  fun i => (univ.filter fun T => f T = i).image Subtype.val

theorem allocate_copies (D : Family n k) (f : D → Fin q) :
    copies (allocate D f) = D.card := by
  have e (i : Fin q) : (allocate D f i).card = ∑ T : D, if f T = i then 1 else 0 := by
    rw [allocate,card_image_of_injective _ Subtype.val_injective]
    simp
  rw [copies,sum_congr rfl (fun i _ => e i),sum_comm]
  simp

theorem allocate_exists (h : D ⊆ blocks c) :
    ∃ f : D → Fin q, ∀ i, allocate D f i ⊆ c i := by
  have g (T : D) : ∃ i, T.val ∈ c i := by
    obtain ⟨i,_,t⟩ := mem_biUnion.mp (h T.property)
    exact ⟨i,t⟩
  choose f hf using g
  refine ⟨f,?_⟩
  intro i A ha
  obtain ⟨T,hT,rfl⟩ := mem_image.mp ha
  rw [← (mem_filter.mp hT).2]
  exact hf _

theorem Ready.erased_spread (h : Ready k M S) (D : Family n k) :
    h.sample.prob (fun c => D ⊆ blocks c) ≤ (q * rate k M)^D.card := by
  have t := Batches.cover univ h.sample.w (fun i _ => (h.sample.pos i).le)
    (univ : Finset (D → Fin q)) (fun u => D ⊆ blocks (h.sample.value u))
    (fun f u => ∀ i, allocate D f i ⊆ h.sample.value u i)
    (fun _ _ m => by obtain ⟨f,g⟩ := allocate_exists m;exact ⟨f,mem_univ _,g⟩)
  have v (f : D → Fin q) :
      h.sample.prob (fun c => ∀ i, allocate D f i ⊆ c i) ≤ rate k M ^ D.card :=
    (h.spread _).trans_eq (by rw [allocate_copies])
  refine t.trans ((sum_le_sum (s := univ) (fun f _ => v f)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    nsmul_eq_mul,Nat.cast_pow,mul_pow]

end
end Designs.Resolvable.Omissions
