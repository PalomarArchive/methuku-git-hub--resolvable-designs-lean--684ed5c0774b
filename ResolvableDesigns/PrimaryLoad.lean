module

public import ResolvableDesigns.ExchangeReplies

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
variable {hr : q ≤ r} {J : Bin r → Task n r q}

def primary (S : Finset ι) (R : ι → Request n r) (f : ι → ℕ) (y : Fin r) :=
  (active S R f).filter fun b => has b.1 y

theorem keys_sum (y : Fin r) : ∑ c ∈ neighbours S R y, (atKey S R c).card ≤
    (colour S R y).card := by
  apply disjoint_sum (atKey S R)
  · intro c t i p
    obtain ⟨j,u,rfl⟩ := mem_image.mp t
    obtain ⟨s,e⟩ := mem_filter.mp p
    exact mem_filter.mpr ⟨s,e.symm ▸ (mem_filter.mp u).2⟩
  · intro _ _ _ _ _ u v
    exact (mem_filter.mp u).2.symm.trans (mem_filter.mp v).2

theorem slot_count (y : Fin r) :
    (∑ c ∈ neighbours S R y, slots S R h d c)*h ≤
      (neighbours S R y).card*(2*d+1)*h + (colour S R y).card := by
  simp only [slots,sum_add_distrib,sum_const,smul_eq_mul,add_mul]
  rw [mul_add (neighbours S R y).card,add_mul]
  apply Nat.add_le_add_left
  rw [sum_mul]
  exact (sum_le_sum fun c _ => Nat.div_mul_le_self _ _).trans (keys_sum _)

theorem Split.primary_load (s : Split S S R h d f) (y : Fin r) :
    (primary S R f y).card*h ≤
      (neighbours S R y).card*(2*d+1)*h + (colour S R y).card := by
  let V := fun c => (range (slots S R h d c)).image (Prod.mk c)
  have sub : primary S R f y ⊆ (neighbours S R y).biUnion V := by
    intro b z
    obtain ⟨u,l⟩ := mem_filter.mp z
    obtain ⟨i,w,rfl⟩ := mem_image.mp u
    exact mem_biUnion.mpr ⟨(R i).key,mem_image_of_mem _ (mem_filter.mpr ⟨w,l⟩),
      mem_image.mpr ⟨f i,mem_range.mpr (s.bounded i w),rfl⟩⟩
  have l : (primary S R f y).card ≤ ∑ c ∈ neighbours S R y, slots S R h d c :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun c _ =>
      card_image_le.trans_eq (card_range _)))
  exact (Nat.mul_le_mul_right h l).trans (slot_count _)

theorem Encode.name_load (e : Encode S R f hr J) (y : Fin r) :
    atName J (active S R f) y ⊆ (origins hr y).biUnion (primary S R f) := by
  intro b t
  obtain ⟨z,a,w⟩ := e.names b y (mem_filter.mp t).2
  exact mem_biUnion.mpr ⟨z,a,mem_filter.mpr ⟨(mem_filter.mp t).1,w⟩⟩

theorem active_load : active S R f ⊆ univ.biUnion (primary S R f) :=
  fun b t => mem_biUnion.mpr ⟨b.1.1,mem_univ _,mem_filter.mpr ⟨t,Or.inl rfl⟩⟩

end
end Designs.Resolvable.Requests
