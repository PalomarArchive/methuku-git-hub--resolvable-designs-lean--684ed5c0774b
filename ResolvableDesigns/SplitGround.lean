module

public import ResolvableDesigns.CleanGround
public import ResolvableDesigns.TileGround

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q l d : ℕ} {V : Finset (Fin n)} {R : Roots n l}
  {x : Fin n} {u : Fin l} {T : Face n k} {A : Face n (2*k)}
  {B D : Family n k} {G : Family n (2*k)} {ε η β ρ : ℝ}

def partSize (k : ℕ) (i : Fin 4) := if i.val < 2 then k-1 else 1

theorem split_ground (hk : 1 ≤ k) (A : Face n (2*k)) :
    ∃ T : Tile n k, T.ground = A.val := by
  let I := Σ i : Fin 4, Fin (partSize k i)
  have e : Fintype.card I = Fintype.card A.val := by
    rw [Fintype.card_coe,A.property]
    unfold I
    rw [Fintype.card_sigma,sum_congr rfl (fun i _ => Fintype.card_fin (partSize k i))]
    simp only [Fin.sum_univ_succ,partSize]
    norm_num
    omega
  let f := Fintype.equivOfCardEq e
  let X (i : Fin 4) := univ.image fun j : Fin (partSize k i) => (f ⟨i,j⟩).val
  have sep (i j : Fin 4) (ne : i ≠ j) : Disjoint (X i) (X j) := by
    apply disjoint_left.mpr
    intro x h g
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    obtain ⟨v,_,t⟩ := mem_image.mp g
    exact ne (congrArg Sigma.fst (f.injective (Subtype.ext t))).symm
  have size (i : Fin 4) : (X i).card = partSize k i := by
    unfold X
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    intro j l u
    have g := f.injective (Subtype.ext u)
    exact eq_of_heq (Sigma.mk.inj g).2
  refine ⟨⟨X,sep,size⟩,?_⟩
  change univ.biUnion X = A.val
  ext x
  rw [mem_biUnion]
  constructor
  · rintro ⟨i,_,u⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp u
    exact (f _).property
  · intro u
    obtain ⟨⟨i,j⟩,v⟩ := f.surjective ⟨x,u⟩
    exact ⟨i,mem_univ _,mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val v⟩⟩

end
end Designs.Resolvable.Exchange
