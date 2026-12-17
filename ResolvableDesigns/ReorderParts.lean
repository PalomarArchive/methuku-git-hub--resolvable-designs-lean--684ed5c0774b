module

public import ResolvableDesigns.EqualParts

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} [DecidableEq X]
  {S : Finset X} {P : Finset (Finset X)} {n k m M B : ℕ}

abbrev Rearrange (m k : ℕ) := Order m × (Fin m → Order k)

def permute (p : Rearrange m k) : Equiv.Perm (Fin m × Fin k) where
  toFun t := (p.1 t.1, p.2 t.1 t.2)
  invFun t := (p.1.symm t.1, (p.2 (p.1.symm t.1)).symm t.2)
  left_inv t := by simp
  right_inv t := by simp

theorem permute_inj (hk : 1 ≤ k) : Function.Injective (permute (m := m) (k := k)) := by
  intro p r e
  have a (i : Fin m) (j : Fin k) : (p.1 i, p.2 i j) = (r.1 i, r.2 i j) :=
    DFunLike.congr_fun e (i,j)
  apply Prod.ext
  · exact Equiv.ext fun i => congrArg Prod.fst (a i ⟨0,hk⟩)
  · exact funext fun i => Equiv.ext fun j => congrArg Prod.snd (a i j)

theorem decode_permute (p : Rearrange m k) (b : (Fin m × Fin k) ≃ S) :
    decode ((permute p).trans b) = decode b := by
  have e (i : Fin m) : (univ.image fun j => (((permute p).trans b) (i,j)).val) =
      univ.image (fun j => (b (p.1 i,j)).val) := by
    ext x
    simp only [mem_image,mem_univ,true_and,Equiv.trans_apply]
    constructor
    · rintro ⟨j,h⟩
      exact ⟨p.2 i j,h⟩
    · rintro ⟨j,h⟩
      obtain ⟨j,rfl⟩ := (p.2 i).surjective j
      exact ⟨j,h⟩
  ext A
  simp only [decode,e,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨p.1 i,h⟩
  · rintro ⟨i,h⟩
    obtain ⟨i,rfl⟩ := p.1.surjective i
    exact ⟨i,h⟩

theorem rearrange_card : Fintype.card (Rearrange m k) = m.factorial * k.factorial^m := by
  simp [Rearrange,Order,Fintype.card_perm]

end
end Designs.Resolvable.Omissions
