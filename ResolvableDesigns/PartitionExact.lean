module

public import ResolvableDesigns.NumberRows

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} [Fintype X] [DecidableEq X]
  {S : Finset X} {P : Finset (Finset X)} {n k m M B : ℕ}

omit [Fintype X] in
theorem same_decode (hk : 1 ≤ k) {b c : (Fin m × Fin k) ≃ S} (e : decode b = decode c) :
    ∃ p : Rearrange m k, (permute p).trans c = b := by
  have h (i : Fin m) : ∃ j, strip b i = strip c j := by
    have g : strip b i ∈ decode b := mem_image_of_mem _ (mem_univ _)
    rw [e] at g
    obtain ⟨j,_,t⟩ := mem_image.mp g
    exact ⟨j,t.symm⟩
  choose p eq using h
  have inj : Function.Injective p := by
    intro i j u
    exact strip_inj hk b (by rw [eq i,eq j,u])
  choose f ok using fun i => same_row (eq i)
  refine ⟨⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj),f⟩,?_⟩
  exact Equiv.ext fun t => ok t.1 t.2

theorem partition_card (hk : 1 ≤ k) (h : S.card = m*k) :
    (partitions k S).card*m.factorial*k.factorial^m = S.card.factorial := by
  apply le_antisymm (partition_card_bound hk h)
  have ex (p : partitions k S) : ∃ b : (Fin m × Fin k) ≃ S, decode b = p.val := by
    have u := mem_partitions.mp p.property
    exact u.label (Nat.eq_of_mul_eq_mul_right hk (u.total.symm.trans h))
  choose label eq using ex
  let code : (partitions k S) × Rearrange m k → ((Fin m × Fin k) ≃ S) :=
    fun t => (permute t.2).trans (label t.1)
  have a : Function.Surjective code := by
    intro b
    let p : partitions k S := ⟨decode b,decode_ok b⟩
    obtain ⟨u,v⟩ := same_decode hk (show decode b = decode (label p) from (eq p).symm)
    exact ⟨(p,u),v⟩
  let b : (Fin m × Fin k) ≃ S := Fintype.equivOfCardEq (by simp [h])
  have z := Fintype.card_le_of_surjective code a
  rw [Fintype.card_equiv b,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← h,
    Fintype.card_prod,Fintype.card_coe,rearrange_card,← mul_assoc] at z
  exact z

theorem partitions_nonempty (h : S.card = m*k) : (partitions k S).Nonempty :=
  ⟨_,decode_ok (show (Fin m × Fin k) ≃ S from Fintype.equivOfCardEq (by simp [h]))⟩

end
end Designs.Resolvable.Omissions
