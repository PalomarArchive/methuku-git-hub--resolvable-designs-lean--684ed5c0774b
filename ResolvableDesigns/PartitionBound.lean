module

public import ResolvableDesigns.ReorderParts

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} [Fintype X] [DecidableEq X]
  {S : Finset X} {P : Finset (Finset X)} {n k m M B : ℕ}

theorem partition_card_bound (hk : 1 ≤ k) (h : S.card = m*k) :
    (partitions k S).card*m.factorial*k.factorial^m ≤ S.card.factorial := by
  have ex (p : partitions k S) : ∃ b : (Fin m × Fin k) ≃ S, decode b = p.val := by
    have u := mem_partitions.mp p.property
    exact u.label (Nat.eq_of_mul_eq_mul_right hk (u.total.symm.trans h))
  choose label eq using ex
  let code : (partitions k S) × Rearrange m k → ((Fin m × Fin k) ≃ S) :=
    fun t => (permute t.2).trans (label t.1)
  have a : Function.Injective code := by
    rintro ⟨p,u⟩ ⟨r,v⟩ e
    change (permute u).trans (label p) = (permute v).trans (label r) at e
    have b : p = r := by
      apply Subtype.ext
      simpa only [decode_permute,eq] using congrArg decode e
    subst r
    have : permute u = permute v := Equiv.ext fun x =>
      (label p).injective (DFunLike.congr_fun e x)
    rw [permute_inj hk this]
  let b : (Fin m × Fin k) ≃ S := Fintype.equivOfCardEq (by simp [h])
  have z := Fintype.card_le_of_injective code a
  rw [Fintype.card_equiv b,Fintype.card_prod,Fintype.card_coe,rearrange_card,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← h,← mul_assoc] at z
  exact z

theorem partition_bound (hk : 1 ≤ k) (hp : 0 < M) (u : S.card ≤ B) (hb : 0 < B) :
    ((partitions k S).card:ℝ) ≤ exp (cost k M S.card + 1 + log B) := by
  rcases (partitions k S).eq_empty_or_nonempty with e|⟨P,hP⟩
  · rw [e,card_empty,Nat.cast_zero]
    exact (exp_pos _).le
  have a := (mem_partitions.mp hP).total
  exact partitions_le hk hp a u hb (partition_card_bound hk a)

end
end Designs.Resolvable.Omissions
