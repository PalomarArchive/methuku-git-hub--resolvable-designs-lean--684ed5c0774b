module

public import ResolvableDesigns.LabelPartition

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {n k q : ℕ} {U : Fin n → Finset (Fin q)} {V : Finset (Fin n)} {C : ℝ}
  {D : Family n k} {T R : Face n k} {x : Fin n} {i j : Fin q}

theorem labels_unique (a b : Labels D U) (e : D.image (tag a) = D.image (tag b)) :
    a = b := by
  funext x
  apply Equiv.ext
  intro i
  let T := a x i
  have ht := (mem_through.mp T.property).1
  obtain ⟨R,hr,f⟩ := mem_image.mp (e ▸ (mem_image_of_mem (tag a) ht) :
    tag a T.val ∈ D.image (tag b))
  have t : T.val = R := Subtype.ext (by rw [← tag_project a ht,← tag_project b hr,f])
  have m : (x,i.val) ∈ tag b R := f.symm ▸ ((mem_tag a).mpr ⟨i.property,rfl⟩ :
    (x,i.val) ∈ tag a T.val)
  obtain ⟨_,u⟩ := (mem_tag b).mp m
  exact Subtype.ext (t.trans u.symm)

/-- Every family gives a distinct partition for every labelling of
its incidences at each point. -/
theorem family_count (k : ℕ) (U : Fin n → Finset (Fin q)) :
    (families k U).card * multiplicity U ≤ (partitions k (slots U)).card := by
  let F := Σ D : families k U, Labels D.val U
  let b : F → partitions k (slots U) :=
    fun p => ⟨p.1.val.image (tag p.2),tag_partition _⟩
  have u : Function.Injective b := by
    rintro ⟨D,a⟩ ⟨E,c⟩ eq
    have e : D.val.image (tag a) = E.val.image (tag c) := congrArg Subtype.val eq
    have y : D = E := Subtype.ext (Subset.antisymm (labels_recover a c e)
      (labels_recover c a e.symm))
    subst E
    rw [labels_unique a c e]
  have h := Fintype.card_le_of_injective b u
  unfold F at h
  rw [Fintype.card_sigma,sum_congr rfl (fun D _ => labels_card D.property),
    sum_const,smul_eq_mul,card_univ,Fintype.card_coe,Fintype.card_coe] at h
  exact h

theorem Sparse.family_bound (g : Sparse k U V C) :
    ((families k U).card:ℝ) * multiplicity U ≤
      exp (Omissions.cost k V.card (total U) + 1 + log (q*V.card:ℕ)) := by
  have u := partition_bound g.order g.pos
    ((slots_card U).le.trans g.inside.bound) (Nat.mul_pos g.qpos g.pos)
  rw [slots_card] at u
  refine le_trans ?_ u
  exact_mod_cast family_count k U

end
end Designs.Resolvable.Omissions
