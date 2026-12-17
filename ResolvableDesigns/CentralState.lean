module

public import ResolvableDesigns.CentralRoom

@[expose] public section
namespace Designs.Resolvable.Centres
open Finset
open scoped Classical
noncomputable section

open Greedy Batches Filter
variable {ι : Type} {n k t v m r j h : ℕ}
  {x y : Fin n} {z : Fin r} {S U : Finset ι} {i l : ι} {K : Board n r} {F G P C : Family n k}
  {δ γ ε η : ℝ} {T : Face n k} {f : ι → Face n k}
variable {J : Pattern ι n r}

structure Partial (J : Pattern ι n r) (K : Board n r) (S : Finset ι) (t m : ℕ)
    (F P : Family n k) (j : ℕ) (U : Finset ι) (C : Family n k) : Prop where
  sub : U ⊆ S
  left : (S \ U).card = j
  done : ∃ f, Realization J K U C f
  pack : IsPacking t (P ∪ C)
  prev : Disjoint P C
  safe : Disjoint C F
  room : ∀ x, remaining J S U x + degree C {x} ≤ (auxCap k+1)*m

theorem Partial.degree (b : Partial J K S t m F P j U C) : delta 1 C ≤ (auxCap k+1)*m :=
  delta_one fun x => (Nat.le_add_left _ _).trans (b.room x)

theorem Partial.size (b : Partial J K S t m F P j U C) : C.card ≤ S.card := by
  obtain ⟨f,u⟩ := b.done
  rw [← u.image]
  exact card_image_le.trans (card_le_card b.sub)

theorem Partial.advance (hk : t ≤ k) (g : Light J K S t h δ) (e : m = ⌊δ*(n:ℝ)^(t-1)⌋₊)
    (b : Partial J K S t m F P (j+1) U C) (v : Realization J K U C f)
    (w : i ∈ S) (d : i ∉ U)
    (p : Permitted t m F P C (J.root i) (banned J K U f i) T) :
    Partial J K S t m F P j (insert i U) (insert T C) := by
  have dis := fresh hk p.away
  have old : T ∉ C := fun z => disjoint_left.mp dis (mem_union_right _ z) (mem_singleton_self T)
  have host := disjoint_host p.away
  have pack : IsPacking t ({T} : Family n k) := by
    apply Finset.sup_le
    intro L _
    exact (card_filter_le _ _).trans_eq (card_singleton T)
  refine ⟨insert_subset w b.sub,?_,⟨_,v.add d old p.root p.free⟩,?_,?_,?_,?_⟩
  · have a : S \ insert i U = (S \ U).erase i := by ext;simp;tauto
    rw [a,card_erase_of_mem (mem_sdiff.mpr ⟨w,d⟩),b.left,Nat.add_sub_cancel]
  · simpa [union_insert,union_assoc] using packing_extend hk b.pack pack p.away
  · rw [disjoint_insert_right]
    exact ⟨fun z => disjoint_left.mp dis (mem_union_left _ z) (mem_singleton_self _),b.prev⟩
  · rw [disjoint_insert_left]
    exact ⟨disjoint_singleton_left.mp host,b.safe⟩
  · intro y
    rw [degree_insert old,advance_count w d]
    have l := use_eq (pending w d J) y
    have v₁ := b.room y
    by_cases z : J.root i = y
    · rw [ite_eq_left z] at l
      split <;> omega
    have count : remaining J S U y ≤ m := by
      rw [e]
      exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (Nat.le_floor (g.roots y))
    rw [ite_eq_right z] at l
    split
    · next hy =>
        have small := p.extra y (singleton_subset_iff.mp hy) (Ne.symm z)
        rw [add_mul,one_mul];omega
    · omega

end
end Designs.Resolvable.Centres
