module

public import ResolvableDesigns.EmpiricalBound
public import ResolvableDesigns.PairCost

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {n k q : ℕ} {U : Fin n → Finset (Fin q)} {V : Finset (Fin n)} {σ C : ℝ}

/-- Two colourings of a family give one bijection of the colours
in use at each point, by following the same block. -/
abbrev Maps (U : Fin n → Finset (Fin q)) := ∀ x, Equiv.Perm (U x)

def extend (S : Finset (Fin q)) (e : Equiv.Perm S) : Order q :=
  e.extendDomain (p := fun i => i ∈ S) (Equiv.refl _)

theorem extend_apply {S : Finset (Fin q)} (e : Equiv.Perm S) (i : S) :
    extend S e i.val = (e i).val :=
  Equiv.Perm.extendDomain_apply_image e (p := fun i => i ∈ S) (Equiv.refl _) i

theorem full_bijective {S : Finset (Fin q)} (h : S = univ) :
    Function.Bijective (extend S) := by
  have a : Function.Injective (extend S) := by
    intro e f eq
    apply Equiv.ext
    intro i
    apply Subtype.ext
    rw [← extend_apply,← extend_apply,eq]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨a,by
    simp [Order,Fintype.card_perm,h]⟩

def full (U : Fin n → Finset (Fin q)) := univ.filter fun x => U x = univ

def law (U : Fin n → Finset (Fin q)) (f : Maps U) :=
  freq (full U) (fun x => extend (U x) (f x))

theorem law_mass (ne : (full U).Nonempty) (f : Maps U) : ∑ w, law U f w = 1 :=
  freq_mass ne _

theorem law_nonneg (f : Maps U) (w : Order q) : 0 ≤ law U f w :=
  freq_nonneg _ _ w

def multiplicity (U : Fin n → Finset (Fin q)) := ∏ x, (U x).card.factorial

theorem maps_card (U : Fin n → Finset (Fin q)) :
    Fintype.card (Maps U) = multiplicity U := by
  simp [Maps,Fintype.card_pi,Fintype.card_perm,multiplicity]

theorem map_count (ne : (full U).Nonempty) :
    (∑ f : Maps U, exp ((full U).card * kl (law U f))) ≤
      (((full U).card:ℝ)+1)^q.factorial * multiplicity U := by
  rw [← maps_card]
  simpa only [Order,Fintype.card_perm,Fintype.card_fin,Maps,law] using
    empirical_bound (Y := Order q) (Z := fun x => Equiv.Perm (U x))
      (r := fun x => extend (U x)) ne (fun _ h => full_bijective (mem_filter.mp h).2)

end
end Designs.Resolvable.Omissions
