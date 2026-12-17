module

public import ResolvableDesigns.FreshRows

@[expose] public section
namespace Designs.Resolvable.Select
open Finset
open scoped Classical
noncomputable section

open Requests Exchange Rectangles
variable {n k r t H : ℕ} {Ω I : Type} {x z : Fin n} {i j : Fin r}
  {L : Fin r → Finset (Fin r)} {K X Y W : Board n r}
variable {f g : Ω → Sheet n r} {S : Finset I}
variable {A : I → Fin r} {b v : I → Fin n} {u : Ω → I} {c : Fin r}
variable [Fintype I] {P : I → Wire n r} {h : ℕ}
variable {a : Bill r}

def pairs (P : I → Wire n r) (i : Fin r) : Bill r :=
  ∑ a, (tick i + tick (P a).a)

def headSet (P : I → Wire n r) (i : Fin r) := insert i (univ.image (colours P))

theorem pair_tab (P : I → Wire n r) (i : Fin r) (d : ∀ j, (P j).a ≠ i) :
    ∑ j, tab {i,(P j).a} = pairs P i := by
  apply sum_congr rfl
  intro j _
  rw [tab,sum_insert (by simpa using (d j).symm),sum_singleton]

theorem head_spread (P : I → Wire n r) (i : Fin r)
    (e : Function.Injective (colours P)) (d : ∀ j, (P j).a ≠ i) (x : Fin n) :
    spreadRow x (headSet P i) = dot x i + ∑ j, dot x (P j).a := by
  have z : i ∉ univ.image (colours P) := by simp [colours,d]
  rw [spreadRow,headSet,sum_insert z,sum_image e.injOn]
  rfl

theorem head_tab (P : I → Wire n r) (i : Fin r)
    (e : Function.Injective (colours P)) (d : ∀ j, (P j).a ≠ i) :
    tab (headSet P i) = tick i + ∑ j, tick (P j).a := by
  have z : i ∉ univ.image (colours P) := by simp [colours,d]
  rw [tab,headSet,sum_insert z,sum_image e.injOn]
  rfl

theorem pair_spread (P : I → Wire n r) (i : Fin r)
    (d : ∀ j, (P j).a ≠ i) (v : I → Fin n) :
    ∑ j, spreadRow (v j) {i,(P j).a} = tips v i P univ := by
  apply sum_congr rfl
  intro j _
  rw [spreadRow,sum_insert (by simpa using (d j).symm),sum_singleton]

theorem two_le (u : Ω → I) [Nonempty Ω] (b : Fintype.card I + 1 ≤ h) : 2 ≤ h := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  have := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨u ω⟩)
  omega

theorem fresh_one [Nonempty Ω] (x : Fin n) (u : Ω → I)
    (s : ∀ i, (P i).b ∈ K (P i).a) (d : ∀ i, (P i).a ≠ c)
    (e : Function.Injective (colours P)) (l : ∀ i, LocalPair L (P i).a c)
    (z : Fintype.card I+1 ≤ h) :
    Fresh K L h (fun ω => ∑ i, state x c (P i) (decide (i = u ω))) (pairs P c) := by
  refine Fresh.defer (R := fun j => {c,(P j).a}) (fun j => ?_) (pair_tab _ _ d).le ?_
  · exact (card_insert_le _ _).trans (by simpa using two_le u z)
  · intro v t
    have a (j) : (P j).b ≠ v j := fun m => t j _ (by simp) (m ▸ s j)
    exact (make_one x u a d e l z).eq (fun ω => by rw [pair_spread P c d,add_comm])

end
end Designs.Resolvable.Select
