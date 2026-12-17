module

public import ResolvableDesigns.FreshArms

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

def due (P : I → Wire n r) (i c : Fin r) :=
  (tick i + ∑ j, tick (P j).a) + pairs P c

theorem fresh_rest [Nonempty Ω] (u : Ω → I)
    (s : ∀ j, x ∈ K (P j).a) (a : ∀ j, (P j).b ∈ K i)
    (d : ∀ j, (P j).a ≠ c) (p : ∀ j, (P j).a ≠ i)
    (e : Function.Injective (colours P)) (l : ∀ j, LocalPair L (P j).a c)
    (w : ∀ j, LocalPair L (P j).a i) (b : Fintype.card I+1 ≤ h) :
    Fresh K L h (fun ω => dot x c +
      ∑ j, state x i (P j) (!(decide (j = u ω)))) (due P i c) := by
  let R : Option I → Finset (Fin r)
    | none => headSet P i
    | some j => {c,(P j).a}
  refine Fresh.defer (R := R) ?_ ?_ ?_
  · rintro (_|j)
    · exact (card_insert_le _ _).trans ((Nat.add_le_add_right
        (card_image_le.trans_eq card_univ) _).trans b)
    · exact (card_insert_le _ _).trans (by simpa using two_le u b)
  · rw [Fintype.sum_option]
    exact (congrArg₂ (·+·) (head_tab P i e p) (pair_tab P c d)).le
  · intro z t
    have v (j) : x ≠ z (some j) :=
      fun m => t (some j) (P j).a (by simp [R]) (m ▸ s j)
    have f (j) : z none ≠ (P j).b :=
      fun m => t none i (by simp [R,headSet]) (m.symm ▸ a j)
    apply (make_rest u v f d p e l w b).eq
    intro ω
    rw [Fintype.sum_option]
    simp only [R,further,head_spread _ _ e p]
    rw [pair_spread P c d]
    abel

end
end Designs.Resolvable.Select
