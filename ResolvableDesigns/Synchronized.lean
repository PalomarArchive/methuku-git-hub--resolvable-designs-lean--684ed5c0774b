module

public import ResolvableDesigns.DiagramData

@[expose] public section
namespace Designs.Resolvable.Network
open Finset
open scoped Classical
noncomputable section

open Routing Rectangles
variable {V E Ω : Type} [Fintype V] [Fintype E] {G : Graph V E}
  {s : Ω → V → Bool} {f : E → ℤ}
variable {B T : Type} [Fintype B] [Fintype T]
variable {D : Diagram V B T}
namespace Diagram
open Select Requests
variable {n r h : ℕ} {K : Board n r} {L : Fin r → Finset (Fin r)} {x : Fin n} {i : Fin r}
  {P : D.Path → Wire n r} {c : T → Fin r}

theorem connect [Nonempty Ω] (a : Supports D s) (d : Data D K L x i P c) (z : 1028 ≤ h) :
    Fresh K L h (fun ω => D.feeds x i P c (s ω)) (D.cost i P c) := by
  obtain ⟨u,v,f,e,g,l⟩ := settings a
  have m (b) :
      Fresh K L h
        (fun ω => ∑ j : ↥(D.stage b),
          state x i (left (D := D) P b j) (f ω (.inr ⟨b,j⟩)))
        (pairs (left (D := D) P b) i) := by
    have inj : Function.Injective (colours (left (D := D) P b)) := by
      intro w j s
      have y : (Sum.inr (⟨b,w⟩ : D.Link) : D.Path) = .inr ⟨b,j⟩ := d.distinct s
      simpa using y
    have bnd : Fintype.card ↥(D.stage b) + 1 ≤ h := by
      rw [Fintype.card_coe]
      have := a.outdeg b;omega
    have w := fresh_one (P := left (D := D) P b) x (fun ω => u ω b)
      (fun j => d.mid (.inr ⟨b,j⟩)) (fun j => d.away (.inr ⟨b,j⟩)) inj
      (fun j => d.centre (.inr ⟨b,j⟩)) bnd
    refine w.eq fun ω => sum_congr rfl fun j _ => ?_
    rw [g];congr 1;exact decide_eq_decide.mpr Iff.rfl
  have q (t) :
      Fresh K L h
        (fun ω => dot x (c t) +
          ∑ j : ↥(D.atRight t), state x i (right (D := D) P t j) (!(f ω j)))
        (due (right (D := D) P t) i (c t)) := by
    have inj : Function.Injective (colours (right (D := D) P t)) :=
      fun _ _ e => Subtype.ext (d.distinct e)
    have bnd : Fintype.card ↥(D.atRight t) + 1 ≤ h := by
      rw [Fintype.card_coe]
      have := incoming a t;omega
    have w := fresh_rest (P := right (D := D) P t) (fun ω => v ω t)
      (fun j => d.top j.val) (fun j => d.low j.val) (fun j => d.sep j.val t)
      (fun j => d.away j.val) inj (fun j => d.pair j.val t) (fun j => d.centre j.val) bnd
    refine w.eq fun ω => congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
    rw [l];congr 2;exact decide_eq_decide.mpr Iff.rfl
  have y := Fresh.sum (S := univ) (fun b _ => m b)
  have w := Fresh.sum (S := univ) (fun t _ => q t)
  exact (y.add w).eq (fun ω => join_paths D x i P c (s ω) _ (e ω))

end Diagram

end
end Designs.Resolvable.Network
