module

public import ResolvableDesigns.DiagramChoice
public import ResolvableDesigns.FreshDual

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
variable {n r : ℕ} {K : Board n r} {L : Fin r → Finset (Fin r)} {x : Fin n} {i : Fin r}
  {P : D.Path → Wire n r} {c : T → Fin r}

def left (P : D.Path → Wire n r) (b : B) (j : ↥(D.stage b)) := P (.inr ⟨b,j⟩)
def right (P : D.Path → Wire n r) (t : T) (j : ↥(D.atRight t)) := P j

/-- All path cells are reserved. The private colours need only
interact with the fixed colour and with the colours at right nodes. -/
structure Data (D : Diagram V B T) (K : Board n r) (L : Fin r → Finset (Fin r))
    (x : Fin n) (i : Fin r) (P : D.Path → Wire n r) (c : T → Fin r) : Prop where
  distinct : Function.Injective (colours P)
  away : ∀ j, (P j).a ≠ i
  sep : ∀ j t, (P j).a ≠ c t
  top : ∀ j, x ∈ K (P j).a
  low : ∀ j, (P j).b ∈ K i
  mid : ∀ j, (P j).b ∈ K (P j).a
  centre : ∀ j, LocalPair L (P j).a i
  pair : ∀ j t, LocalPair L (P j).a (c t)

def cost (D : Diagram V B T) (i : Fin r) (P : D.Path → Wire n r) (c : T → Fin r) :=
  (∑ b, pairs (left (D := D) P b) i) + ∑ t, due (right (D := D) P t) i (c t)

def feeds (D : Diagram V B T) (x : Fin n) (i : Fin r) (P : D.Path → Wire n r)
    (c : T → Fin r) (s : V → Bool) : Sheet n r :=
  (∑ t, dot x (c t)) + (∑ e : D.Link, both x i (P (.inr e))) +
    ∑ v, state x i (P (.inl v)) (!s v)

theorem fibre_sum {A Z : Type} [Fintype A] [Fintype Z] {R : Type} [AddCommMonoid R]
    (j : A → Z) (f : A → R) : ∑ z, ∑ a : ↥(fibre j z), f a = ∑ a, f a := by
  have e (z) : ∑ a : ↥(fibre j z), f a = ∑ a ∈ fibre j z, f a := sum_attach _ f
  rw [sum_congr rfl (fun z _ => e z)]
  exact sum_fiberwise_of_maps_to (g := j) (fun _ _ => mem_univ _ ) _

theorem join_paths (D : Diagram V B T) (x : Fin n) (i : Fin r) (P : D.Path → Wire n r)
    (c : T → Fin r) (s : V → Bool) (f : D.Path → Bool)
    (a : ∀ v, f (.inl v) = s v) :
    (∑ b, ∑ j : ↥(D.stage b), state x i (left (D := D) P b j) (f (.inr ⟨b,j⟩))) +
    (∑ t, (dot x (c t) +
        ∑ j : ↥(D.atRight t), state x i (right (D := D) P t j) (!(f j)))) =
      D.feeds x i P c s := by
  have h : (∑ t, ∑ j : ↥(D.atRight t), state x i (P j) (!(f j))) =
      ∑ j, state x i (P j) (!(f j)) :=
    fibre_sum D.finish (fun j => state x i (P j) (!(f j)))
  have h' := Fintype.sum_sigma (fun e : D.Link => state x i (P (.inr e)) (f (.inr e)))
  simp only [left,right,sum_add_distrib]
  rw [h,Fintype.sum_sum_type,← h']
  simp only [a,feeds]
  rw [add_left_comm,add_left_comm _ (∑ v, state x i (P (.inl v)) (!s v)),
    ← sum_add_distrib]
  simp only [complementary]
  abel

end Diagram

end
end Designs.Resolvable.Network
