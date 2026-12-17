module

public import ResolvableDesigns.ChoiceRoots

@[expose] public section
namespace Designs.Resolvable.Select
open Finset
open scoped Classical
noncomputable section

open Requests Exchange Rectangles
variable {n k r t H : ℕ} {Ω I : Type} {x z : Fin n} {i j : Fin r}
  {L : Fin r → Finset (Fin r)} {K X Y W : Board n r}
variable {f g : Ω → Sheet n r} {S : Finset I}
variable {h : ℕ}

/-- Each entry of the script prescribes one central block, a root,
the palette to reserve, and a colour in each outcome. -/
structure Script (I Ω : Type) (n r : ℕ) where
  root : I → Fin n
  pal : I → Finset (Fin r)
  paint : I → Ω → Fin r

namespace Script
variable [Fintype I] (J : Script I Ω n r)

def main (ω : Ω) : Sheet n r := ∑ i, dot (J.root i) (J.paint i ω)

def remainder (x : Fin n) (i : I) (ω : Ω) : Sheet n r :=
  (∑ y ∈ J.pal i, dot x y) - dot x (J.paint i ω)

def room (u : I → Fin n) :=
  ∀ i j, i ≠ j → ∀ y ∈ J.pal i, y ∈ J.pal j → u i ≠ u j

/-- A single additional point per block suffices for the test. This
test is then applied to each position different from the root. -/
structure Good (L : Fin r → Finset (Fin r)) (h : ℕ) : Prop where
  size : ∀ i, (J.pal i).card ≤ h
  valid : ∀ i ω, J.paint i ω ∈ J.pal i
  demand : ∀ y ω, (∑ i, if y ∈ J.pal i then (1:ℤ) else 0) ≤
    (h:ℤ)*(∑ i, if J.paint i ω = y then (1:ℤ) else 0)
  more : ∀ u, J.room u → Offers L (fun ω => ∑ i, J.remainder (u i) i ω)

end Script

/-- Only cells at the prescribed points and the original requests
are counted in f. The other points are supplied by the sampler. -/
def Makes (L : Fin r → Finset (Fin r)) (h : ℕ) (f : Ω → Sheet n r) :=
  ∃ (I : Type) (_ : Fintype I) (J : Script I Ω n r),
    J.Good L h ∧ Offers L (fun ω => f ω - J.main ω)

theorem Offers.makes (h : ℕ) (a : Offers L f) : Makes L h f := by
  let J : Script Empty Ω n r := ⟨Empty.elim,Empty.elim,Empty.elim⟩
  refine ⟨Empty,inferInstance,J,⟨fun i => Empty.elim i,fun i => Empty.elim i,
    by simp,?_⟩,a.eq (by simp [Script.main])⟩
  intro _ _
  exact (Offers.zero L).eq (by simp)

theorem Makes.eq (a : Makes L h f) (e : ∀ ω, f ω = g ω) : Makes L h g := funext e ▸ a

theorem Makes.add (a : Makes L h f) (b : Makes L h g) :
    Makes L h (fun ω => f ω + g ω) := by
  obtain ⟨I,l,A,p,o⟩ := a
  obtain ⟨J,m,B,q,w⟩ := b
  let C : Script (I ⊕ J) Ω n r := ⟨Sum.elim A.root B.root,
    Sum.elim A.pal B.pal,Sum.elim A.paint B.paint⟩
  refine ⟨_,inferInstance,C,⟨?_,?_,?_,?_⟩,?_⟩
  · rintro (i|i)
    · exact p.size i
    · exact q.size i
  · rintro (i|i) ω
    · exact p.valid i ω
    · exact q.valid i ω
  · intro y ω
    simp only [Fintype.sum_sum_type,C,Sum.elim_inl,Sum.elim_inr,mul_add]
    exact add_le_add (p.demand y ω) (q.demand y ω)
  · intro u d
    have r := p.more (fun i => u (.inl i))
      (fun i j ne => d _ _ (fun z => ne (Sum.inl.inj z)))
    have s := q.more (fun i => u (.inr i))
      (fun i j ne => d _ _ (fun z => ne (Sum.inr.inj z)))
    exact (r.add s).eq fun ω => by rw [Fintype.sum_sum_type];rfl
  · apply (o.add w).eq
    intro ω
    simp only [Script.main,C,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    abel

theorem Makes.sum {a : I → Ω → Sheet n r} (p : ∀ i ∈ S, Makes L h (a i)) :
    Makes L h (fun ω => ∑ i ∈ S, a i ω) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Offers.zero (n := n) (Ω := Ω) L).makes h
  | @insert i S no ih =>
    have b := ih fun j h => p j (mem_insert_of_mem h)
    exact ((p i (mem_insert_self _ _)).add b).eq fun _ => by rw [sum_insert no]

end
end Designs.Resolvable.Select
