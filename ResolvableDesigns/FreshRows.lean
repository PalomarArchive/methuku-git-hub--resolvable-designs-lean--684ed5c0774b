module

public import ResolvableDesigns.SymbolicPlan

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
abbrev Bill (r : ℕ) := Fin r → ℤ
def tick (i : Fin r) : Bill r := fun y => if y = i then 1 else 0
def tab (S : Finset (Fin r)) : Bill r := ∑ i ∈ S, tick i
def spreadRow (x : Fin n) (S : Finset (Fin r)) : Sheet n r := ∑ i ∈ S, dot x i

variable {a b : Bill r}

theorem tab_apply (S : Finset (Fin r)) (i : Fin r) :
    tab S i = if i ∈ S then 1 else 0 := by simp [tab,tick,Finset.sum_apply]

/-- Defer a family of rows of prescribed colours. Each must avoid
K. Its full set of colour cells is then added to the fixed output. -/
def Fresh (K : Board n r) (L : Fin r → Finset (Fin r)) (h : ℕ)
    (f : Ω → Sheet n r) (a : Bill r) :=
  ∃ (I : Type) (_ : Fintype I) (R : I → Finset (Fin r)),
    (∀ i, (R i).card ≤ h) ∧ (∑ i, tab (R i)) ≤ a ∧
    ∀ z : I → Fin n, (∀ i, ∀ j ∈ R i, z i ∉ K j) →
      Makes L h (fun ω => f ω + ∑ i, spreadRow (z i) (R i))

theorem Makes.fresh (v : Makes L h f) : Fresh K L h f 0 := by
  refine ⟨Empty,inferInstance,Empty.elim,fun i => Empty.elim i,by simp,?_⟩
  exact fun _ _ => v.eq (by simp)

theorem Fresh.trans (u : Fresh K L h f a) (e : ∀ ω, f ω = g ω) (d : a ≤ b) :
    Fresh K L h g b := by
  obtain ⟨J,k,R,w,z,p⟩ := u
  exact ⟨J,k,R,w,z.trans d,fun y r => (p y r).eq fun ω => by rw [e]⟩

theorem Fresh.eq (u : Fresh K L h f a) (e : ∀ ω, f ω = g ω) : Fresh K L h g a :=
  u.trans e le_rfl

theorem Fresh.add (v : Fresh K L h f a) (w : Fresh K L h g b) :
    Fresh K L h (fun ω => f ω + g ω) (a + b) := by
  obtain ⟨I,l,A,r,c,t⟩ := v
  obtain ⟨J,m,B,d,q,s⟩ := w
  refine ⟨I ⊕ J,inferInstance,Sum.elim A B,?_,?_,?_⟩
  · rintro (i|i)
    · exact r i
    · exact d i
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using add_le_add c q
  · intro z y
    have a := t (fun i => z (.inl i)) (fun i => y (.inl i))
    have b := s (fun j => z (.inr j)) (fun j => y (.inr j))
    apply (a.add b).eq
    intro ω
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    abel

theorem Fresh.sum {v : I → Ω → Sheet n r} {q : I → Bill r}
    (a : ∀ i ∈ S, Fresh K L h (v i) (q i)) :
    Fresh K L h (fun ω => ∑ i ∈ S, v i ω) (∑ i ∈ S, q i) := by
  induction S using Finset.induction_on with
  | empty => simpa using ((Offers.zero (n := n) (Ω := Ω) L).makes h).fresh (K := K)
  | @insert i S no ih =>
    have p := ih fun j hj => a j (mem_insert_of_mem hj)
    exact ((a i (mem_insert_self _ _)).add p).trans
      (fun _ => by rw [sum_insert no]) (by rw [sum_insert no])

theorem Fresh.defer [Fintype I] {R : I → Finset (Fin r)} (w : ∀ i, (R i).card ≤ h)
    (z : (∑ i, tab (R i)) ≤ a) (t : ∀ v : I → Fin n, (∀ i, ∀ j ∈ R i, v i ∉ K j) →
      Makes L h (fun ω => f ω + ∑ i, spreadRow (v i) (R i))) :
    Fresh K L h f a := ⟨I,inferInstance,R,w,z,t⟩

end
end Designs.Resolvable.Select
