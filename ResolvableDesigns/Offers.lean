module

public import ResolvableDesigns.CellSheets

@[expose] public section
namespace Designs.Resolvable.Select
open Finset
open scoped Classical
noncomputable section

open Requests Exchange Rectangles
variable {n k r t H : ℕ} {Ω I : Type} {x z : Fin n} {i j : Fin r}
  {L : Fin r → Finset (Fin r)} {K X Y W : Board n r}
variable {f g : Ω → Sheet n r} {S : Finset I}

/-- The exchange requests are fixed. Only their orientations can
depend on the argument of the function being implemented. -/
def Offers (L : Fin r → Finset (Fin r)) (f : Ω → Sheet n r) :=
  ∃ (I : Type) (_ : Fintype I) (R : I → Request n r),
    Local univ R L ∧ ∀ ω, ∃ e : I → Bool, ∑ i, reply (R i) (e i) = f ω

theorem Offers.zero (L : Fin r → Finset (Fin r)) :
    Offers L (fun _ : Ω => (0 : Sheet n r)) := by
  exact ⟨Empty,inferInstance,Empty.elim,fun i => Empty.elim i,
    fun _ => ⟨Empty.elim,by simp⟩⟩

theorem Offers.eq (a : Offers L f) (e : ∀ ω, f ω = g ω) : Offers L g :=
  funext e ▸ a

theorem Offers.add (a : Offers L f) (b : Offers L g) :
    Offers L (fun ω => f ω + g ω) := by
  obtain ⟨I,h,R,l,u⟩ := a
  obtain ⟨J,k,P,t,v⟩ := b
  refine ⟨I ⊕ J,inferInstance,Sum.elim R P,?_,?_⟩
  · rintro (i|j) _
    · exact l i (mem_univ i)
    · exact t j (mem_univ j)
  · intro ω
    obtain ⟨e,s⟩ := u ω
    obtain ⟨d,w⟩ := v ω
    exact ⟨Sum.elim e d,by simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,s,w]⟩

theorem Offers.sum {a : I → Ω → Sheet n r} (p : ∀ i ∈ S, Offers L (a i)) :
    Offers L (fun ω => ∑ i ∈ S, a i ω) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Offers.zero (n := n) (Ω := Ω) L)
  | @insert i S no ih =>
    have b := ih fun j h => p j (mem_insert_of_mem h)
    exact ((p i (mem_insert_self _ _)).add b).eq fun _ => by rw [sum_insert no]

theorem Offers.one (u : x ≠ z) (v : i ≠ j) (a : LocalPair L i j) (b : Ω → Bool) :
    Offers L (fun ω => diag x z i j (b ω)) :=
  ⟨Unit,inferInstance,fun _ => ⟨x,z,u,i,j,v⟩,fun _ _ => a,
    fun ω => ⟨fun _ => b ω,by simp [reply]⟩⟩

theorem Offers.comp {Λ : Type} (a : Offers L f) (u : Λ → Ω) :
    Offers L (fun i => f (u i)) := by
  obtain ⟨I,h,R,l,v⟩ := a
  exact ⟨I,h,R,l,fun i => v (u i)⟩

end
end Designs.Resolvable.Select
