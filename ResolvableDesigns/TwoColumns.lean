module

public import ResolvableDesigns.ColumnBounds

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k q M : ℕ} {S : Board n q} {V F : Finset (Fin n)}
  {A Z : Board n q} {c d : Colouring n k q} {D E : Family n k}
  {T R : Face n k} {i j : Fin q} {B : Family n k}

theorem Ready.single (h : Ready k M S) (i : Fin q) (T : Face n k) :
    h.sample.prob (fun c => T ∈ c i) ≤ rate k M := by
  let d : Colouring n k q := fun j => if j = i then {T} else ∅
  have e : copies d = 1 := by
    have t (j : Fin q) : (d j).card = if j = i then 1 else 0 := by
      by_cases g : j=i <;> simp [d,g]
    simp [copies,t]
  have z := h.spread d
  rw [e,pow_one] at z
  refine le_trans ?_ z
  apply Draw.prob_le
  intro c u j
  by_cases g : j = i <;> simp [d,g,u]

theorem Ready.double (h : Ready k M S) (ne : j ≠ i) (T R : Face n k) :
    h.sample.prob (fun c => T ∈ c i ∧ R ∈ c j) ≤ rate k M ^ 2 := by
  let d : Colouring n k q :=
    fun a => if a = i then {T} else if a = j then {R} else ∅
  have t (a : Fin q) : (d a).card = (if a = i then 1 else 0) + (if a = j then 1 else 0) := by
    by_cases g : a = i
    · simp [d,g,ne.symm]
    by_cases l : a = j <;> simp [d,g,l,ne]
  have e : copies d = 2 := by simp [copies,t,sum_add_distrib]
  have z := h.spread d
  rw [e] at z
  refine le_trans ?_ z
  apply Draw.prob_le
  rintro c ⟨u,v⟩ a
  by_cases g : a = i
  · simp [d,g,u]
  by_cases l : a = j <;> simp [d,g,l,v,ne]

end
end Designs.Resolvable.Omissions
