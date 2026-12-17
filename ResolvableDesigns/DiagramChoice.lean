module

public import ResolvableDesigns.DiagramPaths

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

omit [Fintype T] [Fintype B] [Fintype V] in
theorem incoming_one {s : V → Bool} {u : B → T} (l : Function.Injective D.input)
    (p : Function.Injective u) (a : ∀ b, u b ∈ D.stage b)
    (w : ∀ t, (∃ b, u b = t) ↔ serves s D.input t)
    (t : T) : ∃! i : D.Path, D.finish i = t ∧ signal s D u i = true := by
  by_cases m : ∃ b, u b = t
  · obtain ⟨b,rfl⟩ := m
    refine ⟨.inr ⟨b,⟨u b,a b⟩⟩,⟨rfl,by simp [signal]⟩,?_⟩
    rintro (v|⟨c,j⟩) ⟨i,h⟩
    · have z : s v = false := (w (u b)).mp ⟨b,rfl⟩ v i
      simp [signal,z] at h
    · have z : j.val = u c := of_decide_eq_true h
      have e := p (show u c = u b from z.symm.trans i)
      subst c
      have q : j = ⟨u b,a b⟩ := Subtype.ext z
      rw [q]
  · have z := mt (w t).mpr m
    unfold serves at z
    push Not at z
    obtain ⟨v,rfl,h⟩ := z
    refine ⟨.inl v,⟨rfl,by simpa [signal] using h⟩,?_⟩
    rintro (y|⟨b,i⟩) ⟨e,f⟩
    · exact congrArg Sum.inl (l e)
    · have a : i.val = u b := of_decide_eq_true f
      exact (m ⟨b,a.symm.trans e⟩).elim

theorem settings (h : Supports D s) :
    ∃ (u : Ω → ∀ b, ↥(D.stage b)) (v : Ω → ∀ t, ↥(D.atRight t)) (r : Ω → D.Path → Bool),
      (∀ ω x, r ω (.inl x) = s ω x) ∧
      (∀ ω b j, r ω (.inr ⟨b,j⟩) = decide (j = u ω b)) ∧
      ∀ ω t (j : ↥(D.atRight t)), r ω j = decide (j = v ω t) := by
  choose a i l m using h.routing
  choose w g k using fun ω => incoming_one h.inputs (i ω) (l ω) (m ω)
  refine ⟨fun ω b => ⟨_,l ω b⟩,
    fun ω t => ⟨_,in_fibre.mpr (g ω t).1⟩,fun ω => signal (s ω) D (a ω),
    fun _ _ => rfl,?_,?_⟩
  · intro ω b j
    simp only [signal]
    rw [decide_eq_decide,Subtype.ext_iff]
  · intro ω t j
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    constructor
    · intro z
      exact Subtype.ext (k ω t _ ⟨in_fibre.mp j.property,z⟩)
    · rintro rfl
      exact (g ω t).2

end Diagram

end
end Designs.Resolvable.Network
