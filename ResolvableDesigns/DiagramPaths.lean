module

public import ResolvableDesigns.ChoiceDiagram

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

/-- An internal path has a left node and a right node. Input paths
come with their left ends already specified. -/
abbrev Link (D : Diagram V B T) := Σ b, ↥(D.stage b)
abbrev Path (D : Diagram V B T) := V ⊕ Link D

def finish (D : Diagram V B T) : D.Path → T
  | .inl v => D.input v
  | .inr p => p.2.val

def atRight (D : Diagram V B T) (t) := fibre D.finish t

def signal (s : V → Bool) (D : Diagram V B T) (u : B → T) : D.Path → Bool
  | .inl v => s v
  | .inr p => decide (p.2.val = u p.1)

theorem link_count (h : Supports D s) :
    Fintype.card D.Link ≤ 513 * Fintype.card B := by
  unfold Link;rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  exact (sum_le_sum fun b _ => h.outdeg b).trans_eq (by simp [mul_comm])

theorem path_count (h : Supports D s) : Fintype.card D.Path ≤ 263170*Fintype.card V := by
  unfold Path;rw [Fintype.card_sum]
  have := link_count h
  have := h.left
  omega

theorem incoming (h : Supports D s) (t) : (D.atRight t).card ≤ 1027 := by
  let f : D.Path → Option B := Sum.elim (fun _ => none) (fun p => some p.1)
  let U := univ.filter fun b => t ∈ D.stage b
  have z : (D.atRight t).card ≤ (insert none (U.image some)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro (v|⟨b,i⟩) m
      · exact mem_insert_self _ _
      have a : i.val = t := (in_fibre (f := D.finish) (x := .inr ⟨b,i⟩)).mp m
      exact mem_insert_of_mem (mem_image_of_mem some
        (show b ∈ U from mem_filter.mpr ⟨mem_univ _,a ▸ i.property⟩))
    · rintro (v|⟨b,i⟩) m (w|⟨c,j⟩) n e
      · exact congrArg Sum.inl (h.inputs ((in_fibre.mp m).trans (in_fibre.mp n).symm))
      · contradiction
      · contradiction
      · have a : b = c := Option.some.inj e
        subst c
        have r : i.val = j.val := (in_fibre.mp m).trans (in_fibre.mp n).symm
        rw [Subtype.ext r]
  exact z.trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (h.indeg t)) _))

def symbols (D : Diagram V B T) := Fintype.card D.Path + Fintype.card T

theorem symbol_count (h : Supports D s) : D.symbols ≤ 263427*Fintype.card V :=
  (Nat.add_le_add (path_count h) h.right).trans (by omega)

end Diagram

end
end Designs.Resolvable.Network
