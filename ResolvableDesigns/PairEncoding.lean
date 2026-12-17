module

public import ResolvableDesigns.DoubleColour

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {n k q : ℕ} {U : Fin n → Finset (Fin q)} {V : Finset (Fin n)} {C : ℝ}
  {D : Family n k} {T R : Face n k} {x : Fin n} {i j : Fin q}
  {c d : Colouring n k q}

theorem reconstruct_left (h : Fills D U c) (g : Fills D U d) :
    T ∈ c i ↔ ∃ j, T.val ∈ shared c d i j := by
  simp only [shared_mem]
  constructor
  · intro a
    have u := h.paint.sub _ a
    rw [← g.paint.covers] at u
    obtain ⟨j,_,m⟩ := mem_biUnion.mp u
    exact ⟨j,a,m⟩
  · rintro ⟨_,t,_⟩;exact t

theorem reconstruct_right (h : Fills D U c) (g : Fills D U d) :
    T ∈ d j ↔ ∃ i, T.val ∈ shared c d i j := by
  simpa only [shared_mem,and_comm] using (reconstruct_left (i := j) (T := T) g h)

abbrev Twins (k : ℕ) (U : Fin n → Finset (Fin q)) :=
  Σ D : families k U, ways D.val U × ways D.val U

abbrev Data (k : ℕ) (U : Fin n → Finset (Fin q)) :=
  Σ f : Maps U, ∀ i j, partitions k (pair f i j)

def encode (t : Twins k U) : Data k U :=
  let h := ways_mem.mp t.2.1.property
  let g := ways_mem.mp t.2.2.property
  ⟨relative h g,fun i j => ⟨_,shared_partition h g i j⟩⟩

def extract (b : Data k U) := fun i j => (b.2 i j).val

theorem encode_injective : Function.Injective (encode (k := k) (U := U)) := by
  rintro ⟨D,a,b⟩ ⟨E,c,d⟩ eq
  have e : shared a.val b.val = shared c.val d.val := congrArg extract eq
  have h := ways_mem.mp a.property
  have g := ways_mem.mp b.property
  have l := ways_mem.mp c.property
  have r := ways_mem.mp d.property
  have x : a.val = c.val := by
    ext i T
    rw [reconstruct_left h g,reconstruct_left l r,e]
  have y : b.val = d.val := by
    ext j T
    rw [reconstruct_right h g,reconstruct_right l r,e]
  have z : D = E := Subtype.ext (by rw [← h.paint.covers,← l.paint.covers,x])
  subst E
  rw [show a = c from Subtype.ext x,show b = d from Subtype.ext y]

end
end Designs.Resolvable.Omissions
