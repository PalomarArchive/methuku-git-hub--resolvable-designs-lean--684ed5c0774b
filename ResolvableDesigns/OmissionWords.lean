module

public import ResolvableDesigns.OmissionBoard

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} {n k q : ℕ} {V F : Finset (Fin n)}
  {U : Fin n → Finset (Fin q)} {c : Colouring n k q} {D : Family n k}
  {Z A : Board n q} {W : Finset X} {Y : X → Board n q} {ω C : ℝ}

theorem row_profile (a : Prescribes F A) (fit : Fits V Z A) (x : Fin n) :
    (available V Z A x).card = (colours (fun i => V \ Z i) x).card -
      (if x ∈ F then 1 else 0) := by
  have u : colours A x ⊆ colours (fun i => V \ Z i) x :=
    fun i hi => mem_colours.mpr (fit i (mem_colours.mp hi))
  have e : available V Z A x = colours (fun i => V \ Z i) x \ colours A x := by
    ext; simp [available]
  rw [e,card_sdiff_of_subset u,a.rows]

theorem missing_eq (a : Prescribes F A) (z : ∀ i, Z i ⊆ V) (fit : Fits V Z A) :
    missing (available V Z A) V = F.card + area Z := by
  rw [missing,← available_total a z fit,add_assoc,Nat.add_sub_cancel_left]

def legal (W : Finset X) (Y : X → Board n q) (V : Finset (Fin n)) (Z : Board n q) :=
  W.filter fun w => Fits V Z (Y w)

def possible (D : Family n k) (W : Finset X) (Y : X → Board n q)
    (V : Finset (Fin n)) (Z : Board n q) :=
  (legal W Y V Z).filter fun w => Exchange.Exact D (board (available V Z (Y w)))

def Few (D : Family n k) (W : Finset X) (Y : X → Board n q)
    (V : Finset (Fin n)) (Z : Board n q) (a : ℝ) :=
  ((possible D W Y V Z).card:ℝ) < W.card * exp (-a)

def bad (k : ℕ) (W : Finset X) (Y : X → Board n q)
    (V : Finset (Fin n)) (Z : Board n q) (a : ℝ) :=
  (univ : Finset (Family n k)).filter fun D =>
    Few D W Y V Z a ∧ ∃ w ∈ legal W Y V Z, D ∈ families k (available V Z (Y w))

theorem bad_sub {a : ℝ} (rows : ∀ w ∈ W, Prescribes F (Y w))
    {w : X} (hw : w ∈ legal W Y V Z) :
    bad k W Y V Z a ⊆ families k (available V Z (Y w)) := by
  intro D h
  obtain ⟨_,_,u,hu,m⟩ := mem_filter.mp h
  obtain ⟨p,f⟩ := mem_filter.mp hu
  obtain ⟨p',f'⟩ := mem_filter.mp hw
  exact mem_families.mpr fun x => by
    rw [mem_families.mp m,row_profile (rows _ p) f,row_profile (rows _ p') f']

theorem few_support {a : ℝ} (h : D ∈ bad k W Y V Z a) :
    (((legal W Y V Z).filter fun w => ((ways D (available V Z (Y w))).card:ℝ) ≠ 0).card:ℝ)
      ≤ W.card * exp (-a) := by
  have e : Few D W Y V Z a := (mem_filter.mp h).2.1
  simpa [Few,possible,exact_iff,← card_pos,Nat.pos_iff_ne_zero] using e.le

end
end Designs.Resolvable.Omissions
