module

public import ResolvableDesigns.RecordAtom

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} {n k q : ℕ} {V F : Finset (Fin n)}
  {U : Fin n → Finset (Fin q)} {c : Colouring n k q} {D : Family n k}
  {Z A : Board n q} {W : Finset X} {Y : X → Board n q} {ω C : ℝ}
  {a t : ℝ} {w : X}
open Greedy
variable {B : Family n k} {η ε : ℝ}

structure Input (k : ℕ) (W : Finset X) (Y : X → Board n q) (V F : Finset (Fin n)) : Prop where
  order : 2 ≤ k
  words : W.Nonempty
  rows : ∀ w ∈ W, Prescribes F (Y w)
  sub : F ⊆ V
  room : 2*(F.card+k) ≤ V.card

namespace Input

theorem pos (g : Input k W Y V F) : 0 < V.card := by
  have := g.order
  have := g.room
  omega

theorem ready (g : Input k W Y V F) (w : W) :
    Ready k V.card (trim k V (Y w.val)) :=
  trim_ready (le_trans (by decide) g.order) g.room (g.rows w.val w.property)

def trial (g : Input k W Y V F) : Draw (X × Colouring n k q) :=
  branch W g.words (fun w => (g.ready w).sample) Prod.mk

def word (g : Input k W Y V F) (i : g.trial.Ω) := (g.trial.value i).1

def raw (g : Input k W Y V F) (i : g.trial.Ω) := (g.trial.value i).2

def paint (g : Input k W Y V F) (B : Family n k) (i : g.trial.Ω) := keep V B (g.raw i)

def record (g : Input k W Y V F) (B : Family n k) (i : g.trial.Ω) :=
  leftover V (Y (g.word i)) (g.paint B i)

def result (g : Input k W Y V F) (B : Family n k) (i : g.trial.Ω) :=
  blocks (g.paint B i)

theorem raw_valid (g : Input k W Y V F) (i : g.trial.Ω) :
    g.raw i ∈ columns k (trim k V (Y (g.word i))) :=
  mem_columns.mpr ((g.ready i.1).valid i.2)

theorem word_mem (g : Input k W Y V F) (i : g.trial.Ω) : g.word i ∈ W := i.1.property

theorem recorded (g : Input k W Y V F) (B : Family n k) (i : g.trial.Ω) :
    Recorded W Y V (g.word i) (g.paint B i) (g.record B i) :=
  ⟨mem_filter.mpr ⟨g.word_mem i,leftover_fits g.sub (g.rows _ (g.word_mem i)) _⟩,
    keep_fills g.order (g.raw_valid i)⟩

theorem trial_le (g : Input k W Y V F) (P : X × Colouring n k q → Prop)
    [DecidablePred P] {r : ℝ} (u : ∀ w : W,
      (g.ready w).sample.prob (fun c => P (w.val,c)) ≤ r) :
    g.trial.prob P ≤ r := by
  rw [trial,prob_branch]
  have p : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr g.words)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun w _ => u w))
    (inv_pos.mpr p).le).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ p.ne',one_mul]

end Input

end
end Designs.Resolvable.Omissions
