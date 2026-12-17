module

public import ResolvableDesigns.PlacedSymbols

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network Inputs
variable {n r h l : ℕ} {Ω V U : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K X Y : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r} {S : Source V Ω n r}
variable [Fintype V]
namespace Scheme
variable {R : Scheme S}
variable {P : R.Index → Wire n r}

def sender (P : R.Index → Wire n r) (c : Cell n r) (ω : Ω) :=
  ∑ v : Ends S c, state c.1 c.2 (paths P c (.inl v)) (S.localBits c.1 c.2 ω v)

def receiver (P : R.Index → Wire n r) (c : Cell n r) (ω : Ω) :=
  (R.D c).feeds c.1 c.2 (paths P c) (extra P c) (S.localBits c.1 c.2 ω)

theorem sent (P : R.Index → Wire n r) (ω : Ω) :
    S.paint (initial P) ω = ∑ c, sender P c ω := by
  rw [Source.paint,← ends_sum S]
  refine sum_congr rfl fun c _ => sum_congr rfl fun v _ => ?_
  have z := local_cell S v
  have x : S.x v.val = c.1 := congrArg Prod.fst z
  have i : S.i v.val = c.2 := congrArg Prod.snd z
  rw [x,i,paths,local_slot]
  rfl

theorem fixed_path (z : R.labels.Private q (colours P)) (c : Cell n r) (j : (R.D c).Path) :
    R.labels.fixed P ⟨c,.inl j⟩ = both c.1 c.2 (paths P c j) := by
  let u : R.Index := ⟨c,.inl j⟩
  have e : c.2 ≠ (P u).a := (z.outside u u rfl).symm
  have a : R.labels.path u := rfl
  change dot c.1 (P u).a + spreadRow (P u).b
    (if R.labels.path u then {c.2,(P u).a} else ∅) = both c.1 c.2 (P u)
  rw [ite_eq_left a,spreadRow,sum_insert (by simp [e]),sum_singleton,both,add_assoc]

theorem fixed_extra (P : R.Index → Wire n r) (c : Cell n r) (j : R.T c) :
    R.labels.fixed P ⟨c,.inr j⟩ = dot c.1 (extra P c j) := by
  have a : ¬R.labels.path ⟨c,.inr j⟩ := by exact Bool.false_ne_true
  rw [Labels.fixed,Labels.pair,ite_eq_right a,spreadRow,sum_empty,add_zero]
  rfl

theorem all_cell (z : R.labels.Private q (colours P)) (c : Cell n r) (ω : Ω) :
    sender P c ω + receiver P c ω = ∑ j : R.Place c, R.labels.fixed P ⟨c,j⟩ := by
  rw [Fintype.sum_sum_type]
  simp only [fixed_path z,fixed_extra]
  rw [Fintype.sum_sum_type]
  unfold sender receiver Diagram.feeds
  have e := sum_congr (rfl : (univ : Finset (Ends S c)) = _)
    (fun v _ => complementary c.1 c.2 (paths P c (.inl v)) (S.localBits c.1 c.2 ω v))
  rw [sum_add_distrib] at e
  rw [← e]
  abel

theorem all_cells (z : R.labels.Private q (colours P)) (ω : Ω) :
    S.paint (initial P) ω + ∑ c, receiver P c ω = R.labels.total P := by
  rw [sent,← sum_add_distrib,Labels.total,Fintype.sum_sigma]
  exact sum_congr rfl fun c _ => all_cell z c ω

end Scheme

end
end Designs.Resolvable.Layout
