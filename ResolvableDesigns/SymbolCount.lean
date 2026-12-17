module

public import ResolvableDesigns.CellSymbols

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
variable (R : Scheme S)

abbrev Place (c : Cell n r) := (R.D c).Path ⊕ R.T c

abbrev Index := Σ c, R.Place c

def cell (S : Source V Ω n r) (v : V) : Cell n r := (S.x v,S.i v)
def localize (S : Source V Ω n r) (v : V) : Ends S (cell S v) :=
  ⟨v,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩

def incoming (v : V) : R.Index := ⟨cell S v,.inl (.inl (localize S v))⟩

def old : R.Index → Option V
  | ⟨_,.inl (.inl v)⟩ => some v.val
  | _ => none

def isPath (j : R.Index) : Prop := j.2.isLeft

def mates (i : R.Index) := match R.old i with
  | none => ∅
  | some v => (S.group v).image R.incoming

theorem old_iff {v : V} {i : R.Index} : R.old i = some v ↔ i = R.incoming v := by
  constructor
  · rcases i with ⟨⟨x,y⟩,(w|k)⟩
    · rcases w with (w|w)
      · intro e
        have a : w.val = v := Option.some.inj e
        obtain ⟨w,u⟩ := w
        obtain ⟨b,c⟩ := (mem_filter.mp u).2
        dsimp only at a b c
        subst v x y
        rfl
      · simp [old]
    · simp [old]
  · rintro rfl
    rfl

theorem mates_symm (u v : R.Index) (a : u ∈ R.mates v) : v ∈ R.mates u := by
  unfold mates at a
  cases e : R.old v with
  | none => simp [e] at a
  | some t =>
    rw [e] at a
    obtain ⟨w,b,rfl⟩ := mem_image.mp a
    rw [R.old_iff.mp e]
    exact mem_image_of_mem _ (S.symm _ _ b)

def labels : Labels R.Index n r where
  cell := Sigma.fst
  path := R.isPath
  other := R.mates
  symm := R.mates_symm
  small := by
    intro u
    unfold mates
    cases R.old u with
    | none => simp
    | some v => exact card_image_le.trans (S.small v)

theorem inc_inj : Function.Injective R.incoming := by
  intro u v e
  exact Option.some.inj (congrArg R.old e)

theorem count (c : Cell n r) : R.labels.load c ≤ 263427 * (S.atCell c.1 c.2).card := by
  have p : fibre R.labels.cell c ⊆ univ.image (Sigma.mk (β := R.Place) c) := by
    rintro ⟨a,j⟩ v
    have e : a = c := in_fibre.mp v
    subst a
    exact mem_image_of_mem _ (mem_univ _)
  apply (card_le_card p).trans
  apply card_image_le.trans
  rw [card_univ];unfold Place;rw [Fintype.card_sum]
  simpa only [Diagram.symbols,Ends,Fintype.card_coe] using Diagram.symbol_count (R.ok c)

end Scheme

end
end Designs.Resolvable.Layout
