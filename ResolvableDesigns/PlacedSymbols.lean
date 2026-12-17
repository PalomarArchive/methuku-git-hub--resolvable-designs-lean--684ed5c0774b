module

public import ResolvableDesigns.SymbolCount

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

def paths (P : R.Index → Wire n r) (c : Cell n r) (j : (R.D c).Path) :=
  P ⟨c,.inl j⟩

def extra (P : R.Index → Wire n r) (c : Cell n r) (t : R.T c) :=
  (P ⟨c,.inr t⟩).a

def initial (P : R.Index → Wire n r) (v : V) := P (R.incoming v)

theorem from_source (a : R.labels.Placed P q K) : S.Placed q K (initial P) := by
  refine ⟨fun v => a.good.num (R.incoming v),
    fun u v => a.good.outside (R.incoming u) (R.incoming v),?_,
    fun v => a.main (R.incoming v),fun v => a.first (R.incoming v) (by exact rfl),
    fun v => a.second (R.incoming v) (by exact rfl)⟩
  intro u v b ne
  exact a.good.clear (R.incoming u) (R.incoming v)
    (mem_image_of_mem R.incoming b) (fun e => ne (R.inc_inj e))

theorem from_cell (a : R.labels.Placed P q K) (t : ∀ i, Near L q i i) (c : Cell n r) :
    Diagram.Data (R.D c) K L c.1 c.2 (paths P c) (extra P c) := by
  have z (j : (R.D c).Path) : q (paths P c j).a = q c.2 := a.good.num ⟨c,.inl j⟩
  refine ⟨?_,fun j => a.good.outside ⟨c,.inl j⟩ ⟨c,.inl j⟩ rfl,?_,
    fun j => a.main ⟨c,.inl j⟩,fun j => a.first ⟨c,.inl j⟩ rfl,
    fun j => a.second ⟨c,.inl j⟩ rfl,
    fun j => t _ _ _ (z j) rfl,fun j y => t c.2 _ _ (z j) (a.good.num ⟨c,.inr y⟩)⟩
  · intro j k e
    by_contra u
    exact a.good.inj ⟨c,.inl j⟩ ⟨c,.inl k⟩ rfl (by simpa using u) e
  · intro j y
    exact a.good.inj ⟨c,.inl j⟩ ⟨c,.inr y⟩ rfl (by simp)

theorem ends_sum {A : Type} [AddCommMonoid A] (S : Source V Ω n r) (f : V → A) :
    ∑ c : Cell n r, ∑ v : Ends S c, f v.val = ∑ v, f v := by
  have u (c : Cell n r) : ∑ v : Ends S c, f v.val = ∑ v ∈ fibre (cell S) c, f v := by
    have e : S.atCell c.1 c.2 = fibre (cell S) c := by
      ext v;simp [fibre,cell,Source.atCell,Prod.ext_iff]
    rw [← e]
    exact sum_attach _ f
  rw [sum_congr rfl (fun c _ => u c)]
  apply Eq.trans _ (Diagram.fibre_sum (cell S) f)
  exact sum_congr rfl fun c _ => (sum_attach _ f).symm

theorem local_cell (S : Source V Ω n r) {c : Cell n r} (v : Ends S c) : cell S v.val = c :=
  Prod.ext (mem_filter.mp v.property).2.1 (mem_filter.mp v.property).2.2

theorem local_slot {c : Cell n r} (v : Ends S c) :
    (⟨c,.inl (.inl v)⟩ : R.Index) = R.incoming v.val := R.old_iff.mp rfl

end Scheme

end
end Designs.Resolvable.Layout
