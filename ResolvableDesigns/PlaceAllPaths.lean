module

public import ResolvableDesigns.PathRows

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network
variable {n r h l : ℕ} {Ω V U : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K X Y : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r}
variable {m g : ℕ} {p : Fin n → Fin m} {D : Frame (Fin n) (Fin r)} {E : Labels U n r}
  {α β δ ε η : ℝ}
variable {R : U → Finset (Fin r)} {s : Finset U} {W Z : Board n r}
variable [Fintype U] {t H : ℕ} {P : U → Wire n r}

structure Positioned (E : Labels U n r) (X W : Board n r) (q : Fin r → Fin l)
    (P : U → Wire n r) (δ α β : ℝ) : Prop where
  fit : E.Placed P q (X ⊔ W)
  eq : mark W = E.total P
  clear : ∀ i, Disjoint (W i) (X i)
  row : perRow (X ⊔ W) (δ+δ+α)
  col : perCol (X ⊔ W) β
  pay : budget (fun y => 1028*E.demand P y) β n

theorem position (w : Width E X p q g δ) (s : Scales n r t g δ ε α β η) :
    ∃ P W, Positioned E X W q P δ α β := by
  obtain ⟨A,a,b,c⟩ := colour_assignment w s.pos s.tiny s.small s.many s.groups s.colours
  have p' : perCol X δ := fun i =>
    (le_add_of_nonneg_left (by positivity)).trans (w.vertical s.pos i)
  have x' : perRow X δ := fun x =>
    (le_add_of_nonneg_left (by positivity)).trans (w.horizontal s.pos x)
  have y' : perRow (E.topBoard A) δ := by
    intro x
    rw [Labels.top_rows a]
    exact (le_add_of_nonneg_right (by positivity)).trans (w.horizontal s.pos x)
  have z := p'.join (E.top_cols c)
  have v := Labels.reserve_budget a w s.pos c
  obtain ⟨f,F,g',_⟩ := assign s.cap (z.weaken s.low)
    (E.reserve_bound A) (fun y => (v y).trans
      (mul_le_mul_of_nonneg_right s.low (by positivity)))
  refine ⟨Labels.wires A f,E.topBoard A ⊔ F,?_,Labels.full_mark a g',?_,?_,?_,?_⟩
  · rw [← sup_assoc]
    exact Labels.place a g'
  · intro i
    exact disjoint_union_left.mpr ⟨Labels.top_clear b i,
      (g'.free i).mono_right subset_union_left⟩
  · rw [← sup_assoc]
    exact (x'.join y').join g'.rows
  · rw [← sup_assoc]
    exact (z.join (g'.cols v)).weaken s.twice
  · intro i
    have l : budget (E.demand (Labels.wires A f)) (δ+ε) n := Labels.demand_bound w s.pos c
    rw [Int.cast_mul]
    norm_num
    linarith only [l i,mul_le_mul_of_nonneg_right s.bill (Nat.cast_nonneg (α := ℝ) n)]

theorem Positioned.endgame (s : Scales n r t g δ ε α β η) (w : Positioned E X W q P δ α β)
    (l : ∀ i, (L i).card ≤ H)
    (f : Fresh (X ⊔ W) L 1028 (fun J : Target X Y => mark J.board + E.total P)
      (fun y => 1028 * E.demand P y)) : Select.Ready X Y 1028 H t η := by
  obtain ⟨Z,a,b,c,v⟩ := finish_rows s.cap w.col w.pay f
  refine ⟨L,W ⊔ Z,X ⊔ W ⊔ Z,l,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro x
    exact ((w.row.join a) x).trans s.rows
  · intro i
    exact ((w.col.join b) i).trans (mul_le_mul_of_nonneg_right s.cols (by positivity))
  · exact fun _ => subset_union_left.trans subset_union_left
  · exact fun _ => union_subset_union subset_union_right Subset.rfl
  · exact fun i => disjoint_union_left.mpr
      ⟨w.clear i,(c i).mono_right subset_union_left⟩
  · apply v.eq
    intro J
    rw [mark_join (fun i => (c i).symm.mono_left subset_union_right),w.eq]
    abel

end
end Designs.Resolvable.Layout
