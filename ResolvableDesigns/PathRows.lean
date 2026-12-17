module

public import ResolvableDesigns.FirstCells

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
variable [Fintype U] {P : U → Wire n r} {A : U → Fin r} {z : U → Fin n}
namespace Labels


def reserve (E : Labels U n r) (A : U → Fin r) (u : U) :=
  if E.path u then ({E.y u,A u} : Finset (Fin r)) else ∅

def wires (A : U → Fin r) (z : U → Fin n) (u : U) : Wire n r := ⟨A u,z u⟩

omit [Fintype U] in
theorem reserve_bound (E : Labels U n r) (A : U → Fin r) (u : U) :
    (E.reserve A u).card ≤ 1028 := by
  unfold reserve
  split
  · apply (card_insert_le _ _).trans; simp
  · simp

theorem reserve_budget (a : E.Private q A)
    (w : Width E X p q g δ) (d : 0 ≤ δ)
    (z : ∀ i, (uses univ A i:ℝ) ≤ ε*n) :
    budget (∑ u, tab (E.reserve A u)) (δ+ε) n := by
  let P := wires A E.x
  have b : budget (E.demand P) (δ+ε) n := demand_bound w d z
  apply b.weaken
  apply sum_le_sum
  intro u _
  have e := (a.outside u u rfl).symm
  unfold reserve
  split
  · rw [tab,sum_insert (by simpa using e),sum_singleton];exact le_rfl
  · rw [tab,sum_empty]
    exact add_nonneg (Diagram.tick_nonneg _) (Diagram.tick_nonneg _)

theorem place (a : E.Private q A)
    (v : Placement univ (E.reserve A) (X ⊔ E.topBoard A) W z α) :
    E.Placed (wires A z) q (X ⊔ E.topBoard A ⊔ W) := by
  refine ⟨a,fun _ => mem_union_left _ (mem_union_right _ top_mem),?_,?_⟩
  · intro u d
    exact mem_union_right _ (v.on u (mem_univ _) _ (by simp [reserve,d]))
  · intro u d
    exact mem_union_right _ (v.on u (mem_univ _) _ (by simp [reserve,d,wires]))

theorem full_mark (a : E.Private q A) (v : Placement univ (E.reserve A)
    (X ⊔ E.topBoard A) W z α) :
    mark (E.topBoard A ⊔ W) = E.total (wires A z) := by
  rw [mark_join (fun i => (v.free i).symm.mono_left subset_union_right),
    top_mark a,v.mark_eq,total,← sum_add_distrib]
  rfl

end Labels

structure Scales (n r t g : ℕ) (δ ε α β η : ℝ) : Prop where
  cap : Capacity n r 1028 α β
  pos : 0 ≤ δ
  small : δ ≤ 1/16
  tiny : 32*δ ≤ ε
  bill : 1028*(δ+ε) ≤ β
  groups : 16 ≤ g
  colours : 0 < r
  many : 2 ≤ ε*n
  rows : (δ+δ+α+α)*r ≤ η*(n:ℝ)^(t-1)
  cols : β+β ≤ η

variable {t : ℕ}

theorem Scales.low (s : Scales n r t g δ ε α β η) : δ+ε ≤ β := by
  linarith only [s.pos,s.tiny,s.bill]

theorem Scales.twice (s : Scales n r t g δ ε α β η) : (δ+ε)+(δ+ε) ≤ β := by
  linarith only [s.pos,s.tiny,s.bill]

end
end Designs.Resolvable.Layout
