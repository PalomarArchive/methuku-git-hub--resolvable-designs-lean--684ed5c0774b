module

public import ResolvableDesigns.WholeDemand

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network Inputs
variable {n r h l : ℕ} {Ω V U : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K X Y : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r} {S : Source V Ω n r}
variable {m g w : ℕ} {p : Fin n → Fin m} {D : Frame (Fin n) (Fin r)} {E : Labels U n r}
  {α β δ ε η : ℝ}

def expanded (D : Frame (Fin n) (Fin r)) (q : Fin r → Fin l) (i : Fin r) :=
  insert i (partners D i) |>.biUnion fun j => fibre q (q j)

def around (D : Frame (Fin n) (Fin r)) (q : Fin r → Fin l) (y : Fin r) :=
  (fibre q (q y)).biUnion (expanded D q)

def limit (g : ℕ) := 4*g*((4100*g+1)*(4*g))

theorem full_class {u : Fin r} (a : q u = q i) : u ∈ around D q i := by
  apply mem_biUnion.mpr
  refine ⟨i,in_fibre.mpr rfl,?_⟩
  exact mem_biUnion.mpr ⟨i,mem_insert_self _ _,in_fibre.mpr a⟩

theorem near_self (D : Frame (Fin n) (Fin r)) (q : Fin r → Fin l) (i) :
    Near (around D q) q i i := by
  intro u v a b y m
  rcases m with rfl|rfl
  · exact ⟨full_class rfl,full_class (b.trans a.symm)⟩
  · exact ⟨full_class (a.trans b.symm),full_class rfl⟩

theorem partner {j u v : Fin r} (a : q u = q i) (b : q v = q j)
    (d : D.joint i j) : v ∈ around D q u :=
  mem_biUnion.mpr ⟨i,in_fibre.mpr a.symm,mem_biUnion.mpr
    ⟨j,mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,d⟩),in_fibre.mpr b⟩⟩

theorem near_rect (q : Fin r → Fin l) (i j) (e : D.joint i j) :
    Near (around D q) q i j := by
  have z : D.joint j i := by
    obtain ⟨u,p,r,t⟩ := e
    exact ⟨u,r,p,t⟩
  intro x y a b u m
  rcases m with rfl|rfl
  · exact ⟨full_class rfl,partner a b e⟩
  · exact ⟨partner b a z,full_class rfl⟩

theorem union_bound {A B : Type} [DecidableEq B] {S : Finset A} {f : A → Finset B} {b c : ℕ}
    (s : S.card ≤ b) (h : ∀ i, (f i).card ≤ c) : (S.biUnion f).card ≤ b*c := by
  apply card_biUnion_le.trans
  exact (sum_le_sum fun i _ => h i).trans (by simpa using Nat.mul_le_mul_right c s)

theorem partner_bound (b : Classes g q) (e : ∀ y, (partners D y).card ≤ 4100*g)
    (i : Fin r) : (around D q i).card ≤ limit g := by
  unfold around limit
  apply union_bound (b.size (q i)).2
  intro j
  unfold expanded
  exact union_bound ((card_insert_le _ _).trans (Nat.add_le_add_right (e j) _))
    fun t => (b.size _).2

end
end Designs.Resolvable.Layout
