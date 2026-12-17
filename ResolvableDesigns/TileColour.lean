module

public import ResolvableDesigns.TileUse

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

variable {n k r m : ℕ} {x y z : Fin n} {a i : Fin 4} {w : Fin 5}
  {b : Bool} {j : Fin r}

namespace Tile
variable (A : Tile n k) (f : Fin 3 → Fin r)

theorem separate (g : A.legal (.attach x y)) :
    Disjoint (insert x (A.part 0)) (insert y (A.part 1)) := by
  have e : x ≠ y := g.2
  rw [disjoint_insert_left,disjoint_insert_right]
  exact ⟨fun h => (mem_insert.mp h).elim e (fun m => A.left_off g (A.part_sub _ m)),
    fun m => A.right_off g (A.part_sub _ m),A.dis _ _ (by decide)⟩

theorem double (g : A.legal (.attach x y)) (hk : 1 ≤ k) (b : Bool) :
    Exact (A.blocks hk (.attach x y) g)
      (A.used f (.attach x y) (endState b) ⊔ (Job.attach x y).onRoots f b) := by
  let T := A.rootBlock hk x (A.left_off g) 0 (by decide)
  let U := A.rootBlock hk y (A.right_off g) 1 (by decide)
  let i := f (leftTone b)
  let j := f (rightTone b)
  have dis : Disjoint T.val U.val := A.separate g
  have ne : T ≠ U := by
    intro h
    have e : x ∈ T.val := mem_insert_self _ _
    exact disjoint_left.mp dis e (h ▸ e)
  have eq : A.used f (.attach x y) (endState b) ⊔ (Job.attach x y).onRoots f b =
      onlyAt T.val i ⊔ onlyAt U.val j := by
    rw [A.attached]
    funext l
    ext z
    simp only [Job.onRoots,Pi.sup_apply,sup_eq_union,mem_union,mem_onlyAt,mem_singleton,
      T,U,rootBlock,mem_insert,i,j]
    tauto
  rw [eq]
  have s (l : Fin r) : Disjoint (onlyAt T.val i l) (onlyAt U.val j l) :=
    disjoint_left.mpr fun z a b =>
      disjoint_left.mp dis (mem_onlyAt.mp a).2 (mem_onlyAt.mp b).2
  have h := (exact_one T i).combine (exact_one U j) (by simp [ne]) s
  rw [singleton_union] at h
  exact h

/-- In either orientation the *same* blocks are used. Inside the tile
they occupy exactly the omissions outside the fixed part. -/
theorem colour (hk : 1 ≤ k) (p : Job n) (g : A.legal p)
    (h : allows p.plan (p.run b) w) :
    Exact (A.blocks hk p g) (A.used f p w ⊔ p.onRoots f b) := by
  cases p with
  | idle =>
    change Exact _ (_ ⊔ (⊥ : Board n r))
    rw [A.idle,sup_bot_eq]
    exact exact_empty
  | close a =>
    change Exact _ (_ ⊔ (⊥ : Board n r))
    rw [A.closed f (a := a) (b := false) h,sup_bot_eq]
    exact exact_one (A.closure hk a) _
  | attach x y =>
    change w = endState b at h
    subst w
    exact A.double f g hk b

theorem located (hk : 1 ≤ k) (p : Job n) (g : A.legal p)
    (T : Face n k) (t : T ∈ A.blocks hk p g) :
    T.val ⊆ A.ground ∪ p.roots := by
  cases p with
  | idle => exact (notMem_empty _ t).elim
  | close a =>
    have e : T = A.closure hk a := mem_singleton.mp t
    subst T
    exact (A.fill_sub _).trans subset_union_left
  | attach x y =>
    simp only [blocks,mem_insert,mem_singleton] at t
    rcases t with rfl|rfl
    · exact insert_subset (mem_union.mpr (Or.inr (by simp [Job.roots])))
        ((A.part_sub _).trans subset_union_left)
    · exact insert_subset (mem_union.mpr (Or.inr (by simp [Job.roots])))
        ((A.part_sub _).trans subset_union_left)

end Tile

end
end Designs.Resolvable.Exchange
