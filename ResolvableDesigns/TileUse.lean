module

public import ResolvableDesigns.TileOmissions

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

variable {n k r m : ℕ} {x y z : Fin n} {a i : Fin 4} {w : Fin 5}
  {b : Bool} {j : Fin r}

namespace Tile
variable (A : Tile n k) (f : Fin 3 → Fin r)

theorem part_sub (i : Fin 4) : A.part i ⊆ A.ground :=
  fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩

theorem fill_sub (i : Fin 4) : A.fill i ⊆ A.ground :=
  union_subset (A.part_sub _) (A.part_sub _)

theorem idle (w : Fin 5) : A.used f .idle w = ⊥ := by
  funext j
  ext x
  simp [used,marked,Job.keep]

theorem closed (h : allows (some a) b w) :
    A.used f (.close a) w = onlyAt (A.fill a) (f (tone w (first a))) := by
  funext j
  ext x
  rw [mem_onlyAt]
  by_cases u : x ∈ A.ground
  · obtain ⟨i,_,m⟩ := mem_biUnion.mp u
    rw [used,A.mark_iff f m,A.mem_fill m]
    simp only [Job.keep,not_not]
    by_cases e : changes a i
    · have l := path a i (w := w) h
      rw [ite_eq_left e] at l
      simp [e,l]
    · simp [e]
  · exact ⟨fun g => (u (A.marked_sub f _ _ _ g)).elim,fun g => (u (A.fill_sub a g.2)).elim⟩

theorem attached (x y : Fin n) (b : Bool) :
    A.used f (.attach x y) (endState b) =
      onlyAt (A.part 0) (f (leftTone b)) ⊔ onlyAt (A.part 1) (f (rightTone b)) := by
  funext j
  ext z
  change _ ↔ z ∈ onlyAt _ _ j ∪ onlyAt _ _ j
  rw [mem_union,mem_onlyAt,mem_onlyAt]
  constructor
  · intro g
    obtain ⟨i,_,h⟩ := mem_biUnion.mp (A.marked_sub f _ _ _ g)
    unfold used at g
    obtain ⟨u,e⟩ := (A.mark_iff f h _).mp g
    rw [active_tone] at e
    by_cases a : i = 0
    · subst i
      exact Or.inl ⟨by simpa using e,h⟩
    · have b : i = 1 := by
        by_contra ne
        exact u ⟨a,ne⟩
      subst i
      exact Or.inr ⟨by simpa using e,h⟩
  · rintro (⟨e,h⟩|⟨e,h⟩)
    · rw [used,A.mark_iff f h]
      simp [Job.keep,active_tone,e]
    · rw [used,A.mark_iff f h]
      simp [Job.keep,active_tone,e]

def legal (p : Job n) :=
  Disjoint A.ground p.roots ∧ match p with
    | .attach x y => x ≠ y
    | _ => True

def closure (hk : 1 ≤ k) (a : Fin 4) : Face n k :=
  ⟨A.fill a,A.fill_size hk a⟩

def rootBlock (hk : 1 ≤ k) (x : Fin n) (hx : x ∉ A.ground)
    (i : Fin 4) (small : i.val < 2) : Face n k :=
  ⟨insert x (A.part i),by
    rw [card_insert_of_notMem (fun m => hx (A.part_sub i m)),A.size,ite_eq_left small]
    omega⟩

theorem left_off (g : A.legal (.attach x y)) : x ∉ A.ground :=
  fun u => disjoint_left.mp g.1 u (by simp [Job.roots])

theorem right_off (g : A.legal (.attach x y)) : y ∉ A.ground :=
  fun u => disjoint_left.mp g.1 u (by simp [Job.roots])

def blocks (hk : 1 ≤ k) (p : Job n) (g : A.legal p) : Family n k :=
  match p with
  | .idle => ∅
  | .close a => {A.closure hk a}
  | .attach x y =>
    {A.rootBlock hk x (A.left_off g) 0 (by decide), A.rootBlock hk y (A.right_off g) 1 (by decide)}

end Tile

end
end Designs.Resolvable.Exchange
