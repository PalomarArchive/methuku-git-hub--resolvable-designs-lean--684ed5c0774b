module

public import ResolvableDesigns.ExactBoard
public import ResolvableDesigns.ExchangeTile

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

variable {n k r m : ℕ}
  {x y : Fin n} {a i : Fin 4} {w : Fin 5} {b : Bool} {j : Fin r}

/-- An unused active tile, a closed tile, or a pair of external roots.
This is decided before the orientations of the pairs are given. -/
inductive Job (n : ℕ)
  | idle
  | close (a : Fin 4)
  | attach (x y : Fin n)

namespace Job

def plan : Job n → Option (Fin 4)
  | .close a => some a
  | _ => none

def run (b : Bool) : Job n → Bool
  | .attach _ _ => b
  | _ => false

def keep (i : Fin 4) : Job n → Prop
  | .idle => True
  | .close a => ¬changes a i
  | .attach _ _ => i ≠ 0 ∧ i ≠ 1

def base : Job n → Fin 5
  | .close a => a.castSucc
  | _ => 0

def roots : Job n → Finset (Fin n)
  | .attach x y => {x,y}
  | _ => ∅

def onRoots (f : Fin 3 → Fin r) (b : Bool) : Job n → Board n r
  | .attach x y => onlyAt {x} (f (leftTone b)) ⊔ onlyAt {y} (f (rightTone b))
  | _ => ⊥

theorem roots_sub (p : Job n) (f : Fin 3 → Fin r) (b : Bool) (j : Fin r) :
    p.onRoots f b j ⊆ p.roots := by
  cases p <;> simp [onRoots,roots,subset_iff]
  intro z hz
  rcases hz with h|h
  · exact Or.inl h.2
  · exact Or.inr h.2

theorem fixed (p : Job n) (h : allows p.plan (p.run b) w) (g : p.keep i) :
    tone w i = tone p.base i := by
  cases p with
  | idle =>
    change w = 0 at h
    subst w
    rfl
  | close a =>
    have t := path a i (w := w) h
    rw [ite_eq_right (show ¬changes a i from g)] at t
    exact t
  | attach x y =>
    change w = endState b at h
    rw [h,active_tone,ite_eq_right g.1,ite_eq_right g.2]
    rfl
end Job

namespace Tile
variable (A : Tile n k) (f : Fin 3 → Fin r)

def marked (w : Fin 5) (P : Fin 4 → Prop) : Board n r :=
  fun j => (univ.filter fun i => P i ∧ j = f (tone w i)).biUnion A.part

def omissions (w : Fin 5) := A.marked f w (fun _ => True)
def fixed (p : Job n) := A.marked f p.base (fun i => p.keep i)
def used (p : Job n) (w : Fin 5) := A.marked f w (fun i => ¬p.keep i)

theorem marked_sub (w : Fin 5) (P : Fin 4 → Prop) (j : Fin r) :
    A.marked f w P j ⊆ A.ground := by
  intro x hx
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,mem_univ _,h⟩

theorem mark_iff (h : x ∈ A.part i) (P : Fin 4 → Prop) :
    x ∈ A.marked f w P j ↔ P i ∧ j = f (tone w i) := by
  constructor
  · intro hx
    obtain ⟨a,ha,m⟩ := mem_biUnion.mp hx
    have e : i = a := by
      by_contra ne
      exact disjoint_left.mp (A.dis _ _ ne) h m
    subst a
    exact (mem_filter.mp ha).2
  · exact fun u => mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,u⟩,h⟩

theorem split (p : Job n) (h : allows p.plan (p.run b) w) (j : Fin r) :
    A.omissions f w j = A.fixed f p j ∪ A.used f p w j ∧
      Disjoint (A.fixed f p j) (A.used f p w j) := by
  have eq (x : Fin n) : x ∈ A.omissions f w j ↔
      x ∈ A.fixed f p j ∨ x ∈ A.used f p w j := by
    by_cases e : x ∈ A.ground
    · obtain ⟨i,_,u⟩ := mem_biUnion.mp e
      rw [omissions,fixed,used,A.mark_iff f u,A.mark_iff f u,A.mark_iff f u]
      by_cases k : p.keep i
      · simp [k,p.fixed h k]
      · simp [k]
    · exact ⟨fun u => (e (A.marked_sub f _ _ _ u)).elim,
        fun u => (e (u.elim (fun m => A.marked_sub f _ _ _ m)
          (fun m => A.marked_sub f _ _ _ m))).elim⟩
  refine ⟨Finset.ext (fun x => (eq x).trans mem_union.symm),disjoint_left.mpr ?_⟩
  intro x u v
  obtain ⟨i,_,g⟩ := mem_biUnion.mp (A.marked_sub f _ _ _ u)
  unfold fixed at u
  unfold used at v
  exact ((A.mark_iff f g _).mp v).1 ((A.mark_iff f g _).mp u).1

end Tile

end
end Designs.Resolvable.Exchange
