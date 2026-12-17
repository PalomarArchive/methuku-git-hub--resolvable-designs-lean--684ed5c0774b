module

public import ResolvableDesigns.SwitchPairs

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

variable {n k r m : ℕ}
  {l : ℕ} {V : Finset (Fin n)}
  {L : Fin l → Finset (Fin m)} {G : Finset (Fin l × Fin m)}

structure Tiles (k m : ℕ) (V : Finset (Fin n)) where
  tile : Fin m → Tile n k
  valid : ∀ i, (tile i).ground ⊆ V
  sep : ∀ i j, i ≠ j → Disjoint (tile i).ground (tile j).ground

namespace Placement
variable (g : Placement L G ∅) (R : Roots n l) (a : Plan m)
  (T : Tiles k m V) (out : R.inside V)

theorem job_cases (i : Fin m) :
    (∃ u, g.loc u = i ∧ g.job R a i = .attach (R.x u) (R.y u)) ∨
      g.job R a i = .idle ∨ ∃ j, g.job R a i = .close j := by
  apply (g.locate R a i).imp_right
  intro e
  rw [e]
  cases a i with
  | none => exact Or.inl rfl
  | some j => exact Or.inr ⟨j,rfl⟩

include out in
theorem outside (i : Fin m) : Disjoint V (g.job R a i).roots := by
  rcases g.job_cases R a i with ⟨u,_,h⟩|h|⟨j,h⟩
  · rw [h]
    exact out u
  all_goals simp [h,Job.roots]

include out in
theorem legal (i : Fin m) : (T.tile i).legal (g.job R a i) := by
  refine ⟨(g.outside R a out i).mono_left (T.valid i),?_⟩
  rcases g.job_cases R a i with ⟨u,_,h⟩|h|⟨j,h⟩
  · rw [h]
    exact R.ne u
  all_goals simp [h]

theorem disjoint {i j : Fin m} (ne : i ≠ j) :
    Disjoint (g.job R a i).roots (g.job R a j).roots := by
  rcases g.job_cases R a i with ⟨u,s,h⟩|h|⟨z,h⟩
  · rcases g.job_cases R a j with ⟨v,t,e⟩|e|⟨l,e⟩
    · rw [h,e]
      exact R.apart u v (by rintro rfl; exact ne (s.symm.trans t))
    all_goals simp [e,Job.roots]
  all_goals simp [h,Job.roots]

def batch (g : Placement L G ∅) (R : Roots n l) (a : Plan m)
    (T : Tiles k m V) (out : R.inside V) : Batch n k m where
  tile := T.tile
  job := g.job R a
  legal := g.legal R a T out
  apart i j ne := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨T.sep i j ne,(g.outside R a out j).mono_left (T.valid i)⟩,
      ⟨(g.outside R a out i).symm.mono_right (T.valid j),g.disjoint R a ne⟩⟩

def lift (g : Placement L G ∅) (b : Fin l → Bool) (i : Fin m) : Bool :=
  if h : ∃ u, g.loc u = i then b h.choose else false

theorem lift_at (b : Fin l → Bool) (u : Fin l) : g.lift b (g.loc u) = b u := by
  have h : ∃ v, g.loc v = g.loc u := ⟨u,rfl⟩
  rw [lift,dite_eq_left h,g.inj h.choose_spec]

theorem outside_eq (out : R.inside V) (f : Fin 3 → Fin r) (b : Fin l → Bool) :
    (g.batch R a T out).external f (g.lift b) = R.choice f b := by
  funext j
  ext x
  change x ∈ univ.biUnion (fun i => (g.job R a i).onRoots f (g.lift b i) j) ↔ _
  constructor
  · intro hx
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
    rcases g.job_cases R a i with ⟨u,rfl,v⟩|v|⟨z,v⟩
    · rw [v,g.lift_at] at h
      exact mem_biUnion.mpr ⟨u,mem_univ _,h⟩
    all_goals simp [v,Job.onRoots] at h
  · intro hx
    obtain ⟨u,_,h⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨g.loc u,mem_univ _,by rw [g.at_loc R a u,g.lift_at];exact h⟩

end Placement

end
end Designs.Resolvable.Exchange
