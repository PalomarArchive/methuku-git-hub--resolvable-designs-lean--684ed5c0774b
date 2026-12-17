module

public import ResolvableDesigns.RootPlacement

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

variable {n k r m : ℕ}
  {l : ℕ}

structure Roots (n l : ℕ) where
  x : Fin l → Fin n
  y : Fin l → Fin n
  ne : ∀ u, x u ≠ y u
  apart : ∀ u v, u ≠ v → Disjoint ({x u,y u} : Finset (Fin n)) {x v,y v}

namespace Roots
variable (R : Roots n l) (f : Fin 3 → Fin r)

def ends (u : Fin l) : Finset (Fin n) := {R.x u,R.y u}

def choice (b : Fin l → Bool) : Board n r :=
  unionBoard univ fun u => (Job.attach (R.x u) (R.y u)).onRoots f (b u)

/-- The external set of cells can be chosen independently at the given
pairs while the internal cells and all the blocks are fixed. -/
def switches (D : Family n k) (C : Board n r) :=
  ∀ b : Fin l → Bool, Exact D (C ⊔ R.choice f b)

def inside (V : Finset (Fin n)) := ∀ u, Disjoint V (R.ends u)

end Roots

namespace Placement
variable {L : Fin l → Finset (Fin m)} {G : Finset (Fin l × Fin m)} (g : Placement L G ∅)
  {u : Fin l} {i : Fin m}

def loc (u : Fin l) : Fin m := (g.total u (notMem_empty _)).choose

theorem mem (u : Fin l) : (u,g.loc u) ∈ G := (g.total u (notMem_empty _)).choose_spec

theorem loc_iff : g.loc u = i ↔ (u,i) ∈ G :=
  ⟨fun h => h ▸ g.mem u,fun h => g.row _ _ _ (g.mem u) h⟩

theorem inj : Function.Injective g.loc := by
  intro u v e
  exact g.col _ _ _ (g.loc_iff.mp e) (g.mem v)

def job (R : Roots n l) (a : Plan m) (i : Fin m) : Job n :=
  if h : ∃ u, g.loc u = i then .attach (R.x h.choose) (R.y h.choose)
  else (a i).elim .idle .close

theorem at_loc (R : Roots n l) (a : Plan m) (u : Fin l) :
    g.job R a (g.loc u) = .attach (R.x u) (R.y u) := by
  have h : ∃ v, g.loc v = g.loc u := ⟨u,rfl⟩
  rw [job,dite_eq_left h,g.inj h.choose_spec]

theorem locate (R : Roots n l) (a : Plan m) (i : Fin m) :
    (∃ u, g.loc u = i ∧ g.job R a i = .attach (R.x u) (R.y u)) ∨
    g.job R a i = (a i).elim .idle .close := by
  by_cases h : ∃ u, g.loc u = i
  · obtain ⟨u,rfl⟩ := h
    exact Or.inl ⟨u,rfl,g.at_loc R a u⟩
  · exact Or.inr (by rw [job,dite_eq_right h])

theorem plan_eq (R : Roots n l) {a : Plan m} (ok : ∀ u, L u ⊆ active a) (i : Fin m) :
    (g.job R a i).plan = a i := by
  rcases g.locate R a i with ⟨u,rfl,h⟩|h
  · rw [h]
    exact (mem_filter.mp (ok u (g.used _ _ (g.mem u)).2)).2.symm
  · rw [h]
    cases a i <;> rfl

end Placement

end
end Designs.Resolvable.Exchange
