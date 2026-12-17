module

public import ResolvableDesigns.RoutingLaw
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype E] [Fintype F]
  {D m : ℕ} {G : Graph V E} {f g : E → ℤ} {c : ℤ}
variable {x y : V} {p q h : E → ℤ} {z : V → ℤ} {u : E ⊕ E ⊕ V → ℤ}

def Near (G : Graph V E) (x y : V) :=
  x = y ∨ ∃ i, G.start i = x ∧ G.stop i = y

def Graph.Low (G : Graph V E) (m : ℕ) := ∀ x, (G.atVertex x).card ≤ m

omit [Fintype E] [Fintype V] in
theorem Near.up (n : Near G x y) (b : Bool) : Near (layers G) (b,x) (b,y) := by
  rcases n with rfl|⟨i,p,q⟩
  · exact Or.inl rfl
  subst x y
  cases b
  · exact Or.inr ⟨.inl i,rfl,rfl⟩
  · exact Or.inr ⟨.inr (.inl i),rfl,rfl⟩

omit [Fintype V] in
theorem active_sum (G : Graph V E) (p : E → ℤ) (x : V) :
    G.div p x = ∑ i ∈ G.atVertex x, p i*G.edge i x := by
  apply (sum_subset (subset_univ _) ?_).symm
  intro i _ a
  have h := not_or.mp (mt Graph.mem_vertex.mpr a)
  simp [Graph.edge,unit,Ne.symm h.1,Ne.symm h.2]

omit [Fintype E] [Fintype V] in
theorem edge_size (G : Graph V E) (i : E) (x : V) : |G.edge i x| ≤ 1 := by
  simp only [Graph.edge,unit]
  split_ifs <;> decide

omit [Fintype V] in
theorem Graph.Low.local_bound (l : G.Low m) (a : 0 ≤ c) (s : ∀ i, |p i| ≤ c)
    (x : V) : |G.div p x| ≤ m*c := by
  rw [active_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  have e (i) (_ : i ∈ G.atVertex x) : |p i*G.edge i x| ≤ c := by
    rw [abs_mul]
    exact (mul_le_mul (s i) (edge_size _ _ _) (abs_nonneg _) a).trans_eq (mul_one _)
  apply (sum_le_sum e).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (l x)) a

def outgoing (G : Graph V E) (p : E → ℤ) (x : V) (i : E) :=
  if G.start i = x then p i else 0

omit [Fintype V] in
theorem support (a : ¬Near G x y) (p : E → ℤ) :
    G.div (outgoing G p x) y = 0 := by
  rw [active_sum]
  apply sum_eq_zero
  intro i u
  have e : G.start i ≠ x := by
    intro t
    rcases Graph.mem_vertex.mp u with l|l
    · exact a (Or.inl (t.symm.trans l))
    exact a (Or.inr ⟨i,t,l⟩)
  simp [outgoing,e]

omit [Fintype E] in
theorem recover (G : Graph V E) (p : E → ℤ) (i : E) :
    ∑ x, outgoing G p x i = p i := by simp [outgoing,sum_ite_eq]

end
end Designs.Resolvable.Routing
