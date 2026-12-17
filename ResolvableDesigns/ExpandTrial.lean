module

public import ResolvableDesigns.ExpansionEstimate
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing.Expansion
open Finset
open scoped Classical
noncomputable section

open Greedy Omissions Sampling
variable {V : Type} [Fintype V] [DecidableEq V] {S T A B : Finset V} {n s t : ℕ}
open Equiv
open Real

theorem geometric (n : ℕ) :
    (∑ i ∈ range n, (1/8:ℝ)^(i+1)) < 1 := by
  have h : 7*(∑ i ∈ range n, (1/8:ℝ)^(i+1)) + (1/8:ℝ)^n = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      linarith
  linarith only [h,(by positivity : 0 < (1/8:ℝ)^n)]

def broad (f : Trials V) :=
  ∀ S : Finset V, 0 < S.card → 2*S.card ≤ Fintype.card V →
    ¬ bad S.card f

theorem witness (V : Type) [Fintype V] [DecidableEq V] :
    ∃ f : Trials V, broad f := by
  let D := random V
  let A := range (Fintype.card V/2)
  let q := fun i => bad (V := V) (i+1)
  have l : D.prob (fun f => ¬ broad f) ≤ ∑ i ∈ A, D.prob (q i) := by
    apply prob_cover
    intro f h
    unfold broad at h
    push Not at h
    obtain ⟨S,p,z,v⟩ := h
    exact ⟨S.card-1,mem_range.mpr (by omega),by simpa [q,Nat.sub_add_cancel p] using v⟩
  have w : (∑ i ∈ A, D.prob (q i)) < 1 := by
    refine lt_of_le_of_lt (sum_le_sum ?_) (geometric (Fintype.card V/2))
    intro i m
    have := mem_range.mp m
    exact size_bound (by omega)
  by_contra! all
  have one : D.prob (fun f => ¬ broad f) = 1 := by
    unfold Draw.prob
    rw [filter_true_of_mem (fun i _ => all _),D.mass]
  exact (l.trans_lt w).ne one

end
end Designs.Resolvable.Routing.Expansion
