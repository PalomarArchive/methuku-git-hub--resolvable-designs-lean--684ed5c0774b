module

public import ResolvableDesigns.TwoSigns

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {β : Type} [DecidableEq β] {p q : ℝ} {ι : Type} {t u : ℝ}

/-- Finite greedy tracking. To control the selected set in addition to
the observables it suffices to control each one-step law. -/
theorem track (N : ℕ) (ok : Finset β → Prop) (I : Finset ι)
    (z : ℕ → Finset β → ι → ℝ) (a : ℕ → ℝ)
    (hp : 0 ≤ p) (ht : 0 < t) (small : t*u ≤ 1)
    (start : ok ∅) (size : 4*I.card ≤ Real.exp (t*a 0))
    (init : ∀ i ∈ I, z 0 ∅ i = 0)
    (step : ∀ j < N, ∀ M, ok M → (∀ i ∈ I, |z j M i| < a j) →
      ∃ d : Draw (Finset β), d.Spread p ∧ (∀ i, ok (M ∪ d.value i)) ∧
        ∀ i ∈ I, Drift d t u (a (j+1)-a j) (z j M i)
          (fun h => z (j+1) (M ∪ d.value h) i)) :
    ∃ d : Draw (Finset β), d.Spread (2*(N*p)) ∧
      ∀ h, ok (d.value h) ∧ ∀ i ∈ I, |z N (d.value h) i| < a N := by
  refine run_good N ok (fun M => ok M ∧ ∀ i ∈ I, |z N M i| < a N)
    (fun j M => risk I t (a j) (z j M)) hp
    (fun _ _ => risk_nonneg _ _ _ _) start (risk_initial size init)
    (fun _ h e => ⟨h,risk_bound ht e⟩) ?_
  intro j hj M hm g
  obtain ⟨d,c,legal,s⟩ := step j hj M hm (risk_bound ht g)
  refine ⟨d,c,legal,?_⟩
  simp only [risk,mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun i h => (s i h).step ht.le small

/-- A step with at most one new edge. -/
theorem one_drift {S : Finset β} {w : β → ℝ} (c : Chance S w)
    (M : Finset β) (y : Finset β → ℝ)
    (d e b : ℝ)
    (bnd : ∀ x ∈ S, 0 ≤ y M - y (insert x M) ∧ y M - y (insert x M) ≤ u)
    (hu : 0 ≤ u)
    (slack : let l := ∑ x ∈ S, w x * (y M - y (insert x M))
             |d-l| + t*u*l ≤ e) :
    Drift c.draw t u e (y M-b)
      (fun h => y (M ∪ c.draw.value h) - (b-d)) := by
  let L := fun Z => y M - y (M ∪ Z)
  refine ⟨d,fun h => L (c.draw.value h),fun _ => by dsimp [L];ring,?_,?_⟩
  · apply c.legal (fun Z => 0 ≤ L Z ∧ L Z ≤ u)
    · simpa [L]
    · intro x h
      simpa [L] using bnd x h
  · rw [c.expectation L]
    simpa [L] using slack

end
end Designs.Resolvable.Nibble
