module

public import ResolvableDesigns.SpreadSteps

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {β : Type} [DecidableEq β] {p q : ℝ}

/-- An experiment may fail as soon as its potential reaches one. The
bound is charged only once when we condition at the very end. -/
theorem run_from (N : ℕ) (ok : Finset β → Prop) (goal : Finset β → Prop)
    (W : ℕ → Finset β → ℝ) (hp : 0 ≤ p)
    (nonneg : ∀ j M, 0 ≤ W j M)
    (terminal : ∀ M, ok M → W N M < 1 → goal M)
    (move : ∀ j < N, ∀ M, ok M → W j M < 1 →
      ∃ d : Draw (Finset β), d.Spread p ∧
        (∀ i, ok (M ∪ d.value i)) ∧
        (∑ i, d.w i * W (j+1) (M ∪ d.value i)) ≤ W j M)
    (s j : ℕ) (time : j+s = N) (M : Finset β) (hm : ok M) :
    ∃ d : Draw (Finset β), d.Spread (s*p) ∧
      1-W j M ≤ d.prob (fun R => goal (M ∪ R)) := by
  induction s generalizing j M
  case zero =>
    by_cases bad : 1 ≤ W j M
    · refine ⟨Draw.pure ∅,empty_spread (by positivity),?_⟩
      exact (sub_nonpos.mpr bad).trans (sum_nonneg (fun i _ => (Draw.pos _ i).le))
    have good := terminal M hm (by rw [← time,Nat.add_zero]; exact lt_of_not_ge bad)
    refine ⟨Draw.pure ∅,empty_spread (by positivity),?_⟩
    have g (i : (Draw.pure (∅ : Finset β)).Ω) :
        goal (M ∪ (Draw.pure (∅ : Finset β)).value i) := by simpa [Draw.pure] using good
    rw [Draw.prob,filter_true_of_mem (fun i _ => g i),Draw.mass]
    exact sub_le_self _ (nonneg _ _)
  case succ s ih =>
    by_cases bad : 1 ≤ W j M
    · refine ⟨Draw.pure ∅,empty_spread (by positivity),?_⟩
      exact (sub_nonpos.mpr bad).trans (sum_nonneg (fun i _ => (Draw.pos _ i).le))
    obtain ⟨d,b,ok',step⟩ := move j (by omega) M hm (lt_of_not_ge bad)
    choose e spread prob using fun i => ih (j+1) (by omega) (M ∪ d.value i) (ok' i)
    refine ⟨d.bind e (· ∪ ·),?_,?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact add_spread (by positivity) b spread
    · rw [Draw.prob_bind]
      have t : 1-W j M ≤ ∑ i, d.w i * (1-W (j+1) (M ∪ d.value i)) := by
        simp only [mul_sub,mul_one,sum_sub_distrib,Draw.mass]
        exact sub_le_sub_left step _
      apply t.trans
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
        simpa only [union_assoc] using prob i) (d.pos i).le

theorem run_good (N : ℕ) (ok : Finset β → Prop) (goal : Finset β → Prop)
    (W : ℕ → Finset β → ℝ) (hp : 0 ≤ p)
    (nonneg : ∀ j M, 0 ≤ W j M) (start : ok ∅) (small : W 0 ∅ ≤ 1/2)
    (terminal : ∀ M, ok M → W N M < 1 → goal M)
    (move : ∀ j < N, ∀ M, ok M → W j M < 1 →
      ∃ d : Draw (Finset β), d.Spread p ∧
        (∀ i, ok (M ∪ d.value i)) ∧
        (∑ i, d.w i * W (j+1) (M ∪ d.value i)) ≤ W j M) :
    ∃ d : Draw (Finset β), d.Spread (2*(N*p)) ∧ ∀ i, goal (d.value i) := by
  obtain ⟨d,b,u⟩ := run_from N ok goal W hp nonneg terminal move N 0 (zero_add _) ∅ start
  exact retain d goal (by positivity) b ((show (1:ℝ)/2 ≤ 1-W 0 ∅ by linarith).trans
    (by simpa only [empty_union] using u))

end
end Designs.Resolvable.Nibble
