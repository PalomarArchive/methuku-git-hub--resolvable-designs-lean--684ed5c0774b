module

public import ResolvableDesigns.ReserveTests

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Filter
variable {n k t g r : ℕ} {p σ γ δ : ℝ} {H : Fin g → Option Bool} {u : Fin g} {s : Bool}
  {U : Finset (Fin g)} {R : Family n k} {X : Fin n → Fin g} {I : Fin r → Fin g}
  {x : Fin n} {i j : Fin r} {T : Face n k}

structure Balanced (X : Fin n → Fin g) (R : Family n k) (σ : ℝ) : Prop where
  even : Even X σ
  distinct : ((exceptional X R).card:ℝ) ≤ σ*R.card
  total : ∀ U, |((internal R (pre X U)).card:ℝ)-R.card*(ratio U)^k| ≤ σ*R.card
  link : ∀ x U, |((through R x (pre X U)).card:ℝ)-degree R {x}*(ratio U)^(k-1)| ≤
    σ*degree R {x}
  sum : ∀ U, |(weight R (pre X U):ℝ)-(R.card*k:ℕ)*ratio U| ≤ σ*R.card

theorem many_balanced [NeZero g] (h : Suitable t R γ σ)
    (cut : 4*((n:ℝ)+3)*2^g ≤ exp (γ^2*n)) :
    1/2 ≤ (labels g n).prob (fun X => ∀ a, ¬bad R γ σ a X) := by
  refine simult _ (univ : Finset (Tests n g)) _ (bad R γ σ) ?_
    (fun i _ => h.tail i) ?_
  · intro X v
    by_contra ne
    exact v (fun i l => ne ⟨i,mem_univ _,l⟩)
  · rw [card_univ]
    simp only [Tests,Fintype.card_prod,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,
      Fintype.card_bool,Fintype.card_finset]
    push_cast
    linarith only [cut]

theorem balanced [NeZero g] (h : Suitable t R γ σ) (hs : 0 < σ)
    (hr : 0 < R.card) (scale : 4*(k:ℝ)^2 ≤ σ*g)
    (cut : 4*((n:ℝ)+3)*2^g ≤ exp (γ^2*n)) :
    ∃ X : Fin n → Fin g, Balanced X R σ ∧ Even X (2*γ) := by
  let d := labels g n
  let P := fun X : Fin n → Fin g => ∀ a, ¬bad R γ σ a X
  have mass : 1/2 ≤ d.prob P := many_balanced h cut
  have gp : (0:ℝ) < g := Nat.cast_pos.mpr (NeZero.pos g)
  have ex : ∃ j, P (d.value j) ∧ ((exceptional (d.value j) R).card:ℝ) ≤ σ*R.card := by
    by_contra ne
    have u : d.prob P * (σ*R.card) ≤
        Omissions.mean d (fun X => ((exceptional X R).card:ℝ)) := by
      rw [Draw.prob,sum_mul]
      refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun j _ _ => mul_nonneg (d.pos j).le (by positivity)))
      intro j m
      exact mul_le_mul_of_nonneg_left (le_of_not_ge fun v => ne ⟨j,(mem_filter.mp m).2,v⟩)
        (d.pos j).le
    have e := u.trans (expected_repeats g R)
    have v : (k:ℝ)^2/g ≤ σ/4 := (div_le_iff₀ gp).mpr (by linarith)
    linarith only [e,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) R.card),
      mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ σ*R.card),
      show 0 < σ*R.card by positivity]
  obtain ⟨j,v,z⟩ := ex
  have w : Even (d.value j) (2*γ) := fun U => le_of_not_ge (v (.inl none,U))
  refine ⟨_,?_,w⟩
  exact ⟨fun U => (w U).trans (mul_le_mul_of_nonneg_right h.point (by positivity)),z,
    fun U => le_of_not_ge (v (.inr true,U)),fun x U => le_of_not_ge (v (.inl (some x),U)),
    fun U => le_of_not_ge (v (.inr false,U))⟩

theorem even_groups (g : ℕ) [NeZero g] (hs : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, ∃ X : Fin n → Fin g, Even X σ := by
  let γ := min 1 (σ/2)
  have v : 0 < γ := by unfold γ;positivity
  have e : 2*γ ≤ σ := by linarith only [show γ ≤ σ/2 from min_le_right _ _]
  filter_upwards [large_cut (4*2^g) 0 (sq_pos_of_pos v)] with n l
  have s : 1/2 ≤ (labels g n).prob (fun X => Even X σ) := by
    refine simult _ (univ : Finset (Finset (Fin g))) _
      (fun U X => σ*n ≤ |((pre X U).card:ℝ)-n*ratio U|) ?_
      (fun U _ => pre_tail U v (min_le_left _ _) e n) (by simpa using l)
    intro X h
    by_contra ne
    exact h (fun U => le_of_not_ge (fun t => ne ⟨U,mem_univ _,t⟩))
  obtain ⟨_,m⟩ := outcome _ _ s
  exact ⟨_,m⟩

end
end Designs.Resolvable.ArrayPlan
