module

public import ResolvableDesigns.CyclicArray

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Filter
variable {n k t g r : ℕ} {p σ γ δ : ℝ} {H : Fin g → Option Bool} {u : Fin g} {s : Bool}
  {U : Finset (Fin g)} {R : Family n k} {X : Fin n → Fin g} {I : Fin r → Fin g}
  {x : Fin n} {i j : Fin r} {T : Face n k}

theorem outcome {α : Type} (d : Draw α) (P : α → Prop) [DecidablePred P]
    (h : 1/2 ≤ d.prob P) : ∃ i, P (d.value i) := by
  by_contra ne
  rw [Draw.prob,filter_false_of_mem (fun i _ v => ne ⟨i,v⟩),sum_empty] at h
  norm_num at h

theorem pattern (hk : 1 ≤ k) (hp : 0 < p) (small : 2*p < 1) (hg : 0 < g)
    (v : 0 < γ) (z : γ ≤ 1) (u : 2*γ*k ≤ σ)
    (bound : 8*((k:ℝ)+1)*g^k ≤ exp (γ^2*g)) :
    ∃ H : Fin g → Option Bool, Pattern k p σ H := by
  let d := product (draws g hp small)
  let I := (univ : Finset Bool) ×ˢ Batches.smallSets g k
  let bad := fun (a : Bool × Finset (Fin g)) (H : Fin g → Option Bool) =>
    σ*g ≤ |((joint H a.1 a.2).card:ℝ)-g*p^a.2.card|
  have : NeZero g := ⟨hg.ne'⟩
  have h (a : Bool × Finset (Fin g)) (m : a ∈ I) :
      d.prob (bad a) ≤ 2*exp (-(γ^2*g)) := by
    have le := Batches.mem_smallSets.mp (mem_product.mp m).2
    have t := scaled_tails (draws g hp small) (on_univ _) (joint_change a.1 le)
      (show (univ : Finset (Fin g)).card ≤ g by simp) (by positivity)
      v z (show 2*γ*g*k ≤ σ*g by
        linarith only [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) g)])
    rw [joint_mean] at t
    exact t
  have cut : 4*I.card ≤ exp (γ^2*g) := by
    unfold I
    rw [card_product,card_univ,Fintype.card_bool]
    push_cast
    have m : ((Batches.smallSets g k).card:ℝ) ≤ ((k:ℝ)+1)*g^k :=
      by exact_mod_cast Batches.small_count k hg
    linarith only [bound,m]
  suffices 1/2 ≤ d.prob (Pattern k p σ) by
    obtain ⟨i,e⟩ := outcome _ _ this
    exact ⟨_,e⟩
  refine simult d I _ bad ?_ h cut
  intro H a
  by_contra ne
  exact a ⟨fun b U g => le_of_not_gt fun e =>
    ne ⟨(b,U),mem_product.mpr ⟨mem_univ _,Batches.mem_smallSets.mpr g⟩,e.le⟩⟩

theorem patterns (hk : 1 ≤ k) (hp : 0 < p) (small : 2*p < 1) (hs : 0 < σ) :
    ∀ᶠ g : ℕ in atTop, ∃ H : Fin g → Option Bool, Pattern k p σ H := by
  let γ := min 1 (σ/(2*k))
  have v : 0 < γ := by unfold γ;positivity
  have l := (le_div_iff₀ (by positivity : 0 < (2:ℝ)*k)).mp
    (show γ ≤ _ from min_le_right _ _)
  filter_upwards [eventually_ge_atTop 1,large_cut (8*((k:ℝ)+1)) k (sq_pos_of_pos v)]
    with g u e
  exact pattern hk hp small u v (min_le_left _ _) (by linarith) e

end
end Designs.Resolvable.ArrayPlan
