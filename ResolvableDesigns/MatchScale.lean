module

public import ResolvableDesigns.TrackSets

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {V β : Type} [DecidableEq V] {b : ℕ} {c : ℝ}

namespace Graph
variable {H : Graph V β} {M : Finset β} {A T : Finset V} {v : V}
open Filter Real
variable {p L D C τ ξ t m : ℝ} {N j : ℕ}
variable {ι : Type} {I : Finset ι} {Φ : ι → Sets V}
variable {a K : ℝ} {n k : ℕ}

/-- Enough room for all polynomially many observables. The cutoff does
not involve the number of edges or the way in which they were chosen. -/
theorem Tuning.parameters (s : Tuning b ξ) (ha : 0 < a) (K : ℝ) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ t : ℝ,
      1 ≤ t ∧ t*(b*(a/n)) ≤ s.τ ∧ K*(n : ℝ)^k ≤ exp (t*s.τ) := by
  have hb : 0 < (b : ℝ) := Nat.cast_pos.mpr s.block
  have ht := s.tiny
  let d := s.τ / (b*a)
  have hd : 0 < d := by unfold d; positivity
  have g := tendsto_pow_const_div_const_pow_of_one_lt k
    (one_lt_exp_iff.mpr (show 0 < d*s.τ by positivity))
  have u := (g.const_mul K).eventually (gt_mem_nhds (show K*0 < 1 by simp))
  obtain ⟨m,hm⟩ := eventually_atTop.mp u
  obtain ⟨j,hj⟩ := exists_nat_gt (1/d)
  refine ⟨max m j + 1,fun n hn => ⟨d*n,?_,?_,?_⟩⟩
  · rw [mul_comm,← div_le_iff₀ hd]
    exact hj.le.trans (Nat.cast_le.mpr (by omega))
  · have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply le_of_eq
    dsimp [d]
    field_simp
  · have e := hm n (by omega)
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,← exp_nat_mul] at e
    exact e.le.trans_eq (by congr 1; ring)

theorem Tuning.sparse (s : Tuning b ξ) (ha : 0 < a) (K : ℝ) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V β ι : Type) [DecidableEq V] [DecidableEq β],
      ∀ H : Graph V β, H.Unit b (a/n) →
      ∀ m : ℝ, 0 ≤ m → (∀ f ∈ H.E, H.w f ≤ m) →
      ∀ (I : Finset ι) (Z : ι → Finset V) (scale : ι → ℕ),
      H.Controls (a/n) I Z scale →
      4*((H.U.card : ℝ) + I.card) ≤ K*(n : ℝ)^k →
      ∃ d : Draw (Finset β), d.Spread (2*s.L/s.D*m) ∧
        ∀ h, H.Matching (d.value h) ∧
          ∀ i ∈ I, ((Z i ∩ H.rest (d.value h)).card : ℝ) ≤ ξ * scale i := by
  obtain ⟨n₀,ok⟩ := s.parameters ha K k
  refine ⟨n₀,?_⟩
  intro n hn V β ι _ _ H a' m hm price I Z scale g size
  obtain ⟨t,ht,cost,small⟩ := ok n hn
  exact s.leaves a' (by positivity) ht cost hm price g (size.trans small)

end Graph

end
end Designs.Resolvable.Nibble
