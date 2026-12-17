module

public import ResolvableDesigns.MatchTrack

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {V β : Type} [DecidableEq V] {b : ℕ} {c : ℝ}

namespace Graph
variable {H : Graph V β} {M : Finset β} {A T : Finset V} {v : V}
variable {p L D C τ ξ t m : ℝ} {N j : ℕ}
variable {ι : Type} {I : Finset ι} {Φ : ι → Sets V}

open Real

/-- All these constants precede the choice of the graph. -/
structure Tuning (b : ℕ) (ξ : ℝ) where
  L : ℝ
  D : ℝ
  C : ℝ
  τ : ℝ
  block : 1 ≤ b
  time : 0 < L
  low : 0 < D
  lower : D ≤ exp (-(2*b*L))
  fast : 7*b/D ≤ C
  tiny : 0 < τ
  final : τ*exp (C*L) ≤ ξ/2
  finish : exp (-L) ≤ ξ/2
  tol : ξ ≤ 1

def tune (hb : 1 ≤ b) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) : Tuning b ξ :=
  let L := 2/ξ
  let D := exp (-(2*b*L))
  let C := 7*b/D
  ⟨L,D,C,ξ/2/exp (C*L),hb,by dsimp [L];positivity,exp_pos _,le_rfl,le_rfl,
    by positivity,(div_mul_cancel₀ _ (exp_pos _).ne').le,by
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      have g : L ≤ exp L := by linarith [add_one_le_exp L]
      have e : ξ/2*L = 1 := by dsimp [L];field_simp
      exact e.symm.le.trans (mul_le_mul_of_nonneg_left g (by positivity)),hξ'⟩

theorem Tuning.choose (s : Tuning b ξ) (W : ℝ) :
    ∃ N : ℕ, ∃ p : ℝ, Clock b N p s.L s.D s.C s.τ ξ ∧ p/s.D*W < 1 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max (2*b*s.L) (s.L/s.D*W))
  have hp := s.time
  have hn : 0 < (M : ℝ) := lt_of_le_of_lt (by positivity) ((le_max_left _ _).trans_lt hM)
  refine ⟨M,s.L/M,⟨div_pos hp hn,mul_div_cancel₀ _ hn.ne',?_,s.block,
    s.low,s.lower,s.fast,s.tiny,s.final,s.finish,s.tol⟩,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hn]
    linarith [(le_max_left _ _).trans_lt hM]
  · rw [div_right_comm,div_mul_eq_mul_div,div_lt_iff₀ hn,one_mul]
    exact (le_max_right _ _).trans_lt hM

theorem Tuning.matching [DecidableEq β] (s : Tuning b ξ)
    (a : H.Unit b c) (hc : 0 ≤ c) (ht : 1 ≤ t) (cost : t*(b*c) ≤ s.τ)
    (hm : 0 ≤ m) (price : ∀ f ∈ H.E, H.w f ≤ m)
    (obs : H.Observations b c I Φ) (small : 4*I.card ≤ exp (t*s.τ)) :
    ∃ d : Draw (Finset β), d.Spread (2*s.L/s.D*m) ∧
      ∀ h, H.Matching (d.value h) ∧
        ∀ i ∈ I, (Φ i).rank = 1 → (Φ i).value (H.rest (d.value h)) ≤ ξ := by
  obtain ⟨N,p,clk,short⟩ := s.choose (∑ f ∈ H.E, H.w f)
  have codeg := (le_mul_of_one_le_left (by positivity : 0 ≤ (b : ℝ)*c) ht).trans cost
  obtain ⟨d,spread,ok⟩ := a.track_all clk short hc (zero_lt_one.trans_le ht)
    codeg cost hm price obs small
  refine ⟨d,spread,fun h => ⟨(ok h).1,?_⟩⟩
  intro i hi one
  have u := (abs_lt.mp ((ok h).2 i hi)).2
  rw [deviation,one] at u
  have pos := s.low.le.trans (clk.target_range (le_refl N) s.block).1
  have v := (mul_le_of_le_one_left pos (obs.test i hi).total).trans clk.terminal
  linarith [(clk.radius_range (le_refl N)).2]

end Graph

end
end Designs.Resolvable.Nibble
