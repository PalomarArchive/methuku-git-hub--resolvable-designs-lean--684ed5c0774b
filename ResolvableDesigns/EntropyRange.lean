module

public import ResolvableDesigns.RankDefect
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {s x y t σ : ℝ}

open Filter Topology

structure Large (q : ℕ) (σ : ℝ) : Prop where
  two : 2 ≤ q
  pos : 0 < σ
  room : 2*(threshold σ + 1) * ((1+log q)/q) ≤ σ

theorem eventually_large (hσ : 0 < σ) : ∀ᶠ q : ℕ in atTop, Large q σ := by
  have e : Tendsto (fun z : ℝ => log z/z) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have d := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (d.add (e.comp tendsto_natCast_atTop_atTop)).const_mul (2*(threshold σ+1))
  simp only [Function.comp_def,add_zero,mul_zero,← add_div] at h
  filter_upwards [eventually_ge_atTop 2,h.eventually (gt_mem_nhds hσ)] with n a b
  exact ⟨a,hσ,b.le⟩

def expected (q : ℕ) (x : ℝ) (i : ℕ) :=
  x + (1-x)*((i : ℝ)/((q : ℝ)-1))

def rebate (q : ℕ) (x : ℝ) := ∑ i ∈ range q, log (expected q x i)
def price (q : ℕ) := ∑ i ∈ range q, centre q*(slope q i/rank q i)
def base (q : ℕ) := log (q.factorial : ℝ) - q*log q

theorem Large.rebate_le (g : Large q σ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x*rebate q x ≤ x*base q + price q*(x-centre q) + q*σ*defect (centre q) x := by
  have h (i : ℕ) :
      rem (centre q) (rank q i) (slope q i) x =
        x*log (expected q x i)-x*log (rank q i)-
          centre q*(slope q i/rank q i)*(x-centre q) := by
    rw [rem,rank_eq g.two,expected]
  have u := rank_estimate g.two g.pos g.room hx hx'
  simp only [cost,h,sum_sub_distrib,← mul_sum,← sum_mul,
    rank_log (show 1 ≤ q from le_trans (by decide) g.two)] at u
  simp only [rebate,base,price,← mul_sum]
  linarith

end
end Designs.Resolvable.Entropy
