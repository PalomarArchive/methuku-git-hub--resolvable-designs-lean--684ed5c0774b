module

public import ResolvableDesigns.MatchDrift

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

theorem Unit.sample (a : H.Unit b c) (clk : Clock b N p L D C τ ξ) (g : j ≤ N)
    (short : (p/D)*(∑ f ∈ H.E, H.w f) < 1) (A : Finset V) :
    Chance (H.edges A) (H.rates p (target p (b-1) j)) := by
  have lb := (clk.target_range g (Nat.sub_le b 1)).1
  have pos := clk.low.trans_le lb
  refine ⟨fun f hf => mul_pos (div_pos clk.pos pos) (a.pos f (mem_filter.mp hf).1),?_⟩
  unfold rates
  rw [← mul_sum]
  apply lt_of_le_of_lt _ short
  exact mul_le_mul (div_le_div_of_nonneg_left clk.pos.le clk.low lb)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun f hf _ => (a.pos f hf).le)
    (sum_nonneg fun f hf => (a.pos f (mem_filter.mp hf).1).le) (div_nonneg clk.pos.le clk.low.le)

structure Observations (H : Graph V β) (b : ℕ) (c : ℝ) (I : Finset ι) (Φ : ι → Sets V) : Prop where
  test : ∀ i ∈ I, (Φ i).Test H.U b c
  links : ∀ v ∈ H.U, ∃ i ∈ I, Φ i = H.link b v

theorem Unit.track_all [DecidableEq β] (a : H.Unit b c) (clk : Clock b N p L D C τ ξ)
    (short : (p/D)*(∑ f ∈ H.E, H.w f) < 1)
    (hc : 0 ≤ c) (ht : 0 < t) (codeg : b*c ≤ τ) (cost : t*(b*c) ≤ τ)
    (hm : 0 ≤ m) (price : ∀ f ∈ H.E, H.w f ≤ m)
    (obs : H.Observations b c I Φ) (small : 4*I.card ≤ Real.exp (t*τ)) :
    ∃ d : Draw (Finset β), d.Spread (2*L/D*m) ∧
      ∀ h, H.Matching (d.value h) ∧
        ∀ i ∈ I, |H.deviation p N (d.value h) (Φ i)| < radius τ C p N := by
  have τ₁ : τ ≤ 1 := ((clk.radius_range (le_refl N)).1.trans
    (clk.radius_range (le_refl N)).2).trans (by linarith [clk.tol])
  have eq : 2*L/D*m = 2*(N*(p/D*m)) := by rw [← clk.steps]; ring
  rw [eq]
  refine track N H.Matching I (fun j M i => H.deviation p j M (Φ i)) (radius τ C p)
    (mul_nonneg (div_nonneg clk.pos.le clk.low.le) hm) ht (cost.trans τ₁)
    ⟨empty_subset _,by simp⟩ (by simpa [radius] using small) ?_ ?_
  · intro i hi
    simp [deviation,target,(obs.test i hi).start]
  intro j hj M h close
  have law := a.sample clk hj.le short (H.rest M)
  have lev := (clk.target_range hj.le (Nat.sub_le b 1)).1
  have near := a.close (M := M) (p := p) (j := j) (e := radius τ C p j) (fun v hv => by
    obtain ⟨i,hi,eq⟩ := obs.links v hv
    rw [← eq]
    exact close i hi)
  refine ⟨law.draw,law.spread (mul_nonneg (div_nonneg clk.pos.le clk.low.le) hm) ?_,
    law.legal (fun Z => H.Matching (M ∪ Z)) (by simpa using h) ?_,
    fun i hi => a.move clk hj.le hc ht.le codeg cost near law (obs.test i hi) (close i hi)⟩
  · intro f hf
    exact mul_le_mul (div_le_div_of_nonneg_left clk.pos.le clk.low lev)
      (price f (mem_filter.mp hf).1) (a.pos f (mem_filter.mp hf).1).le
      (div_nonneg clk.pos.le clk.low.le)
  · intro f hf
    simpa using h.next hf

end Graph

end
end Designs.Resolvable.Nibble
