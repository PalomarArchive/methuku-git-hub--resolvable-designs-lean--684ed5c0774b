module

public import ResolvableDesigns.StableSlack
import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Greedy Sampling Filter Patch
variable {n k t r v m u w : ℕ} {a p ρ β δ τ ξ : ℝ}
  {F R A : Family n k} {Y Z Q : Board n r} {x : Fin n} {i : Fin r} {T : Face n k}
open scoped Topology

theorem shrink {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), x*a ≤ y := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hy hx))] with a h
  exact (le_div_iff₀' hx).mp (le_of_lt (show a < y/x from h))

structure Correction (k : ℕ) (a P ρ β ξ : ℝ) : Prop where
  pos : 0 < β
  small : β ≤ 1
  holes : 0 < ξ
  below : ξ ≤ β
  cost : 8*k*ξ ≤ β^2
  links : (4+(2*k+1)/a)*β ≤ P*ρ/2
  lists : (2+3*k)*β ≤ P/4
  quota : 2*k*β ≤ k*ρ/2
  lost : (2+4*k)*β ≤ P^2*ρ/8192

theorem correction (hk : 0 < k) (ha : 0 < a) (hp : 0 < p) (hr : 0 < ρ) :
    ∃ β ξ, Correction k a p ρ β ξ := by
  have w : ∀ᶠ β in 𝓝[>] (0:ℝ), 0 < β ∧ β ≤ 1 ∧
      (4+(2*k+1)/a)*β ≤ p*ρ/2 ∧ (2+3*k)*β ≤ p/4 ∧
      2*k*β ≤ k*ρ/2 ∧ (2+4*k)*β ≤ p^2*ρ/8192 := by
    have id : ∀ᶠ β in 𝓝[>] (0:ℝ), 0 < β := self_mem_nhdsWithin
    exact id.and ((show ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1 from
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)).and
      ((shrink (by positivity) (by positivity)).and
      ((shrink (by positivity) (by positivity)).and
      ((shrink (by positivity) (by positivity)).and (shrink (by positivity) (by positivity))))))
  obtain ⟨β,b,s,l,u,q,d⟩ := w.exists
  have z := (shrink (x := 8*k) (y := β^2) (by positivity) (by positivity)).and
    (show ∀ᶠ ξ in 𝓝[>] (0:ℝ), ξ ∈ Set.Ioc 0 β from Ioc_mem_nhdsGT b)
  obtain ⟨ξ,c,f,g⟩ := z.exists
  exact ⟨β,ξ,b,s,f,g,c,l,u,q,d⟩

end
end Designs.Resolvable.ArrayPlan
