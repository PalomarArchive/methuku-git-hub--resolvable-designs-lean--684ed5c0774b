module

public import ResolvableDesigns.CompletedBoard

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Greedy Sampling Filter Patch
variable {n k t r v m u w : ℕ} {a p ρ β δ τ ξ : ℝ}
  {F R A : Family n k} {Y Z Q : Board n r} {x : Fin n} {i : Fin r} {T : Face n k}
open Fractional
variable {W X : Board n r} {D : Family n k} {η : ℝ}
open Colour Omissions Real
open scoped Topology
variable {g : ℕ} {ν ε θ C : ℝ}

theorem smaller (x : ℝ) (h : 0 < x) : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y ∧ y ≤ x :=
  Ioc_mem_nhdsGT h

theorem Extension.construct (ext : Extension) : Colour.Construction := by
  intro k t v hk ht hv ν ε δ₀ hn he hd
  have kp : 0 < k := by omega
  have c := classFactor_pos hk.le
  let a : ℝ := 1/(384*(k:ℝ)^2)
  have ap : 0 < a := by unfold a;positivity
  have l : 384*(k:ℝ)^2*a ≤ 1 := by unfold a;field_simp;exact le_rfl
  obtain ⟨η,hη,p₁,p₂,p₃⟩ := (smaller _ (show 0 < ε/2 by positivity) |>.and
    ((shrink (x := 4) (y := ν/2) (by norm_num) (by positivity)).and
    ((shrink (x := 2) (y := a) (by norm_num) ap).and
    (shrink (x := 2) (y := a*classFactor k t) (by norm_num) (by positivity))))).exists
  obtain ⟨g,p,θ,hp,half,tiny,grid,hθ,step⟩ := ext k t v hk ht hv η hη.1
  have d : 0 < rowFactor k := by unfold rowFactor;positivity
  obtain ⟨δ,hδ,c₁,c₂,c₃,c₄⟩ := ((smaller δ₀ hd).and
    ((shrink d hθ).and
    ((shrink d (show 0 < p/2*classFactor k t by positivity)).and
    ((shrink (x := k*rowFactor k) (y := (p^k)^2*classFactor k t/1024)
      (by positivity) (by positivity)).and (shrink d hη.1))))).exists
  have s : Sizes k t ν ε θ p δ η a :=
    ⟨hη.1,by linarith only [hη.2],p₁,ap,l,by linarith only [p₂,tiny],c₁,c₂,c₃,
      by linarith only [c₄,p₃]⟩
  obtain ⟨β,ξ,u⟩ := correction kp c (pow_pos hp k) (show 0 < δ/(2*v) by
    have := hδ.1;positivity)
  have e := s.selection ht hk.le hv hδ.1 hp u step
    (spare_arrays hk.le ht hv hp half grid hδ.1 c₂)
  have := u.pos
  exact ⟨δ,2/β,θ,ξ,hδ.1,hδ.2,by positivity,hθ,u.holes,u.below.trans u.small,
    eventually_atTop.1 e⟩

/-- The residual construction is a spread law for a packing that can
cover every permitted rearrangement of the designated spare cells. -/
theorem proposition_of_extension (ext : Extension) : PropositionTwo :=
  Colour.proposition_of_construction ext.construct

end
end Designs.Resolvable.ArrayPlan
