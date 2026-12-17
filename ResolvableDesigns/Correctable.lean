module

public import ResolvableDesigns.ArrayScale

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Greedy Sampling Filter Patch
variable {n k t r v m u w : ℕ} {a p ρ β δ τ ξ : ℝ}
  {F R A : Family n k} {Y Z Q : Board n r} {x : Fin n} {i : Fin r} {T : Face n k}
variable {P : ℝ} {b c z l j : ℕ}

theorem Lists.provision (h : Lists R Y Z Q p τ) (g : Regular t δ R)
    (e : Range t r (p^k) ρ R)
    (u : Correction k (classFactor k t) (p^k) ρ β ξ)
    (large : 8 ≤ p^k*r) (br : 2 ≤ β*r) (bn : 2 ≤ β*n) :
    Provision Y Q R ⌊ξ*r⌋₊ ⌊ξ*n⌋₊ ⌊β*r⌋₊ := by
  have hk : 1 ≤ k := by have := g.block;have := g.strength; omega
  let b := ⌊β*r⌋₊
  let c := ⌊β*n⌋₊
  obtain ⟨bp,bl,bu⟩ := round_half br
  obtain ⟨cp,cl,cu⟩ := round_half bn
  have hb := u.pos
  have hx := u.holes
  have zr := Nat.floor_le (show 0 ≤ ξ*r by positivity)
  have wn := Nat.floor_le (show 0 ≤ ξ*n by positivity)
  have pp := pow_pos h.pos k
  have loss := u.loss cu wn zr (e.deg hk pp h.one) e.total
  have l : (b:ℝ)+(b+k*((3*b:ℕ):ℝ)) ≤ p^k*r/4 := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right u.lists (Nat.cast_nonneg (α := ℝ) r),
      mul_le_mul_of_nonneg_left bu (by positivity : 0 ≤ 2+3*(k:ℝ))]
  obtain ⟨A,rob⟩ := h.robust g.nonempty hk large e.small
    (u := 3*b) (by linarith only [l,Nat.cast_nonneg (α := ℝ) b]) loss
  obtain ⟨d₁,d₂⟩ := u.products hk bl cl wn zr
  refine ⟨b,c,3*b,2*c,c,b,n^(t-2),A,p^k,bp,cp,bp,?_,?_,d₁,d₂,
    fun _ _ ne => pair_load g.strength g.block g.pack ne,?_,?_,e.quota h u cu,rob⟩
  · have : ⌊ξ*r⌋₊ ≤ b := Nat.floor_mono
      (mul_le_mul_of_nonneg_right u.below (Nat.cast_nonneg (α := ℝ) r))
    omega
  · have : ⌊ξ*n⌋₊ ≤ c := Nat.floor_mono
      (mul_le_mul_of_nonneg_right u.below (Nat.cast_nonneg (α := ℝ) n))
    omega
  · intro i x
    apply (Nat.cast_le (α := ℝ)).mp
    apply (u.link_load (classFactor_pos g.block) bu cu e.scale).trans
    apply le_trans _ (h.link x i)
    linarith only [mul_le_mul_of_nonneg_left (e.localDegree x) pp.le,
      mul_le_mul_of_nonneg_right h.slack
        (by positivity : 0 ≤ p^k*degree R {x}), (by positivity : 0 ≤ p^k*degree R {x})]
  · intro T
    apply (Nat.cast_le (α := ℝ)).mp
    apply le_trans _ (h.list T)
    change ((b+(b+k*(3*b)):ℕ):ℝ) ≤ _
    push_cast at l ⊢
    linarith only [l,mul_le_mul_of_nonneg_right h.slack (by positivity : 0 ≤ p^k*r),large]

theorem unit_charge (br : 2 ≤ β*r) : ((⌊β*r⌋₊:ℕ):ℝ)⁻¹ ≤ 2/β/r := by
  obtain ⟨_,s,_⟩ := round_half br
  rw [← div_mul_eq_div_div]
  have le := one_div_le_one_div_of_le (by linarith : 0 < β*r/2) s
  rw [one_div,one_div,inv_div] at le
  exact le

end
end Designs.Resolvable.ArrayPlan
