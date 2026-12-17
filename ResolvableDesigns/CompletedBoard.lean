module

public import ResolvableDesigns.FlexibleExtension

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

structure Sizes (k t : ℕ) (ν ε θ p δ η a : ℝ) : Prop where
  pos : 0 < η
  price : 2*η ≤ ε
  degree : 4*η ≤ ν/2
  main : 0 < a
  small : 384*(k:ℝ)^2*a ≤ 1
  cols : η+4*p ≤ a
  cap : rowFactor k*δ ≤ θ
  room : rowFactor k*δ ≤ p/2*classFactor k t
  load : (k:ℝ)*rowFactor k*δ ≤ (p^k)^2*classFactor k t/1024
  rows : rowFactor k*δ+η ≤ a*classFactor k t

theorem Sizes.built (s : Sizes k t ν ε θ p δ η a) (g : Regular t δ R) (base : Base t ν δ F R)
    (hv : 1 ≤ v) (adm : Admissible n k t v) (big : 2*k ≤ n)
    {Y Z Q : Board n (classes n k t v)} (h : Lists R Y Z Q p τ)
    (u : Correction k (classFactor k t) (p^k) (δ/(2*v)) β ξ)
    (many : 8 ≤ p^k*classes n k t v) (br : 2 ≤ β*classes n k t v) (bn : 2 ≤ β*n)
    (low : (delta (t-1) (R ∪ D):ℝ) ≤ ν*n)
    (d : Extended t η F R (Y ⊔ Z) Y D) :
    Built t v ν (2/β) ξ F R D := by
  have l := class_lower g.strength g.block hv big adm
  have c := g.bounds hv l s.load
  obtain ⟨pack,dis,avoid,rows,W,f,col⟩ := d
  have z : (delta 1 R:ℝ) + delta 1 D ≤ a*classes n k t v := by
    linarith only [g.point,rows,mul_le_mul_of_nonneg_right s.rows
      (by positivity : 0 ≤ (n:ℝ)^(t-1)),mul_le_mul_of_nonneg_left l s.main.le]
  exact ⟨pack,disjoint_union_left.mpr ⟨base.2.1,avoid⟩,low,W,Y ⊔ Z,Y,_,Q,_,a,f,h.layout f,
    h.large f c.colours big s.main.le s.small dis z col s.cols,
    h.provision g c u many br bn,unit_charge br⟩

theorem Sizes.selection (s : Sizes k t ν ε θ p δ η a) (ht : 2 ≤ t) (hk : t ≤ k)
    (hv : 1 ≤ v) (hd : 0 < δ) (hp : 0 < p)
    (u : Correction k (classFactor k t) (p^k) (δ/(2*v)) β ξ)
    (law : ∀ᶠ n : ℕ in atTop, ExtensionLaw g n k t v p θ η)
    (arrays : ∀ᶠ n : ℕ in atTop, ArrayLaw g n k t v δ p (tolerance k p)) :
    ∀ᶠ n : ℕ in atTop, k ∣ n → Admissible n k t v →
      ∀ F : Family n k, (delta 1 F : ℝ) ≤ θ * (n : ℝ)^(k-1) →
      ∀ R : Family n k, Base t ν δ F R →
        ∃ d : Draw (Family n k), d.Spread (ε / (n : ℝ)^(k-t)) ∧
          ∀ i, Built t v ν (2/β) ξ F R (d.value i) := by
  have he := s.pos
  have hb := u.pos
  have hc := classFactor_pos hk
  have hv' : 0 < ν/2/4 := by linarith only [he,s.degree]
  filter_upwards [eventually_ge_atTop (2*k),law,arrays,eventually_constant 2 hd,
    eventually_constant 2 hb,eventually_constant 8 (mul_pos (pow_pos hp k) hc),
    eventually_constant 2 (mul_pos hb hc),large_cut 4 (t-1) hv']
    with n big l y bn₀ bn pc bc cut dvd adm F host R res
  have pn : 0 < n := by omega
  have le : (n:ℝ) ≤ (n:ℝ)^(t-1) := by
    exact_mod_cast (Nat.le_self_pow (show t-1 ≠ 0 by omega) n)
  have h := regular res hk ht pn hd (bn₀.trans (mul_le_mul_of_nonneg_left le hd.le))
  have c := (mul_le_mul_of_nonneg_left le hc.le).trans (class_lower ht hk hv big adm)
  rw [mul_assoc] at pc bc
  obtain ⟨Y,Z,Q,lists,grp⟩ := y adm R h
  obtain ⟨b,spr,ok⟩ := l.actual hk ht dvd adm h res s.cap host grp he s.degree cut
  refine ⟨b,fun T => (spr T).trans (pow_le_pow_left₀ (by positivity) ?_ _),fun i =>
    s.built h res hv adm big lists u
      (pc.trans (mul_le_mul_of_nonneg_left c (by positivity)))
      (bc.trans (mul_le_mul_of_nonneg_left c hb.le)) bn (ok i).1 (ok i).2⟩
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right s.price (by positivity)

end
end Designs.Resolvable.ArrayPlan
