module

public import ResolvableDesigns.PatchSupply
public import ResolvableDesigns.DesignSize
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Fractional
open Finset Designs.Resolvable.Patch
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k}

def star (D : Family n k) (x : Fin n) := D.filter fun T => x ∈ T.val

@[simp] theorem card_star (D : Family n k) (x : Fin n) :
    (star D x).card = degree D {x} := by simp [star,degree]

def pairDegree (n k t v : ℕ) := v*(n-2).choose (t-2) / (k-2).choose (t-2)

theorem design_pair (hd : IsDesign t v D) (hk : t ≤ k) (ht : 2 ≤ t) (ne : x ≠ y) :
    (both D x y).card = pairDegree n k t v := by
  let e : Face n 2 := ⟨{x,y},by simp [ne]⟩
  have a := flags D e ht
  rw [sum_congr rfl (fun u _ => hd.2 u),sum_const,smul_eq_mul] at a
  have f := full_degree e ht
  unfold degree at f
  rw [f,mul_comm] at a
  rw [pairDegree,a,Nat.mul_div_cancel _ (Nat.choose_pos (Nat.sub_le_sub_right hk 2))]
  simp [degree,both,e,insert_subset_iff]

/-- Sum of all contributions to a cell in the untrimmed design. -/
theorem star_sum (pt : degree D {x} = r)
    (pair : ∀ y, x ≠ y → (both D x y).card = h) (z : Fin n → ℝ) :
    ∑ T ∈ star D x, ∑ y ∈ T.val, z y =
      ((r : ℝ)-h)*z x + (h : ℝ)*∑ y, z y := by
  calc
    _ = ∑ y, ((both D x y).card : ℝ)*z y := by
      have a (T : Face n k) : ∑ y ∈ T.val, z y = ∑ y, if y ∈ T.val then z y else 0 := by
        rw [← sum_filter]
        simp
      rw [sum_congr rfl (fun T _ => a T),sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,star,filter_filter,both]
    _ = ∑ y, ((if x = y then ((r : ℝ)-h)*z x else 0) + (h : ℝ)*z y) := by
      refine sum_congr rfl fun y _ => ?_
      by_cases e : x = y
      · subst y
        have d : both D x x = star D x := by simp [both,star]
        rw [d,card_star,pt,ite_eq_left rfl]
        ring
      · rw [pair y e,ite_eq_right e,zero_add]
    _ = _ := by simp [sum_add_distrib,mul_sum]

theorem pair_identity (hd : IsDesign t v D) (hk : t ≤ k) (ht : 2 ≤ t)
    (x : Fin n) :
    ((pairDegree n k t v : ℝ))*((n : ℝ)-1) =
      ((k : ℝ)-1)*classes n k t v := by
  have a := star_sum (point_design hd hk (by omega) x)
    (fun _ ne => design_pair hd hk ht ne) (fun _ => 1)
  have st : ∀ T : Face n k, T.val.card = k := fun T => T.property
  simp only [sum_const,st,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    card_star,point_design hd hk (by omega : 1 ≤ t)] at a
  linarith

/-- Parameters used for the perturbation argument. Here A is the set of
ordinary blocks left after removing the reserve and the flexible packing. -/
structure Dense (D A : Family n k) (B : Board n r) (h : ℕ) (δ : ℝ) : Prop where
  pos : 0 < (r : ℝ)
  block : 1 ≤ k
  small : 0 ≤ δ
  tiny : 128 * (k : ℝ) * δ ≤ 1
  sub : A ⊆ D
  point : ∀ x, degree D {x} = r
  pair : ∀ x y, x ≠ y → (both D x y).card = h
  half : 2*(h : ℝ) ≤ r
  balanced : ∀ x, degree A {x} = row B x
  lists : ∀ T ∈ A, (1-δ)*r ≤ ((palette B T).card : ℝ)
  cells : ∀ i, ∀ x ∈ B i, (1-δ)*r ≤
    (((star A x).filter fun T => i ∈ palette B T).card : ℝ)

end
end Designs.Resolvable.Fractional
