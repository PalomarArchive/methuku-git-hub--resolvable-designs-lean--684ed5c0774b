module

public import ResolvableDesigns.FiniteConstruction

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open ArrayPlan Sampling Filter Real Rectangles
variable {n r t g j k v : ℕ} {α β δ ε η p : ℝ}

structure Rates (v : ℕ) (δ ε α β η : ℝ) : Prop where
  one : 0 < α
  two : 0 < β
  three : 0 < ε
  four : 0 < δ
  ratio : 8*β ≤ α
  width : 1028*(β+β) ≤ 1/4
  small : δ ≤ 1/16
  tiny : 32*δ ≤ ε
  bill : 1028*(δ+ε) ≤ β
  rows : (δ+δ+α+α)*v ≤ η
  cols : β+β ≤ η

theorem choose_rates (v : ℕ) (d : 0 < η) :
    ∃ δ ε α β, Rates v δ ε α β η := by
  obtain ⟨α,z,a⟩ := ((smaller _ d).and
    (shrink (x := 4*(v:ℝ)+1) (by positivity) d)).exists
  obtain ⟨β,w,e⟩ := ((smaller _ (show (0:ℝ)<1/8224 by norm_num)).and
    (shrink (x := 8) (by norm_num) z.1)).exists
  refine ⟨β/65792,β/2056,α,β,z.1,w.1,by have := w.1; positivity,by have := w.1;positivity,
    e,by linarith only [w.2],by linarith only [w.2],by linarith,
    by linarith only [w.1],?_,by linarith only [e,z.2,w.1]⟩
  have t : β/65792 ≤ α := by linarith only [e,w.1]
  linarith only [a,z.1,mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α := ℝ) v)]

theorem Rates.eventually (d : Rates v δ ε α β η) (hk : t < k) (ht : 2 ≤ t)
    (hv : 1 ≤ v) (hg : 16 ≤ g) :
    ∀ᶠ n : ℕ in atTop, Admissible n k t v →
      Scales n (classes n k t v) t g δ ε α β η := by
  have e := classFactor_pos hk.le
  filter_upwards [eventually_ge_atTop (2*k),
    Omissions.eventually_constant 2056 (mul_pos d.one e),
    Omissions.eventually_constant 2 d.three] with n high big b h
  have l : (n:ℝ) ≤ (n:ℝ)^(t-1) := by
    exact_mod_cast Nat.le_self_pow (show t-1 ≠ 0 by omega) n
  have r := (mul_le_mul_of_nonneg_left l e.le).trans (class_lower ht hk.le hv high h)
  have m : 2056 ≤ α * (classes n k t v:ℝ) := by
    rw [mul_assoc] at big
    exact big.trans (mul_le_mul_of_nonneg_left r d.one.le)
  have s : 0 < α * (classes n k t v:ℝ) := lt_of_lt_of_le (by norm_num) m
  refine ⟨⟨d.two.le,d.ratio,by simpa using d.width,by norm_num; exact m,s,by omega⟩,
    d.four.le,d.small,d.tiny,d.bill,hg,?_,b,?_,d.cols⟩
  · exact Nat.cast_pos.mp (pos_of_mul_pos_right s d.one.le)
  · have z : (classes n k t v:ℝ) ≤ v*(n:ℝ)^(t-1) := by
      exact_mod_cast Colour.class_bound n k v t
    have y := d.four
    have a := d.one
    apply (mul_le_mul_of_nonneg_left z (show 0 ≤ δ+δ+α+α by positivity)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right d.rows (by positivity)

end
end Designs.Resolvable.Layout
