module

public import ResolvableDesigns.LogDefect

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {s x y z a χ θ : ℝ}

theorem defect_upper (hs : 0 < s) (hx : 0 ≤ x) :
    defect s x ≤ (x-s)^2/s := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simp only [defect,zero_mul,sub_zero,zero_add,zero_sub,neg_sq]
    field_simp
    exact le_rfl
  have u := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h hs)) h.le
  unfold defect
  refine (show x*log (x/s)-x+s ≤ x*(x/s-1)-x+s by linarith only [u]).trans_eq ?_
  field_simp
  ring

theorem log_gap (ha : 0 < a) (hs : a ≤ s) (hz : a ≤ z) :
    |log (z/s)| ≤ |z-s|/a := by
  have ps := ha.trans_le hs
  have pz := ha.trans_le hz
  have e {b c : ℝ} (hb : a ≤ b) (hc : a ≤ c) : log (b/c) ≤ |b-c|/a := by
    have pc := ha.trans_le hc
    refine (log_le_sub_one_of_pos (div_pos (ha.trans_le hb) pc)).trans ?_
    rw [show b/c-1=(b-c)/c from by field_simp]
    exact (div_le_div_of_nonneg_right (le_abs_self _) pc.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) ha hc)
  apply abs_le.mpr
  refine ⟨neg_le.mp ?_,e hz hs⟩
  rw [← log_inv,inv_div,abs_sub_comm]
  exact e hs hz

theorem intermediate (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a)
    (as' : a ≤ s) (az : a ≤ z) :
    defect s x ≤ defect s y + ((x-z)^2 + |x-y| * |z-s|)/a := by
  have p := ha.trans_le az
  have u := le_abs_self ((x-y)*log (z/s))
  rw [abs_mul] at u
  have t := u.trans (mul_le_mul_of_nonneg_left (log_gap ha as' az) (abs_nonneg _))
  have v := (defect_upper p hx).trans (div_le_div_of_nonneg_left (sq_nonneg _) ha az)
  rw [change_base hs p hx,change_base hs p hy,add_div,mul_div_assoc]
  linarith only [defect_nonneg p hy,v,t]

end
end Designs.Resolvable.Entropy
