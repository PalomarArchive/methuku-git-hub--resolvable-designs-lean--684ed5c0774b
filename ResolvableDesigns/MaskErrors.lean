module

public import ResolvableDesigns.RetainedMasks
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} {n k q : ℕ} {V F : Finset (Fin n)}
  {U : Fin n → Finset (Fin q)} {c : Colouring n k q} {D : Family n k}
  {Z A : Board n q} {W : Finset X} {Y : X → Board n q} {ω C : ℝ}
  {a t : ℝ} {w : X}
open Greedy
variable {B : Family n k} {η ε : ℝ}
  {β ρ : ℝ} {M : ℕ}
open Filter Topology

theorem eventually_linear (a b : ℝ) (hp : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, a+b*log M ≤ ε*M := by
  have e : Tendsto (fun z : ℝ => log z/z) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have d := (tendsto_const_nhds (x := a)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have l := d.add ((e.comp tendsto_natCast_atTop_atTop).const_mul b)
  simp only [Function.comp_def,mul_zero,add_zero,← mul_div_assoc,← add_div] at l
  filter_upwards [eventually_ge_atTop 1,l.eventually (gt_mem_nhds hp)] with M u v
  exact (div_le_iff₀ (Nat.cast_pos.mpr u)).mp v.le

theorem eventually_constant (a : ℝ) (hp : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, a ≤ ε*M := by simpa using eventually_linear a 0 hp

theorem eventually_logs (k : ℕ) (hq : 1 ≤ q) (hp : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, atomError k q M + overhead q M/2 ≤ ε*M := by
  let a := coeff k*(q:ℝ)*k + 2*q + ((1+(q:ℝ)^2)*(1+log q) + q.factorial*log 2)/2
  let b := 2*(q:ℝ) + (1+(q:ℝ)^2+q.factorial)/2
  filter_upwards [eventually_ge_atTop 1,eventually_linear a b hp] with M u v
  have z : 1 ≤ (M:ℝ) := by exact_mod_cast u
  have p : (0:ℝ) < M := Nat.cast_pos.mpr u
  have e := log_le_log (by positivity : 0 < (M:ℝ)+1)
    (show (M:ℝ)+1 ≤ 2*M by linarith)
  rw [log_mul (by norm_num) p.ne'] at e
  rw [atomError,overhead,Nat.cast_mul,log_mul (Nat.cast_pos.mpr hq).ne' p.ne']
  unfold a b at v
  linarith only [v,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg q.factorial : (0:ℝ) ≤ _)]

end
end Designs.Resolvable.Omissions
