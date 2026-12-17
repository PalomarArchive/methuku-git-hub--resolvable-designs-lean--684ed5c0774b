module

public import ResolvableDesigns.MaskBudget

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
variable (g : Budget k q V.card C ω β ρ ε η t) (r : Range V F β ρ)
include g r

theorem quadratic_cost (hz : Z ∈ smallRecords q V ε) :
    error q C * (((F.card:ℝ)+area Z)^2/V.card) ≤ ω * F.card / 4 := by
  have p : (0:ℝ) < V.card := Nat.cast_pos.mpr g.pos
  have ep : 0 ≤ error q C := add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) g.setup.pos.le)
  have h := pow_le_pow_left₀ (by positivity) (missed g r hz).1 2
  have u : ((F.card:ℝ)+area Z)^2/V.card ≤ 4*β*F.card := by
    rw [div_le_iff₀ p]
    linarith only [h,mul_le_mul_of_nonneg_right r.upper
      (Nat.cast_nonneg F.card : (0:ℝ) ≤ _)]
  linarith only [mul_le_mul_of_nonneg_left u ep,
    mul_le_mul_of_nonneg_right g.quadratic (Nat.cast_nonneg F.card : (0:ℝ) ≤ _)]

theorem cancellation (hz : Z ∈ smallRecords q V ε) :
    logAtom k V F Z + (logCount k V F Z C - ω*F.card)/2 ≤
      -(ω*ρ/4*V.card) := by
  have h := mul_le_mul_of_nonneg_left r.lower g.tolerance.le
  have u := coeff_nonneg (show 1 ≤ k from le_trans (by decide) g.order)
  unfold logAtom logCount estimate
  rw [Nat.cast_add]
  linarith only [g.logs,h,quadratic_cost g r hz,
    mul_nonneg u (Nat.cast_nonneg (area Z) : (0:ℝ) ≤ _)]

theorem one_record (hw : W.Nonempty) (rows : ∀ w ∈ W, Prescribes F (Y w))
    (B : Family n k) (hz : Z ∈ smallRecords q V ε) :
    let d := input_of_range g r hw rows
    (∑ i with failure W Y V Z (ω*F.card) (d.paint B) (d.record B) i,
      d.trial.w i) ≤ exp (-(ω*ρ/4*V.card)) := by
  let d := input_of_range g r hw rows
  exact ((record_ok g r hw rows hz).probability (fun i => (d.trial.pos i).le)
    (d.recorded B) (d.atom_bound B Z)).trans (exp_le_exp.mpr (cancellation g r hz))

end
end Designs.Resolvable.Omissions
