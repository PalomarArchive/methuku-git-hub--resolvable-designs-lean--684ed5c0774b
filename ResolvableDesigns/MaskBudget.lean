module

public import ResolvableDesigns.TrialBound
public import ResolvableDesigns.RecordBound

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

/-- Explicit numerical choices for a batch on M points. The minimum
proportion ρ of prescribed points is fixed after the upper bound β. -/
structure Budget (k q M : ℕ) (C ω β ρ ε η t : ℝ) : Prop where
  order : 2 ≤ k
  setup : Parameters q (loss k) C
  pos : 0 < M
  tolerance : 0 < ω
  floor : 0 < ρ
  left : 0 < ε
  tilt : 0 ≤ t
  few : ε ≤ ρ
  small : 4*β ≤ loss k
  quadratic : 16*error q C*β ≤ ω
  union : t*ε + q*exp (-t) ≤ ω*ρ/8
  trim : 2*(β*(M:ℝ)+k) ≤ M
  deletes : 4*expectedLoss k q M η ≤ ε*M
  logs : atomError k q M + overhead q M/2 ≤ ω*ρ/8*M
  tail : 4 ≤ exp (ω*ρ/8*M)

structure Range (V F : Finset (Fin n)) (β ρ : ℝ) : Prop where
  sub : F ⊆ V
  lower : ρ*V.card ≤ (F.card:ℝ)
  upper : (F.card:ℝ) ≤ β*V.card

variable (g : Budget k q V.card C ω β ρ ε η t) (r : Range V F β ρ)

include g r in
theorem input_of_range (hw : W.Nonempty) (h : ∀ w ∈ W, Prescribes F (Y w)) :
    Input k W Y V F := by
  refine ⟨g.order,hw,h,r.sub,?_⟩
  have e : 2*((F.card:ℝ)+k) ≤ V.card := by linarith only [r.upper,g.trim]
  exact_mod_cast e

include g r in
theorem missed (hz : Z ∈ smallRecords q V ε) :
    (F.card:ℝ) + area Z ≤ 2*F.card ∧
    (F.card:ℝ) + area Z ≤ loss k/2*V.card := by
  have u := (mem_filter.mp hz).2.trans
    ((mul_le_mul_of_nonneg_right g.few (Nat.cast_nonneg _)).trans r.lower)
  have y := mul_le_mul_of_nonneg_right g.small (Nat.cast_nonneg V.card : (0:ℝ) ≤ _)
  exact ⟨by linarith only [u],by linarith only [u,r.upper,y]⟩

include g r in
theorem record_ok (hw : W.Nonempty) (h : ∀ w ∈ W, Prescribes F (Y w))
    (hz : Z ∈ smallRecords q V ε) : RecordOK k W Y V F Z C :=
  ⟨le_trans (by decide) g.order,g.setup,hw,h,g.pos,mem_records.mp (mem_filter.mp hz).1,
    (missed g r hz).2⟩

end
end Designs.Resolvable.Omissions
