module

public import ResolvableDesigns.MaskErrors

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
open Filter

theorem eventually_deletes (k q : ℕ) (hp : 0 < ε)
    (small : 8*k*q*factor k*η ≤ ε) :
    ∀ᶠ M : ℕ in atTop, 4*expectedLoss k q M η ≤ ε*M := by
  let a := 8*((q:ℝ)*k + k*(q*(q*(k:ℝ)^2*factor k^2)))
  filter_upwards [eventually_constant a hp] with M h
  unfold expectedLoss
  unfold a at h
  linarith only [h,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg M : (0:ℝ) ≤ _)]

theorem tail_eventually (hp : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, 4 ≤ exp (ε*M) := by
  filter_upwards [eventually_constant 3 hp] with M h
  linarith only [h,add_one_le_exp (ε*M)]

theorem eventually_budget (hk : 2 ≤ k) (h : Parameters q (loss k) C) (hw : 0 < ω)
    (hr : 0 < ρ) (he : 0 < ε) (ht : 0 ≤ t) (u : ε ≤ ρ)
    (b : 4*β ≤ loss k) (b' : 16*error q C*β ≤ ω)
    (sl : t*ε+q*exp (-t) ≤ ω*ρ/8) (se : 8*k*q*factor k*η ≤ ε) :
    ∀ᶠ M : ℕ in atTop, Budget k q M C ω β ρ ε η t := by
  have e : 0 < ω*ρ/8 := by positivity
  have v : 0 < 1-2*β := by linarith only [b,loss_le (le_trans (by decide : 1 ≤ 2) hk)]
  filter_upwards [eventually_ge_atTop 1,eventually_constant (2*k) v,
    eventually_deletes k q he se,eventually_logs k (le_trans (by decide) h.large.two) e,
    tail_eventually e] with M p m d l a
  exact ⟨hk,h,p,hw,hr,he,ht,u,b,b',sl,by linarith only [m],d,l,a⟩

end
end Designs.Resolvable.Omissions
