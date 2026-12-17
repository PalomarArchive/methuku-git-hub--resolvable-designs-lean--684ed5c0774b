module

public import ResolvableDesigns.CentralLaw

@[expose] public section
namespace Designs.Resolvable.Requests
open Finset
open scoped Classical
noncomputable section

open Batches Greedy Exchange
variable {ι : Type} {n k t q m r h H d : ℕ} {x : Fin n} {y : Fin r}
  {s S : Finset ι} {u v : ι} {K : Board n r} {F G D : Family n k}
  {a κ δ ε γ : ℝ}
variable {R : ι → Request n r} {c : Key r} {b : Bin r} {f : ι → ℕ} {j : ℕ}
variable {hr : q ≤ r} {J : Bin r → Task n r q}
open ArrayPlan Filter Real
open scoped Topology
variable {τ : ℝ} {v : ℕ}
variable {C P A : Family n k} {X Y W Z B : Board n r}
variable {η θ p : ℝ} {g : ℕ}

theorem CentralLaw.extend (a : CentralLaw g n k t v H d p θ γ)
    (b : RequestLaw n k t v H d η (ε/2)) (e : 0 < ε) (l : 0 < γ)
    (z : γ ≤ ε/2) (s : γ ≤ η/2) :
    ExtensionLaw g n k t v p (min θ γ) ε := by
  intro dvd adm F P pack dis root host X Y grp sub
  have l₁ : min θ γ ≤ θ := min_le_left _ _
  have l₂ : min θ γ ≤ γ := min_le_right _ _
  obtain ⟨u,c,ok⟩ := a dvd adm F P pack dis
    (root.trans (mul_le_mul_of_nonneg_right l₁ (by positivity)))
    (host.trans (mul_le_mul_of_nonneg_right l₁ (by positivity))) X Y grp sub
  have price : γ+ε/2 ≤ ε := by linarith only [z]
  have step (i : u.Ω) : ∃ v : Draw (Family n k), v.Spread ((ε/2)/(n:ℝ)^(k-t)) ∧
      ∀ j, Extended t ε F P X Y (u.value i ∪ v.value j) := by
    obtain ⟨ι,S,R,K,W,h,xs,ws,out,covers⟩ := (ok i).choices.plan
    have sp := h.increase (show γ ≤ η by linarith)
    have cap := union_cap
      (root.trans (mul_le_mul_of_nonneg_right l₂ (by positivity)))
      (ok i).degree (show γ+γ ≤ η by linarith only [s])
    obtain ⟨d,q,p⟩ := b adm S R K _ F sp (ok i).pack cap
      (host.trans (mul_le_mul_of_nonneg_right (by linarith only [l₂,l,s]) (by positivity)))
    exact ⟨d,q,fun j => (ok i).extend (p j) sub xs ws out covers h.locked price⟩
  choose w cost ext using step
  have c' : u.Spread ((ε/2)/(n:ℝ)^(k-t)) := fun T => (c T).trans
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right z (by positivity)) _)
  have m := Draw.Spread.join (by positivity) c' cost
  rw [← mul_div_assoc,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at m
  exact ⟨_,m,fun i => ext i.1 i.2⟩

theorem CentralConstruction.extension (step : CentralConstruction) : Extension := by
  intro k t v hk ht hv ε e
  obtain ⟨η,z,b⟩ := request_law hk ht hv (half_pos e)
  let γ := min (ε/2) (η/2)
  have hp : 0 < γ := by unfold γ;positivity
  obtain ⟨g,H,d,p,θ,x,y,r,grid,w,a⟩ := step k t v hk ht hv γ hp
  have l : γ ≤ ε/2 := min_le_left _ _
  refine ⟨g,p,min θ γ,x,y,by linarith only [r,l,e],grid,by positivity,?_⟩
  filter_upwards [a,b H d] with n h u
  exact h.extend u e hp l (min_le_right _ _)

theorem proposition_of_central (step : CentralConstruction) : PropositionTwo :=
  proposition_of_extension step.extension

end
end Designs.Resolvable.Requests
