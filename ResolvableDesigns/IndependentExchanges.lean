module

public import ResolvableDesigns.SwitchParameters
public import ResolvableDesigns.RootDegrees

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy Filter
variable {k n l q M : ℕ} {β ρ η : ℝ} {V : Finset (Fin n)} {B : Family n k}

def SwitchLaw (k q M : ℕ) (κ η C : ℝ) : Prop :=
  ∀ (n l : ℕ) (V : Finset (Fin n)), V.card = M → (l:ℝ) ≤ κ*M →
    ∀ (R : Roots n l), R.inside V → ∀ B : Family n k, Host B V η →
    ∀ f : Fin 3 → Fin q, ∃ w : Draw (Family n k), w.Spread (C / (M:ℝ)^(k-1)) ∧
      ∀ i, Switches R V B f (w.value i) ∧
        (∀ u, ∀ x ∈ R.ends u, Designs.degree (w.value i) {x} = 1) ∧
        (∀ x ∈ V, Designs.degree (w.value i) {x} ≤ q)

theorem Host.increase (h : Host B V η) (he : η ≤ β) : Host B V β :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right he (by positivity))

/-- Independent exchanges, §6. The constants are uniform over all ambient
orders n, including orders much larger than the auxiliary set. -/
theorem independent_exchanges (hk : 2 ≤ k) :
    ∃ q ≥ 3, ∃ κ η C : ℝ, 0 < κ ∧ 0 < η ∧ 0 < C ∧
      ∀ᶠ M : ℕ in atTop, SwitchLaw k q M κ η C := by
  obtain ⟨q,hq,β,hβ,v⟩ := core_law hk
  obtain ⟨ρ,hr,r,a,b⟩ := switch_scale hk hβ
  obtain ⟨η,he,u⟩ := v ρ hr r
  have t := Omissions.factor_pos (2*k)
  let δ := min η (ρ/(384*Omissions.factor (2*k)))
  have hp : 0 < δ := by unfold δ;positivity
  refine ⟨q,hq,ρ/48,δ,switchFactor k q ρ,by positivity,hp,factor_pos k q hr,?_⟩
  filter_upwards [eventually_ge_atTop 1,u,switch_size hk hr a b]
    with M p core m0 n l V hv hl R out B h f
  subst M
  obtain ⟨m,z,room,low,lo,hi⟩ := m0
  have hδ : 384*δ*Omissions.factor (2*k)*V.card ≤ m := by
    have e := (le_div_iff₀ (by positivity : 0 < 384*Omissions.factor (2*k))).mp
      (show δ ≤ _ from min_le_right _ _)
    linarith only [low,mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) V.card)]
  have lm : 48*l ≤ m := by
    have t : (48:ℝ)*l ≤ m := by linarith only [hl,low]
    exact_mod_cast t
  obtain ⟨d,s,g⟩ := sample_ground h R (by omega) (by omega : 1 ≤ m) room hδ (switch_tail z lm)
  obtain ⟨w,ws,ok⟩ := combine_switch out hk p hr low (by omega) lm core
    (h.increase (min_le_left _ _)) lo hi d s g f
  exact ⟨w,ws,fun i => ⟨ok i,fun _ _ v => (ok i).root_degree out v,
    fun x _ => (ok i).degree x⟩⟩

end
end Designs.Resolvable.Exchange
