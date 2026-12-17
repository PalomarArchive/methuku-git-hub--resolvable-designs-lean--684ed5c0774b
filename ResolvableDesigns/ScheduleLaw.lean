module

public import ResolvableDesigns.ScheduleTolerance

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Exchange
variable {ι : Type} {n k t m q r w L b c : ℕ} {a p η κ C ε : ℝ}
  {S A : Finset ι} {i j : ι} {x : Fin n} {y : Fin r} {V : Finset (Fin n)}
  {D G F : Family n k} {h : Journal ι n k} {K : Board n r} {e : Entry n k}
variable {J : ι → Task n r q}
open Filter
variable {δ ρ : ℝ}

theorem switch_floor (ha : 0 < a)
    (h : ∀ᶠ m : ℕ in atTop, SwitchLaw k q m κ η C) :
    ∀ᶠ n : ℕ in atTop, SwitchLaw k q ⌊a*n⌋₊ κ η C := by
  obtain ⟨m,v⟩ := eventually_atTop.1 h
  filter_upwards [Omissions.eventually_constant m ha] with n u
  exact v _ (Nat.le_floor u)

def ScheduleLaw (n k t q : ℕ) (κ a δ ε : ℝ) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] {r : ℕ} (A : Finset ι) (J : ι → Task n r q)
    (K : Board n r) (G F : Family n k), Bounds A J K G F t κ a δ →
    ∃ d : Draw (Family n k), d.Spread (ε/(n:ℝ)^(k-t)) ∧
      ∀ i, Embedded A J K G F t ⌊a*n⌋₊ ε (d.value i)

theorem scheduled (hk : t < k) (ht : 2 ≤ t) (pos : 0 < C) (he : 0 < η)
    (sw : ∀ᶠ m : ℕ in atTop, SwitchLaw k q m ρ η C)
    (good : Allowance k q η C ε δ) (less : κ ≤ ρ) (hκ : 12*κ ≤ 1)
    (ha : 0 < a) (sa : 8*a ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ScheduleLaw n k t q κ a δ ε := by
  have hδ := good.pos
  filter_upwards [eventually_ge_atTop 1,auxiliary_floor (by omega : 2 ≤ k) he ha sa,
    switch_floor ha sw,enough ht hδ,visit_cut k ht ha hδ] with n hn base apply_sw v cut
  intro ι _ r A J K G F x
  have cap := x.fits less hκ ha sa v.1 v.2 good
  have bc : visits t n δ ≤ visits t n (δ/a) := by
    apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_right (le_div_iff₀ ha |>.mpr
      (mul_le_of_le_one_right hδ.le (by linarith))) (by positivity)
  obtain ⟨d,s,g⟩ := install ht hk hn ha sa pos.le base.2 apply_sw cap (cut _ _ bc v.1)
  have h : rate k (visits t n (δ/a)) (visits t n δ) ⌊a*n⌋₊ a C ≤ ε/(n:ℝ)^(k-t) :=
    (price_bound hk.le (by omega) hn ha pos hδ base.1 (slots_scale ha hδ t n)
      (Nat.floor_le (by positivity))).trans (div_le_div_of_nonneg_right good.prob (by positivity))
  have z : 0 ≤ rate k (visits t n (δ/a)) (visits t n δ) ⌊a*n⌋₊ a C := by
    unfold rate batchRate
    positivity
  exact ⟨d,fun T => (s T).trans (pow_le_pow_left₀ z h _),fun i => finish_install good (g i)⟩

/-- Execute all batches, with a small coefficient chosen before the
fraction of points to be sampled inside each batch. -/
theorem schedule_law (hk : t < k) (ht : 2 ≤ t) :
    ∃ q ≥ 3, ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ a : ℝ, 0 < a → 8*a ≤ 1 → ∀ᶠ n : ℕ in atTop, ScheduleLaw n k t q κ a δ ε := by
  obtain ⟨q,hq,ρ,η,C,hρ,he,hc,v⟩ := independent_exchanges (by omega : 2 ≤ k)
  let κ := min ρ (1/12)
  have less : κ ≤ ρ := min_le_left _ _
  have small : 12*κ ≤ 1 := by linarith only [show κ ≤ 1/12 from min_le_right _ _]
  refine ⟨q,hq,κ,by unfold κ;positivity,?_⟩
  intro ε hε
  obtain ⟨δ,g⟩ := allowance k q he hc hε
  exact ⟨δ,g.pos,fun a ha sa => scheduled hk ht hc he v g less small ha sa⟩

end
end Designs.Resolvable.Batches
