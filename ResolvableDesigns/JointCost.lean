module

public import ResolvableDesigns.SpreadBalance
public import ResolvableDesigns.ForcedLocation

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q l d : ℕ} {V : Finset (Fin n)} {R : Roots n l}
  {x : Fin n} {u : Fin l} {T : Face n k} {A : Face n (2*k)}
  {B D : Family n k} {G : Family n (2*k)} {ε η β ρ : ℝ}
  {a : Plan m} {L : Fin l → Finset (Fin m)} {H : Finset (Fin l × Fin m)}
  {f : Fin 3 → Fin q} {U : Face n k} {C : Board n q}
  {Y : Tiles k m V} {hk : 1 ≤ k} {i j : Fin m}

theorem joint_cost (out : R.inside V) (hk : 1 ≤ k) (hp : 0 < V.card)
    (hr : 0 < ρ) (hm : ρ*V.card ≤ (m : ℝ))
    (d : Draw (Family n (2*k))) (s : d.Spread (2*Omissions.rate (2*k) V.card))
    (D : Family n k) :
    d.prob (realised R V D) * (48/(m:ℝ))^(requested R D).card ≤
      (extraFactor k ρ / (V.card:ℝ)^(k-1))^D.card := by
  have h1 : (1:ℝ) ≤ V.card := by exact_mod_cast hp
  have hp' : (0:ℝ) < V.card := by positivity
  by_cases ex : ∃ G, realised R V D G
  · have b : 48/(m:ℝ) ≤ (48/ρ)/V.card := by
      rw [← div_mul_eq_div_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hm
    have hg : 0 ≤ groundFactor k := mul_nonneg zero_le_two (Omissions.factor_pos _).le
    have t := mul_le_mul (realised_bound hk hp d s ex)
      (pow_le_pow_left₀ (by positivity) b (requested R D).card) (by positivity) (by positivity)
    obtain ⟨G,p,_⟩ := ex
    exact t.trans (balance h1 hg (by positivity) card_image_le (requested_le R D)
      (p.balance out hk))
  · have := extra_pos k hr
    rw [Draw.prob,filter_false_of_mem (fun i _ h => ex ⟨_,h⟩),sum_empty,zero_mul]
    positivity

end
end Designs.Resolvable.Exchange
