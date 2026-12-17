module

public import ResolvableDesigns.ConditionalUnion
public import ResolvableDesigns.ExtraLaw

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

def switchFactor (k q : ℕ) (ρ : ℝ) :=
  2*max (Omissions.spreadFactor k q) (extraFactor k ρ)

theorem factor_pos (k q : ℕ) (h : 0 < ρ) : 0 < switchFactor k q ρ :=
  mul_pos zero_lt_two ((extra_pos _ h).trans_le (le_max_right _ _))

theorem charge_avg (out : R.inside V) (hk : 1 ≤ k) (hp : 0 < V.card)
    (hr : 0 < ρ) (hm : ρ*V.card ≤ (m : ℝ))
    (d : Draw (Family n (2*k))) (s : d.Spread (2*Omissions.rate (2*k) V.card))
    (D : Family n k) :
    (∑ i, d.w i * charge R V m (d.value i) D) ≤
      (extraFactor k ρ / (V.card:ℝ)^(k-1))^D.card := by
  apply le_trans _ (joint_cost out hk hp hr hm d s D)
  simp only [Draw.prob,sum_filter,sum_mul,charge,mul_ite,ite_mul,mul_zero,zero_mul,le_refl]

theorem combine_switch (out : R.inside V) (k2 : 2 ≤ k) (p : 0 < V.card)
    (hr : 0 < ρ) (hm : ρ*V.card ≤ (m : ℝ))
    (z : 48 ≤ m) (hl : 48*l ≤ m)
    (u : CoreLaw k q V.card β ρ η) (h : Host B V η)
    (lo : ρ*V.card ≤ ((m*(2*k):ℕ):ℝ)) (hi : ((m*(2*k):ℕ):ℝ) ≤ β*V.card)
    (d : Draw (Family n (2*k))) (s : d.Spread (2*Omissions.rate (2*k) V.card))
    (g : ∀ i, GoodGround m R B V (d.value i)) (f : Fin 3 → Fin q) :
    ∃ w : Draw (Family n k), w.Spread (switchFactor k q ρ / (V.card:ℝ)^(k-1)) ∧
      ∀ i, Switches R V B f (w.value i) := by
  have hk : 1 ≤ k := by omega
  choose Y sel using fun i => (g i).tiles hk
  choose e es ey using fun i => u n m V rfl lo hi (Y i) B h f
  choose a sa ok using fun i j => sample_extra out k2 z hl (g i) (sel i)
    (ey i j).1 (ey i j).2.1 (ey i j).2.2.choose_spec
  have hp : 0 ≤ Omissions.spreadFactor k q / (V.card:ℝ)^(k-1) := by
    have := Omissions.factor_pos k
    unfold Omissions.spreadFactor
    positivity
  have hq : 0 ≤ extraFactor k ρ / (V.card:ℝ)^(k-1) :=
    div_nonneg (extra_pos k hr).le (by positivity)
  have b := conditional_union d e a (charge R V m) hp hq es sa
    (charge_avg out hk p hr hm d s)
  rw [max_div_div_right (by positivity : 0 ≤ (V.card:ℝ)^(k-1)),← mul_div_assoc] at b
  exact ⟨_,b,fun i => ok i.1 i.2.1 i.2.2⟩

end
end Designs.Resolvable.Exchange
