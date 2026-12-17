module

public import ResolvableDesigns.GroundTiles

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q l d : ℕ} {V : Finset (Fin n)} {R : Roots n l}
  {x : Fin n} {u : Fin l} {T : Face n k} {A : Face n (2*k)}
  {B D : Family n k} {G : Family n (2*k)} {ε η β ρ : ℝ}
open Filter

theorem Host.core_size (h : Host B V η) (hk : 2 ≤ k)
    (T : Tiles k m V) {z : ℝ} (u : 2*η ≤ z) (g : 2*(2*(k:ℝ))^2 ≤ z*V.card) :
    (((B ∩ Omissions.within k V) ∪ T.exceptions).card:ℝ) ≤ z*(V.card:ℝ)^k := by
  have e : ((T.exceptions.card):ℝ) ≤ (2*(k:ℝ))^2*(V.card:ℝ)^(k-1) :=
    by exact_mod_cast T.exception_count hk
  have t := mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ (V.card:ℝ)^(k-1))
  rw [mul_assoc z,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)] at t
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  linarith only [h.internal_bound (by omega),t,e,
    mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (V.card:ℝ)^k)]

def CoreLaw (k q M : ℕ) (β ρ η : ℝ) : Prop :=
  ∀ (n m : ℕ) (V : Finset (Fin n)), V.card = M →
    ρ*M ≤ ((m*(2*k):ℕ):ℝ) → ((m*(2*k):ℕ):ℝ) ≤ β*M →
    ∀ (T : Tiles k m V) (B : Family n k), Host B V η → ∀ f : Fin 3 → Fin q,
    ∃ d : Draw (Family n k), d.Spread (Omissions.spreadFactor k q / (M:ℝ)^(k-1)) ∧
      ∀ i, IsPacking 2 (d.value i) ∧ Disjoint (d.value i) B ∧
        ∃ C, T.Core f (d.value i) C

theorem core_law (hk : 2 ≤ k) :
    ∃ q ≥ 3, ∃ β : ℝ, 0 < β ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ β →
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ M : ℕ in atTop, CoreLaw k q M β ρ η := by
  have kpos : 1 ≤ k := by omega
  obtain ⟨q,hq,x⟩ := Omissions.masks hk
  obtain ⟨β,hβ,y⟩ := x _ (wordLoss_pos kpos)
  refine ⟨q,hq,β,hβ,?_⟩
  intro ρ p t
  obtain ⟨ε,e,a⟩ := y ρ p t
  obtain ⟨η,z,b⟩ := a ε e le_rfl
  refine ⟨η/2,half_pos z,?_⟩
  filter_upwards [b η z le_rfl,Omissions.eventually_constant (2*(2*(k:ℝ))^2) z]
    with M c l n m V v low hi T B h f
  subst M
  have r : Omissions.Range V T.ground β ρ :=
    ⟨T.ground_sub,by rw [T.ground_card kpos];exact low,by rw [T.ground_card kpos];exact hi⟩
  obtain ⟨d,s,g⟩ := c n V T.ground rfl r (Word m) univ (T.holes f)
    univ_nonempty (fun _ _ => T.prescribes f _) _ (h.core_size hk T (by linarith) l)
  refine ⟨d,s,?_⟩
  intro i
  obtain ⟨u,w,C,o,_⟩ := Tiles.supports_core hk (g i)
  refine ⟨u,disjoint_left.mpr (fun A m t => ?_),C,o⟩
  exact disjoint_left.mp w m (mem_inter.mpr ⟨t,Omissions.mem_within.mpr (o.internal A m)⟩)

end
end Designs.Resolvable.Exchange
