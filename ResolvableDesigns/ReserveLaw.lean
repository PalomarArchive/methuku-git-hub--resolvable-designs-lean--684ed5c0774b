module

public import ResolvableDesigns.ReserveScale

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {n k t : ℕ} {δ ε ν : ℝ}

/-- The reserve required for the construction can be made at any sufficiently
small positive density. Its spread coefficient and the (t-1)-degree tolerance
are independent inputs. -/
theorem reserve_law (k t : ℕ) (hk : t < k) (ht : 2 ≤ t) (ε ν : ℝ)
    (he : 0 < ε) (hv : 0 < ν) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ F : Family n k, (delta 1 F : ℝ) ≤ η*(n : ℝ)^(k-1) →
    ∃ p : Draw (Family n k),
      (∀ T : Family n k, p.prob (T ⊆ ·) ≤ (ε / (n : ℝ)^d k t)^T.card) ∧
      (∀ i, IsPacking t (p.value i) ∧ Disjoint (p.value i) F ∧
        (p.value i).card = n * ⌊δ * (n : ℝ)^(t-1)⌋₊ ∧
        (delta (t-1) (p.value i) : ℝ) ≤ ν*n ∧
        ∀ x : Fin n, δ/2 * (n : ℝ)^(t-1) ≤ degree (p.value i) {x} ∧
          (degree (p.value i) {x} : ℝ) ≤ (auxCap k+1 : ℝ) * δ * (n : ℝ)^(t-1)) := by
  have kp : 0 < k := by omega
  have op : (0 : ℝ) < overhead k := Nat.cast_pos.mpr (overhead_pos k)
  have fp : (0 : ℝ) < factor k := Nat.cast_pos.mpr (factor_pos k)
  refine ⟨(factor k : ℝ)⁻¹,min (min (1/overhead k) (ν/2/overhead k)) (ε/(k*factor k)),
    by positivity, by positivity,?_⟩
  intro δ hd small
  obtain ⟨⟨a,b⟩,c⟩ := (le_min_iff.trans (and_congr_left' le_min_iff)).mp small
  have rows := (le_div_iff₀' op).mp a
  have links := (le_div_iff₀' op).mp b
  have price := (le_div_iff₀' (show 0 < (k : ℝ)*factor k by positivity)).mp c
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2/ν) (2/δ))
  refine ⟨max (2*k) N,?_⟩
  intro n hn F host
  obtain ⟨order,nn⟩ := max_le_iff.mp hn
  have pn : 0 < n := by omega
  have h := max_le_iff.mp (hN.le.trans (Nat.cast_le.mpr nn))
  have hnν := (div_le_iff₀' hv).mp h.1
  have hnδ : 2 ≤ δ * (n : ℝ)^(t-1) := by
    exact ((div_le_iff₀' hd).mp h.2).trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by exact_mod_cast pn) (by omega)) hd.le)
  have plan := scaled_plan hk ht order hnν hnδ rows links host
  obtain ⟨p,out,spread⟩ := plan.draw
  obtain ⟨_,low,up⟩ := round_half hnδ
  refine ⟨p,fun T => (spread T).trans ?_,?_⟩
  · exact pow_le_pow_left₀ (by unfold unitCost; positivity)
      (scaled_price hk.le (by omega) pn up price) _
  intro i
  have r := out i
  refine ⟨r.packing,r.away,r.size,
    (Nat.cast_le.mpr r.links).trans (Nat.floor_le (by positivity)),?_⟩
  intro x
  constructor
  · rw [div_mul_eq_mul_div]
    exact low.trans (Nat.cast_le.mpr (r.lower x))
  · apply (Nat.cast_le.mpr (r.upper x)).trans
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left up (by positivity)

end
end Designs.Resolvable.Greedy
