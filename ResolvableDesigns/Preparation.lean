module

public import ResolvableDesigns.ResolutionBound
public import ResolvableDesigns.Proposition

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t j v r : ℕ}

/-- The part of the conditional colour distribution used for counting.
We need only a bound on its atoms, and may exclude the entire packing. -/
def ColourLaw (r : ℕ) (C : ℝ) (Q D : Family n k) : Prop :=
  ∃ A : Finset (Fin r → Family n k), ∃ w : (Fin r → Family n k) → ℝ,
    (∀ c ∈ A, Named D c) ∧ (∀ c ∈ A, 0 ≤ w c) ∧
    (∑ c ∈ A, w c = 1) ∧ ∀ c ∈ A, w c ≤ (C / r)^(D \ Q).card

/-- Uniformly in Q and in every completion D, the atom bound implies
the manuscript's count for unlabelled resolutions. -/
theorem count_completions {γ C : ℝ} (ht : 2 ≤ t) (hk : t ≤ k) (hv : 1 ≤ v)
    (hg : 0 < γ) (hC : 0 < C) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Q D : Family n k, IsDesign t v D → Q ⊆ D →
      (delta (t-1) Q : ℝ) ≤ (γ/3) / (2*k) * n →
      ColourLaw (classes n k t v) C Q D →
      (classes n k t v : ℝ) ^ ((1-γ) * blocks n k t v : ℝ) ≤ (resolutionCount D : ℝ) := by
  obtain ⟨c,hc⟩ := exists_nat_gt (C ^ ((γ/3)⁻¹))
  obtain ⟨m,hm⟩ := exists_nat_gt ((k : ℝ) / (γ/3))
  refine ⟨2*t + (c * (k-1).choose (t-1) + t) + m, ?_⟩
  intro n hn Q D h sub small law
  have lower := classes_large c ht hk hv (n := n) (by omega)
  have hcr := hc.le.trans (Nat.cast_le.mpr lower)
  have cp : 0 < c := Nat.cast_pos.mp ((by positivity : (0 : ℝ) < C ^ ((γ/3)⁻¹)).trans hc)
  have hr : (1 : ℝ) ≤ classes n k t v := by exact_mod_cast cp.trans_le lower
  have hc' := (Real.rpow_inv_le_iff_of_pos hC.le (Nat.cast_nonneg _) (by positivity)).mp hcr
  have name := name_budget h (by omega) hk (show 0 < γ / 3 by positivity)
    (hm.le.trans (Nat.cast_le.mpr (by omega : m ≤ n)))
  have bound := small_packing h (by omega) hk (by omega) (by positivity) small
  obtain ⟨A,w,ok,_,mass,atom⟩ := law
  have total := named_count ok mass atom (by positivity)
  apply remove_names (Nat.cast_nonneg _) hC.le hr hc' name _ _ hg total
  · have s := Nat.cast_add (R := ℝ) (D \ Q).card Q.card
    rw [card_sdiff_add_card_eq_card sub,card_design h hk] at s
    linarith
  · exact (card_le_card sdiff_subset).trans_eq (card_design h hk)

/-- A sufficient form of the preparation in Sections 3–13, including
the arbitrarily small coefficient for the uncoloured packing. -/
def Preparation : Prop :=
  ∀ k t v : ℕ, k > t → 2 ≤ t → 1 ≤ v →
    ∀ ν ε : ℝ, 0 < ν → 0 < ε →
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, k ∣ n → Admissible n k t v →
      ∀ F : Family n k, (delta 1 F : ℝ) ≤ η * (n : ℝ)^(k-1) →
        ∃ S : Finset (Family n k), ∃ w : S → ℝ,
          (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
          (∀ T : Family n k, (∑ i : S with T ⊆ i.val, w i) ≤
            (ε / (n : ℝ)^d k t)^T.card) ∧
          ∀ i : S, IsPacking t i.val ∧ Disjoint i.val F ∧
            (delta (t-1) i.val : ℝ) ≤ ν * n ∧
            ∀ D, IsDesign t v D → i.val ⊆ D → ColourLaw (classes n k t v) C i.val D

theorem proposition_of_preparation (prep : Preparation) : PropositionTwo := by
  intro k t v hk ht hv ν ε γ hn he hg _
  have kp : 0 < k := by omega
  obtain ⟨C,η,hC,hη,n₀,p⟩ :=
    prep k t v hk ht hv (min ν ((γ/3)/(2*k))) ε (by positivity) he
  obtain ⟨m,q⟩ := count_completions ht hk.le hv hg hC
  refine ⟨η,hη,max n₀ m,?_⟩
  intro n h dvd adm F hF
  obtain ⟨S,w,pos,mass,spread,ok⟩ := p n (le_of_max_le_left h) dvd adm F hF
  refine ⟨S,w,pos,mass,spread,?_⟩
  intro i
  obtain ⟨pack,dj,small,law⟩ := ok i
  have s := fun {a : ℝ} (ha : min ν ((γ/3)/(2*k)) ≤ a) =>
    small.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
  exact ⟨pack,dj,s (min_le_left _ _),fun D hd sub =>
    q n (le_of_max_le_right h) _ D hd sub (s (min_le_right _ _)) (law D hd sub)⟩

end
end Designs.Resolvable
