module

public import ResolvableDesigns.DrawBind
public import ResolvableDesigns.ReserveLaw
public import ResolvableDesigns.Histories

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {n k t v : ℕ} {ν δ ε C : ℝ} {F : Family n k}

/-- The data made available to the subsequent array construction. -/
def Base (t : ℕ) (ν δ : ℝ) (F R : Family n k) : Prop :=
  IsPacking t R ∧ Disjoint R F ∧
  R.card = n * ⌊δ * (n : ℝ)^(t-1)⌋₊ ∧ (delta (t-1) R : ℝ) ≤ ν/3*n ∧
  ∀ x : Fin n, δ/2 * (n : ℝ)^(t-1) ≤ degree R {x} ∧
    (degree R {x} : ℝ) ≤ (auxCap k+1 : ℝ)*δ*(n : ℝ)^(t-1)

def Prepared (t v : ℕ) (ν C : ℝ) (F Q : Family n k) : Prop :=
  IsPacking t Q ∧ Disjoint Q F ∧ (delta (t-1) Q : ℝ) ≤ ν*n ∧
    ∀ D, IsDesign t v D → Q ⊆ D → ColourLaw (classes n k t v) C Q D

/-- The continuation can choose the reserve density after a fixed upper
bound. It must work for any reserve with the stated degree estimates. -/
def AfterReserve : Prop :=
  ∀ k t v : ℕ, k > t → 2 ≤ t → 1 ≤ v →
    ∀ ν ε δ₀ : ℝ, 0 < ν → 0 < ε → 0 < δ₀ →
    ∃ δ C η : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ 0 < C ∧ 0 < η ∧ ∃ n₀ : ℕ,
      ∀ n ≥ n₀, k ∣ n → Admissible n k t v →
      ∀ F : Family n k, (delta 1 F : ℝ) ≤ η * (n : ℝ)^(k-1) →
      ∀ R : Family n k, Base t ν δ F R →
        ∃ p : Draw (Family n k), p.Spread (ε / (n : ℝ)^d k t) ∧
          ∀ i, Prepared t v ν C F (R ∪ p.value i)

theorem preparation_after_reserve (cont : AfterReserve) : Preparation := by
  intro k t v hk ht hv ν ε hν he
  have ep : 0 < ε/4 := by positivity
  obtain ⟨η₁,δ₀,hη₁,hδ₀,res⟩ := reserve_law k t hk ht (ε/4) (ν/3) ep (by positivity)
  obtain ⟨δ,C,η₂,hd,small,hC,hη₂,n₂,build⟩ := cont k t v hk ht hv ν (ε/4) δ₀ hν ep hδ₀
  obtain ⟨n₁,seed⟩ := res δ hd small
  refine ⟨C,min η₁ η₂,hC,lt_min hη₁ hη₂,max n₁ n₂,?_⟩
  intro n hn dvd adm F host
  have h {a : ℝ} (ha : min η₁ η₂ ≤ a) :=
    host.trans (mul_le_mul_of_nonneg_right ha (by positivity))
  obtain ⟨p,spread,base⟩ := seed n (le_of_max_le_left hn) F (h (min_le_left _ _))
  choose e cost ok using fun i => build n (le_of_max_le_right hn) dvd adm F
    (h (min_le_right _ _)) (p.value i) (base i)
  let w := p.bind e (· ∪ ·)
  let q := ε/4 / (n : ℝ)^d k t
  have hq : 0 ≤ q := by unfold q; positivity
  have law : w.Spread (2*q) := Draw.Spread.join hq spread cost
  have eq : ε / (n : ℝ)^d k t = 2*(2*q) := by unfold q; ring
  rw [eq]
  refine Batches.output_law univ w.w w.value (fun i _ => w.pos i)
    (by rw [w.mass]; norm_num) (by positivity) law (Prepared t v ν C F) ?_
  rintro ⟨i,j⟩ _
  exact ok i j

theorem proposition_after_reserve (cont : AfterReserve) : PropositionTwo :=
  proposition_of_preparation (preparation_after_reserve cont)

end
end Designs.Resolvable.Greedy
