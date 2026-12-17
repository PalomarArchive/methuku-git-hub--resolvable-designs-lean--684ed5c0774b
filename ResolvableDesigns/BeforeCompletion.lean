module

public import ResolvableDesigns.AlmostColour
public import ResolvableDesigns.Arrays

@[expose] public section
namespace Designs.Resolvable.Colour
open Finset Designs.Resolvable.Patch Designs.Resolvable.Greedy
open Designs.Resolvable.Fractional Designs.Resolvable.Nibble
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k} {P R : Family n k}
  {p : Weights n k r} {G : Record n k r} {j : Fin r}
  {ξ δ C ν : ℝ} {host : Family n k}

/-- Everything in this predicate is chosen and tested before any
completion D is given. -/
def Built (t v : ℕ) (ν C ξ : ℝ) (host R P : Family n k) :=
  IsPacking t (R ∪ P) ∧ Disjoint (R ∪ P) host ∧
    (delta (t-1) (R ∪ P) : ℝ) ≤ ν*n ∧
    ∃ (W X Y B F : Board n (classes n k t v)) (l : ℕ) (δ : ℝ),
      Flexible P W X Y ∧ Layout W X Y B F ∧ LargeBoard P R B δ ∧
      Provision Y F R ⌊ξ*classes n k t v⌋₊ ⌊ξ*n⌋₊ l ∧
      (l : ℝ)⁻¹ ≤ C / classes n k t v

def Construction : Prop :=
  ∀ k t v : ℕ, k > t → 2 ≤ t → 1 ≤ v →
    ∀ ν ε δ₀ : ℝ, 0 < ν → 0 < ε → 0 < δ₀ →
    ∃ δ C η ξ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ 0 < C ∧ 0 < η ∧ 0 < ξ ∧ ξ ≤ 1 ∧ ∃ n₀ : ℕ,
      ∀ n ≥ n₀, k ∣ n → Admissible n k t v →
      ∀ F : Family n k, (delta 1 F : ℝ) ≤ η * (n : ℝ)^(k-1) →
      ∀ R : Family n k, Base t ν δ F R →
        ∃ p : Draw (Family n k), p.Spread (ε / (n : ℝ)^d k t) ∧
          ∀ i, Built t v ν C ξ F R (p.value i)

/-- Once the arrays and exchanges have been supplied, the completion
can be arbitrary. -/
theorem arrays_of_construction (step : Construction) : Arrays := by
  intro k t v hk ht hv ν ε δ₀ hn he hd
  obtain ⟨δ,C,η,ξ,a,b,c,d,e,f,n₀,ok⟩ := step k t v hk ht hv ν ε δ₀ hn he hd
  obtain ⟨K,pos,m,col⟩ := almost_colour k t v hk.le ht ξ e f
  refine ⟨δ,C+K,η,a,b,by positivity,d,max n₀ m,?_⟩
  intro n h dvd adm F host R res
  obtain ⟨p,cost,built⟩ := ok n (le_of_max_le_left h) dvd adm F host R res
  refine ⟨p,cost,?_⟩
  intro i
  obtain ⟨pack,away,low,W,X,Y,B,G,l,ρ,flex,layout,prep,supply,price⟩ := built i
  refine ⟨prep.dis,pack,away,low,W,X,Y,B,G,_,_,_,flex,layout,prep.bal,supply,
    price.trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)),?_⟩
  intro D hd sub
  exact weaken (col n (le_of_max_le_right h) _ _ _ _ prep D hd sub) pos.le (by linarith)

theorem proposition_of_construction (step : Construction) : PropositionTwo :=
  proposition_of_arrays (arrays_of_construction step)

end
end Designs.Resolvable.Colour
