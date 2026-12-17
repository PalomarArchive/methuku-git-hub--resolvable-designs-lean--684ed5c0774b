module

public import ResolvableDesigns.QuotaFinish

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t j v r : ℕ}

open Greedy
variable {D P R F : Family n k} {v : ℕ} {W X Y : Board n r} {C ν : ℝ}

/-- Two random records are sufficient for the count. They may depend on D.
The first is the partial matching and the second colours the remaining
blocks of D outside P and R. -/
def PartialStage (P R D : Family n k) (W X Y : Board n r) (C : ℝ) : Prop :=
  ∃ d : Draw (Record n k r), d.Spread (C/r) ∧
    ∀ i, ∃ e : Draw (Record n k r), e.Spread (C/r) ∧
      ∀ j, Ready D P (R ∪ P) W X Y (d.value i ∪ e.value j)

def BoardStage (t v : ℕ) (ν C : ℝ) (F R P : Family n k) : Prop :=
  Disjoint R P ∧ IsPacking t (R ∪ P) ∧ Disjoint (R ∪ P) F ∧
    (delta (t-1) (R ∪ P) : ℝ) ≤ ν*n ∧
    ∃ W X Y : Board n (classes n k t v), Flexible P W X Y ∧
      ∀ D, IsDesign t v D → R ∪ P ⊆ D → PartialStage P R D W X Y C

theorem BoardStage.prepared (s : BoardStage t v ν C F R P)
    (hk : t < k) (ht : 2 ≤ t) (hc : 0 < C) : Prepared t v ν (2*C) F (R ∪ P) := by
  obtain ⟨_,pack,dj,low,W,X,Y,f,ok⟩ := s
  refine ⟨pack,dj,low,?_⟩
  intro D h sub
  obtain ⟨draw,cost,fill⟩ := ok D h sub
  exact law_of_ready f (subset_union_right.trans sub) (by omega)
    (by rw [card_design h hk.le]; exact count_cells h hk.le (by omega))
    (point_design h hk.le (by omega)) hc.le draw cost fill

/-- The remaining construction, after supplying the reserve and before
the deterministic final correction. -/
def PrepareBoards : Prop :=
  ∀ k t v : ℕ, k > t → 2 ≤ t → 1 ≤ v →
    ∀ ν ε δ₀ : ℝ, 0 < ν → 0 < ε → 0 < δ₀ →
    ∃ δ C η : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ 0 < C ∧ 0 < η ∧ ∃ n₀ : ℕ,
      ∀ n ≥ n₀, k ∣ n → Admissible n k t v →
      ∀ F : Family n k, (delta 1 F : ℝ) ≤ η * (n : ℝ)^(k-1) →
      ∀ R : Family n k, Base t ν δ F R →
        ∃ p : Draw (Family n k), p.Spread (ε / (n : ℝ)^d k t) ∧
          ∀ i, BoardStage t v ν C F R (p.value i)

theorem proposition_of_boards (boards : PrepareBoards) : PropositionTwo := by
  apply proposition_after_reserve
  intro k t v hk ht hv ν ε δ₀ hn he hd
  obtain ⟨δ,C,η,a,b,c,d,n₀,ok⟩ := boards k t v hk ht hv ν ε δ₀ hn he hd
  refine ⟨δ,2*C,η,a,b,by positivity,d,n₀,?_⟩
  intro n h dvd adm F host R res
  obtain ⟨p,cost,stage⟩ := ok n h dvd adm F host R res
  exact ⟨p,cost,fun i => (stage i).prepared hk ht c⟩

end
end Designs.Resolvable
