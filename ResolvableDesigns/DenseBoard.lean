module

public import ResolvableDesigns.CellLoss
public import ResolvableDesigns.SmallPacking

@[expose] public section
namespace Designs.Resolvable.Fractional
open Finset Designs.Resolvable.Patch
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k}
  {δ m c : ℝ} {P R : Family n k}

/-- Numerical conditions on the array and on the sizes of the prepared
families. They are independent of how those families are completed. -/
structure LargeBoard (P R : Family n k) (B : Board n r) (δ : ℝ) : Prop where
  pos : 0 < (r : ℝ)
  big : 2*k ≤ n
  small : 0 ≤ δ
  tiny : 384 * (k : ℝ)^2 * δ ≤ 1
  dis : Disjoint R P
  bal : ∀ x, row B x + degree P {x} + degree R {x} = r
  rows : ∀ x, (1-δ)*r ≤ (row B x : ℝ)
  cols : ∀ i, (1-δ)*n ≤ ((B i).card : ℝ)

theorem pair_control (hd : IsDesign t v D) (hk : t ≤ k) (ht : 2 ≤ t) (hn : 2*k ≤ n) :
    2*(pairDegree n k t v : ℝ) ≤ classes n k t v ∧
    (n : ℝ)*pairDegree n k t v ≤ 2*k*classes n k t v := by
  have h := pair_identity hd hk ht ⟨0,by omega⟩
  have g : (2 : ℝ)*k ≤ n := by exact_mod_cast hn
  have h₀ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have v₁ := Nat.cast_nonneg (α := ℝ) (classes n k t v)
  have v₂ := Nat.cast_nonneg (α := ℝ) (pairDegree n k t v)
  constructor
  · apply le_of_mul_le_mul_right _ (by linarith : (0 : ℝ) < n-1)
    linarith [mul_le_mul_of_nonneg_right g v₁]
  · linarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ n by linarith) v₂]

theorem LargeBoard.dense {B : Board n (classes n k t v)}
    (a : LargeBoard P R B δ) (hd : IsDesign t v D) (hk : t ≤ k) (ht : 2 ≤ t)
    (sub : R ∪ P ⊆ D) : Dense D (D \ (R ∪ P)) B (pairDegree n k t v) (3*k*δ) := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have p := a.small
  obtain ⟨half,codeg⟩ := pair_control hd hk ht a.big
  have eq (x : Fin n) : degree (D \ (R ∪ P)) {x} = row B x := by
    have e := degree_union (D := D \ (R ∪ P)) (G := R ∪ P) sdiff_disjoint {x}
    rw [sdiff_union_of_subset sub,degree_union a.dis,point_design hd hk (by omega)] at e
    have b := a.bal x
    omega
  refine ⟨a.pos,by omega,by positivity,?_,sdiff_subset,point_design hd hk (by omega),
    fun _ _ ne => design_pair hd hk ht ne,half,eq,?_,?_⟩
  · linarith [a.tiny]
  · intro T _
    apply le_trans _ (palette_bound a.rows T)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith [show 0 ≤ (k : ℝ)*δ by positivity]
  · intro i x mem
    refine cell_bound sdiff_subset (fun _ ne => design_pair hd hk ht ne)
      mem p (a.cols i) codeg ?_ hk'
    rw [eq]
    exact a.rows x

/-- The fractional weighting in Section 11, uniform over all the
completions of the same pair of prepared families. -/
theorem LargeBoard.weights {B : Board n (classes n k t v)}
    (a : LargeBoard P R B δ) (hk : t ≤ k) (ht : 2 ≤ t) :
    ∀ D, IsDesign t v D → R ∪ P ⊆ D →
    ∃ p, UnitWeights (D \ (R ∪ P)) B p ∧
      ∀ T ∈ D \ (R ∪ P), ∀ i, |p T i * classes n k t v - 1| ≤ 102*k^2*δ := by
  intro D hd sub
  obtain ⟨p,weights,b⟩ := (a.dense hd hk ht sub).weights
  refine ⟨p,weights,fun T hT i => (b T hT i).trans_eq ?_⟩
  ring

end
end Designs.Resolvable.Fractional
