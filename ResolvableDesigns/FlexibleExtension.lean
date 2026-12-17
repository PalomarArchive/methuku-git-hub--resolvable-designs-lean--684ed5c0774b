module

public import ResolvableDesigns.RestDensity
public import ResolvableDesigns.DegreeTail

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Greedy Sampling Filter Patch
variable {n k t r v m u w : ℕ} {a p ρ β δ τ ξ : ℝ}
  {F R A : Family n k} {Y Z Q : Board n r} {x : Fin n} {i : Fin r} {T : Face n k}
open Fractional
variable {W X : Board n r} {D : Family n k} {η : ℝ}
open Colour Omissions Real
open scoped Topology
variable {g : ℕ} {ν ε θ C : ℝ}

/-- The output required from the rectangle and exchange construction.
No choices are allowed to depend on a completion of R ∪ D. -/
def Extended (t : ℕ) (ε : ℝ) (F R : Family n k) (X Y : Board n r) (D : Family n k) :=
  IsPacking t (R ∪ D) ∧ Disjoint R D ∧ Disjoint D F ∧
  (delta 1 D : ℝ) ≤ ε*(n:ℝ)^(t-1) ∧
  ∃ W, Flexible D W X Y ∧ ∀ i, ((W i).card:ℝ) ≤ ε*n

def ExtensionLaw (g n k t v : ℕ) (p θ ε : ℝ) :=
  k ∣ n → Admissible n k t v →
  ∀ F R : Family n k, IsPacking t R → Disjoint R F →
    (delta 1 R:ℝ) ≤ θ*(n:ℝ)^(t-1) → (delta 1 F:ℝ) ≤ θ*(n:ℝ)^(k-1) →
  ∀ X Y : Board n (classes n k t v), Grouped g p X → (∀ i, Y i ⊆ X i) →
  ∃ d : Draw (Family n k), d.Spread (ε/(n:ℝ)^(k-t)) ∧
    ∀ i, Extended t ε F R X Y (d.value i)

def Extension : Prop :=
  ∀ k t v : ℕ, k > t → 2 ≤ t → 1 ≤ v → ∀ ε : ℝ, 0 < ε →
    ∃ (g : ℕ) (p θ : ℝ), 0 < p ∧ 2*p < 1 ∧ 4*p ≤ ε ∧ Grid k g p ∧ 0 < θ ∧
      ∀ᶠ n : ℕ in atTop, ExtensionLaw g n k t v p θ ε

theorem ExtensionLaw.actual (law : ExtensionLaw g n k t v p θ ε) (hk : t ≤ k) (ht : 2 ≤ t)
    (dvd : k ∣ n) (adm : Admissible n k t v) (h : Regular t δ R) (base : Base t ν δ F R)
    (room : rowFactor k*δ ≤ θ) (host : (delta 1 F:ℝ) ≤ θ*(n:ℝ)^(k-1))
    {Y Z : Board n (classes n k t v)} (grp : Grouped g p (Y ⊔ Z))
    (he : 0 < ε) (small : 4*ε ≤ ν/2)
    (l : 4*(n:ℝ)^(t-1) ≤ exp (ν/2/4*n)) :
    ∃ d : Draw (Family n k), d.Spread (2*(ε/(n:ℝ)^(k-t))) ∧
      ∀ i, (delta (t-1) (R ∪ d.value i):ℝ) ≤ ν*n ∧
        Extended t ε F R (Y ⊔ Z) Y (d.value i) := by
  obtain ⟨b,s,ok⟩ := law dvd adm F R h.pack base.2.1
    (h.point.trans (mul_le_mul_of_nonneg_right room (by positivity))) host _ Y grp
    (fun _ => subset_union_left)
  obtain ⟨d,u,e⟩ := Batches.retain_degrees (by omega : 1 ≤ t) hk h.order he.le small s l
    (Extended t ε F R (Y ⊔ Z) Y) ok
  refine ⟨d,u,fun i => ⟨?_,(e i).2⟩⟩
  apply (Nat.cast_le.mpr (delta_union (t-1) R (d.value i))).trans
  rw [Nat.cast_add]
  linarith only [(e i).1,base.2.2.2.1,mul_le_mul_of_nonneg_right
    (show 0 ≤ ν by linarith only [he,small]) (Nat.cast_nonneg (α := ℝ) n)]

end
end Designs.Resolvable.ArrayPlan
