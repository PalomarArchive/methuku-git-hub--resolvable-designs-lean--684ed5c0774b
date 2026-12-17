module

public import ResolvableDesigns.Provision

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u v a d s l : ℕ}
  {B W X F : Board n r} {D P : Family n k} {f : Colouring n k r}
  {z w : ℕ} {C : ℝ}

/-- The output required of the partial matching in Section 11. -/
def Near (D P R : Family n k) (B : Board n r) (z w : ℕ) (C : ℝ) :=
  ∃ p : Draw (Record n k r), p.Spread (C/r) ∧
    ∀ i, ∃ E H f, Initial D P R E B H f ∧
      (∀ x, row H x ≤ z) ∧ (∀ j, (H j).card ≤ w) ∧
      tickets (D \ (R ∪ P)) f = p.value i

theorem stage_of_near (flex : Flexible P W X Y) (layout : Layout W X Y B F)
    (pd : P ⊆ D) (dvd : k ∣ n)
    (reg : ∀ x : Fin n, degree D {x} = r)
    (bal : ∀ x, row B x + degree P {x} + degree R {x} = r)
    (p : Provision Y F R z w l) (cost : (l : ℝ)⁻¹ ≤ C / r)
    (h : Near D P R B z w C) :
    PartialStage P R D W X Y C := by
  obtain ⟨draw,cnt,partialMatch⟩ := h
  refine ⟨draw,cnt,?_⟩
  intro i
  obtain ⟨E,H,f,init,rs,cs,eq⟩ := partialMatch i
  obtain ⟨b,c,u,v,a,s,d,supply,enough,stable⟩ :=
    p.supports init layout reg pd bal rs cs
  obtain ⟨e,bound,ready⟩ := init.fill supply layout flex dvd enough stable
  rw [← eq]
  exact ⟨e,fun T => (bound T).trans (pow_le_pow_left₀ (by positivity) cost _),ready⟩

/-- All data except the partial matching have to be chosen before
observing the completion. -/
def PreparedArray (t v : ℕ) (ν C : ℝ) (host R P : Family n k) :=
  Disjoint R P ∧ IsPacking t (R ∪ P) ∧ Disjoint (R ∪ P) host ∧
    (delta (t-1) (R ∪ P) : ℝ) ≤ ν*n ∧
    ∃ (W X Y B F : Board n (classes n k t v)) (z w l : ℕ),
      Flexible P W X Y ∧ Layout W X Y B F ∧
      (∀ x, row B x + degree P {x} + degree R {x} = classes n k t v) ∧
      Provision Y F R z w l ∧ (l : ℝ)⁻¹ ≤ C / classes n k t v ∧
      ∀ D, IsDesign t v D → R ∪ P ⊆ D → Near D P R B z w C

theorem PreparedArray.stage {t v : ℕ} {host : Family n k} {ν : ℝ}
    (p : PreparedArray t v ν C host R P) (hk : t < k) (ht : 2 ≤ t) (dvd : k ∣ n) :
    BoardStage t v ν C host R P := by
  obtain ⟨dj,pack,away,low,W,X,Y,B,F,z,w,l,flex,layout,bal,supply,cost,h⟩ := p
  refine ⟨dj,pack,away,low,W,X,Y,flex,?_⟩
  intro D hd sub
  exact stage_of_near flex layout (subset_union_right.trans sub) dvd
    (point_design hd hk.le (by omega)) bal supply cost (h D hd sub)

end
end Designs.Resolvable.Patch
