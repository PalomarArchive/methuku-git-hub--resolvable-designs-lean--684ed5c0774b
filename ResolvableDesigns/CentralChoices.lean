module

public import ResolvableDesigns.RequestLaw

@[expose] public section
namespace Designs.Resolvable.Requests
open Finset
open scoped Classical
noncomputable section

open Batches Greedy Exchange
variable {ι : Type} {n k t q m r h H d : ℕ} {x : Fin n} {y : Fin r}
  {s S : Finset ι} {u v : ι} {K : Board n r} {F G D : Family n k}
  {a κ δ ε γ : ℝ}
variable {R : ι → Request n r} {c : Key r} {b : Bin r} {f : ι → ℕ} {j : ℕ}
variable {hr : q ≤ r} {J : Bin r → Task n r q}
open ArrayPlan Filter Real
open scoped Topology
variable {τ : ℝ} {v : ℕ}
variable {C P A : Family n k} {X Y W Z B : Board n r}

/-- All central blocks and requests are fixed. Only the central colours
and the outcomes of the exchanges depend on the target J. -/
def Covers (C : Family n k) (S : Finset ι) (R : ι → Request n r)
    (K W X Y : Board n r) :=
  ∀ J : Board n r, (∀ i, J i ⊆ X i) → (∀ i, (J i).card = (Y i).card) →
  (∀ x, row J x = row Y x) →
  ∃ (B : Board n r) (e : ι → Bool), Exact C B ∧ Valid S R K e ∧
    (∀ y, Disjoint (B y) (result S R e y)) ∧ B ⊔ result S R e = W ⊔ J

structure Arrangement (C : Family n k) (X Y : Board n r) (t H d : ℕ) (γ : ℝ) : Prop where
  plan : ∃ (ι : Type) (S : Finset ι) (R : ι → Request n r) (K W : Board n r),
    Sparse S R K t H d γ ∧ (∀ y, X y ⊆ K y) ∧ (∀ y, W y ⊆ K y) ∧
    (∀ y, Disjoint (W y) (X y)) ∧ Covers C S R K W X Y

theorem Covers.join (g : Covers C S R K W X Y) (free : ∀ y, Disjoint (Z y) (K y))
    (play : ∀ e, Valid S R K e → Exact D (Z ⊔ result S R e))
    (dis : Disjoint C D) (sub : ∀ y, Y y ⊆ X y)
    (xs : ∀ y, X y ⊆ K y) (ws : ∀ y, W y ⊆ K y) (away : ∀ y, Disjoint (W y) (X y)) :
    Flexible (C ∪ D) (W ⊔ Z) X Y := by
  refine ⟨sub,fun y => disjoint_union_left.mpr ⟨away y,(free y).mono_right (xs y)⟩,?_⟩
  intro J s col rows
  obtain ⟨B,e,ok,v,sep,eq⟩ := g J s col rows
  have m (y) : B y ⊆ K y := by
    have p : B ≤ W ⊔ J := eq ▸ (show B ≤ B ⊔ result S R e from le_sup_left)
    exact (show B y ⊆ (W ⊔ J) y from p y).trans (union_subset (ws y) ((s y).trans (xs y)))
  have l (y) : Disjoint (B y) ((Z ⊔ result S R e) y) :=
    disjoint_union_right.mpr ⟨(free y).symm.mono_left (m y),sep y⟩
  have h := ok.combine (play e v) dis l
  rw [sup_left_comm,eq,sup_left_comm,← sup_assoc] at h
  exact h

end
end Designs.Resolvable.Requests
