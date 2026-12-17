module

public import ResolvableDesigns.CentralChoices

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
variable {η θ p : ℝ} {g : ℕ}

structure Central (X Y : Board n r) (F P C : Family n k) (t H d : ℕ) (γ : ℝ) : Prop where
  pack : IsPacking t (P ∪ C)
  prev : Disjoint P C
  safe : Disjoint C F
  degree : (delta 1 C:ℝ) ≤ γ*(n:ℝ)^(t-1)
  choices : Arrangement C X Y t H d γ

def CentralLaw (g n k t v H d : ℕ) (p θ γ : ℝ) :=
  k ∣ n → Admissible n k t v →
  ∀ F P : Family n k, IsPacking t P → Disjoint P F →
    (delta 1 P:ℝ) ≤ θ*(n:ℝ)^(t-1) → (delta 1 F:ℝ) ≤ θ*(n:ℝ)^(k-1) →
  ∀ X Y : Board n (classes n k t v), Grouped g p X → (∀ i, Y i ⊆ X i) →
  ∃ b : Draw (Family n k), b.Spread (γ/(n:ℝ)^(k-t)) ∧
    ∀ i, Central X Y F P (b.value i) t H d γ

def CentralConstruction : Prop :=
  ∀ k t v : ℕ, k > t → 2 ≤ t → 1 ≤ v → ∀ γ : ℝ, 0 < γ →
    ∃ (g H d : ℕ) (p θ : ℝ), 0 < p ∧ 2*p < 1 ∧ 4*p ≤ γ ∧ Grid k g p ∧ 0 < θ ∧
      ∀ᶠ n : ℕ in atTop, CentralLaw g n k t v H d p θ γ

theorem Sparse.increase (h : Sparse S R K t H d γ) (l : γ ≤ η) :
    Sparse S R K t H d η :=
  ⟨h.mult,h.partners,fun y => (h.colours y).trans
    (mul_le_mul_of_nonneg_right l (by positivity)),
    fun x => (h.points x).trans (mul_le_mul_of_nonneg_right l (by positivity)),
    fun y => (h.locked y).trans (mul_le_mul_of_nonneg_right l (by positivity))⟩

theorem union_cap (p : (delta 1 P:ℝ) ≤ γ*(n:ℝ)^(t-1))
    (c : (delta 1 C:ℝ) ≤ η*(n:ℝ)^(t-1)) (z : γ+η ≤ ε) :
    (delta 1 (P ∪ C):ℝ) ≤ ε*(n:ℝ)^(t-1) := by
  apply (Nat.cast_le.mpr (delta_union 1 _ _)).trans
  rw [Nat.cast_add]
  linarith only [p,c,mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ (n:ℝ)^(t-1))]

theorem Central.extend (c : Central X Y F P C t H d γ)
    (z : Answered S R K (P ∪ C) F t η D)
    (sub : ∀ y, Y y ⊆ X y) (xs : ∀ y, X y ⊆ K y) (ws : ∀ y, W y ⊆ K y)
    (away : ∀ y, Disjoint (W y) (X y)) (cover : Covers C S R K W X Y)
    (small : ∀ y, ((K y).card:ℝ) ≤ γ*n) (price : γ+η ≤ ε) :
    Extended t ε F P X Y (C ∪ D) := by
  obtain ⟨Z,free,b,play⟩ := z.play
  obtain ⟨pd,cd⟩ := disjoint_union_left.mp z.prev
  refine ⟨by rw [← union_assoc];exact z.pack,disjoint_union_right.mpr ⟨c.prev,pd⟩,
    disjoint_union_left.mpr ⟨c.safe,z.safe⟩,union_cap c.degree z.degree price,W ⊔ Z,
    cover.join free play cd sub xs ws away,?_⟩
  intro y
  rw [Pi.sup_apply,sup_eq_union]
  apply (Nat.cast_le.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]
  have t := (Nat.cast_le.mpr (card_le_card (ws y))).trans (small y)
  linarith only [t,b y,mul_le_mul_of_nonneg_right price (Nat.cast_nonneg (α := ℝ) n)]

end
end Designs.Resolvable.Requests
