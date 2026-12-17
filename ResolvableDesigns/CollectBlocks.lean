module

public import ResolvableDesigns.BlockBalance

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype E] [Fintype F]
  {M A : U → V → ℤ} {c : ℤ} {C : U → V → ℤ}
variable {W Z : Type} [Fintype W] [Fintype Z]
variable {K L R : (V × U) → (V × W) → ℤ} {w : V × V → ℤ}
  {P : U × W → V → V → ℤ}

def collect (K : V × U → V × W → ℤ) (x y : V) :=
  ∑ a, ∑ b, K (x,a) (y,b)

def place (P : U × W → V → V → ℤ) (u : V × U) (v : V × W) :=
  P (u.2,v.2) u.1 v.1

def OnGroups (K : V × U → V × W → ℤ) (w : V × V → ℤ) :=
  ∀ x y, w (x,y) ≠ 1 → ∀ a b, K (x,a) (y,b) = 0

theorem Balanced.collect (b : Balanced K) : Balanced (Routing.collect K) := by
  constructor
  · intro x
    unfold Routing.collect
    rw [sum_comm]
    exact sum_eq_zero fun a _ => by simpa only [Fintype.sum_prod_type] using b.1 (x,a)
  · intro y
    unfold Routing.collect
    rw [← Fintype.sum_prod_type (f := fun x : V × U => ∑ b, K x (y,b)),sum_comm]
    exact sum_eq_zero fun a _ => b.2 (y,a)

theorem place_balanced (b : ∀ i, Balanced (P i)) : Balanced (place P) := by
  constructor
  · rintro ⟨x,a⟩
    rw [Fintype.sum_prod_type,sum_comm]
    exact sum_eq_zero fun b' _ => (b (a,b')).1 x
  · rintro ⟨y,b'⟩
    rw [Fintype.sum_prod_type,sum_comm]
    exact sum_eq_zero fun a _ => (b (a,b')).2 y

omit [Fintype V] in
theorem collect_place (P : U × W → V → V → ℤ) (x y : V) :
    collect (place P) x y = ∑ i, P i x y := by
  rw [Fintype.sum_prod_type];rfl

omit [Fintype V] in
theorem collect_le (a : Bounded 1 K) (x y : V) :
    -(Fintype.card (U × W):ℤ) ≤ collect K x y ∧ collect K x y ≤ Fintype.card (U × W) := by
  let f := fun i : U × W => K (x,i.1) (y,i.2)
  have e : collect K x y = ∑ i, f i := by rw [Fintype.sum_prod_type];rfl
  rw [e]
  have p (i : U × W) (_ : i ∈ univ) : |f i| ≤ 1 := abs_le.mpr (a _ _)
  exact abs_le.mp ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum p).trans_eq (by simp)))

end
end Designs.Resolvable.Routing
