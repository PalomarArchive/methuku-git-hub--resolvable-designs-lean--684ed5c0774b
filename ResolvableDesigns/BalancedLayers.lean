module

public import ResolvableDesigns.CollectBlocks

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

theorem group_split (z : Balanced K) (a : Bounded 1 K) (h : OnGroups K w) :
    ∃ P : U × W → V → V → ℤ, (∀ i, Fits (P i) w) ∧
      Bounded 1 (place P) ∧ OnGroups (place P) w ∧
      collect (place P) = collect K := by
  let C := fun x y => if w (x,y) = 1 then (1:ℤ) else 0
  have size (x y) : -((Fintype.card (U × W):ℤ)*C x y) ≤ collect K x y ∧
      collect K x y ≤ (Fintype.card (U × W):ℤ)*C x y := by
    by_cases u : w (x,y) = 1
    · simpa [C,u] using collect_le a x y
    · simp [C,u,collect,h x y u]
  obtain ⟨P,p,b,s⟩ := z.collect.split (U × W) size
  have t (i x y) : -1 ≤ P i x y ∧ P i x y ≤ 1 := by
    have e := b i x y
    unfold C at e
    split at e <;> omega
  have q (i x y) (e : w (x,y) ≠ 1) : P i x y = 0 := by
    have u := b i x y
    simp [C,e] at u
    omega
  refine ⟨P,fun i => ⟨p i,t i,?_⟩,fun x y => t _ _ _,fun x y e _ _ => q _ x y e,?_⟩
  · intro x y
    by_cases e : w (x,y) = 1
    · rw [e,mul_one]
    · rw [q _ _ _ e,zero_mul]
  · funext x y
    exact (collect_place _ x y).trans (s x y)

theorem Balanced.sub (a : Balanced K) (b : Balanced L) :
    Balanced (fun x y => K x y - L x y) := by
  constructor
  · intro x;rw [sum_sub_distrib,a.1,b.1,sub_zero]
  · intro y;rw [sum_sub_distrib,a.2,b.2,sub_zero]

theorem remainder (z : Balanced K) (a : Bounded 1 K) (h : OnGroups K w) :
    ∃ (P : U × W → V → V → ℤ) (R : V × U → V × W → ℤ),
      (∀ i, Fits (P i) w) ∧ Balanced R ∧ Bounded 2 R ∧ OnGroups R w ∧
      (∀ x y, collect R x y = 0) ∧ ∀ x y, K x y = place P x y + R x y := by
  obtain ⟨P,p,u,s,v⟩ := group_split z a h
  refine ⟨P,fun x y => K x y-place P x y,p,z.sub (place_balanced (fun i => (p i).1)),
    ?_,?_,?_,fun _ _ => by dsimp only;omega⟩
  · intro x y
    have := a x y
    have := u x y
    dsimp only;omega
  · intro x y e c d
    simp only [h x y e,s x y e,sub_zero]
  · intro x y
    simp only [collect,sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun (congrFun v.symm x) y)

end
end Designs.Resolvable.Routing
