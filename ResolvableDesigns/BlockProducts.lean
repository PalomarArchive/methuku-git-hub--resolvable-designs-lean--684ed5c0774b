module

public import ResolvableDesigns.BalancedLayers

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

def ByRows (K : V × U → V × W → ℤ) := ∀ x, Balanced (fun a y => K (x,a) y)

def ByCols (K : V × U → V × W → ℤ) := ∀ y, Balanced (fun x b => K x (y,b))

theorem regional (z : Balanced R) (s : Bounded 2 R) (support : OnGroups R w)
    (h : ∀ x y, collect R x y = 0) :
    ∃ L : V × U → V × W → ℤ, Bounded 2 L ∧ OnGroups L w ∧ ByRows L ∧
      ByCols (fun x y => R x y-L x y) := by
  choose B b l c p using fun x y => blend_zero (M := fun i j => R (x,i) (y,j))
    (c := 2) (fun i j => s _ _) (h x y)
  let L : V × U → V × W → ℤ := fun x y => B x.1 y.1 x.2 y.2
  refine ⟨L,fun x y => b _ _ _ _,fun x y e => p x y (support x y e),?_,?_⟩
  · intro x
    constructor
    · intro i
      rw [Fintype.sum_prod_type,sum_congr rfl (fun y _ => l x y i)]
      simpa only [Fintype.sum_prod_type] using z.1 (x,i)
    · rintro ⟨y,j⟩
      exact c x y j
  · intro y
    constructor
    · rintro ⟨x,i⟩
      rw [sum_sub_distrib]
      exact sub_eq_zero.mpr (l x y i).symm
    · intro j
      rw [sum_sub_distrib,z.2,Fintype.sum_prod_type]
      simp [L,c]

/-- The group layers leave two families of balanced full products.
A zero entry of the group support stays zero throughout. -/
theorem decompose (z : Balanced K) (a : Bounded 1 K) (h : OnGroups K w) :
    ∃ (P : U × W → V → V → ℤ) (L N : V × U → V × W → ℤ),
      (∀ i, Fits (P i) w) ∧ Bounded 2 L ∧ Bounded 4 N ∧
      OnGroups L w ∧ OnGroups N w ∧ ByRows L ∧ ByCols N ∧
      ∀ x y, K x y = place P x y + L x y + N x y := by
  obtain ⟨P,R,p,b,s,t,c,v⟩ := remainder z a h
  obtain ⟨L,e,u,j,k⟩ := regional b s t c
  refine ⟨P,L,fun x y => R x y-L x y,p,e,?_,u,?_,j,k,?_⟩
  · intro x y
    have := s x y
    have := e x y
    dsimp only;omega
  · intro x y w a b
    dsimp only
    rw [t x y w,u x y w,sub_zero]
  · intro x y
    have := v x y
    dsimp only;omega

end
end Designs.Resolvable.Routing
