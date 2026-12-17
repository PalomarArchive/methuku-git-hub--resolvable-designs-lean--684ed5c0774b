module

public import ResolvableDesigns.NearFlow
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype E] [Fintype F]
  {D m : ℕ} {G : Graph V E} {f g : E → ℤ} {c : ℤ}
variable {x y : V} {p q h : E → ℤ} {z : V → ℤ} {u : E ⊕ E ⊕ V → ℤ}

theorem Graph.Low.double (l : G.Low m) : (layers G).Low (m+1) := by
  rintro ⟨b,x⟩
  let h : E → E ⊕ E ⊕ V := fun i => if b then .inr (.inl i) else .inl i
  have sub : (layers G).atVertex (b,x) ⊆
      insert (.inr (.inr x)) ((G.atVertex x).image h) := by
    rintro (i|i|y) v
    · cases b <;> simp [Graph.mem_vertex,layers] at v
      exact mem_insert_of_mem (mem_image.mpr ⟨i,Graph.mem_vertex.mpr v,rfl⟩)
    · cases b <;> simp [Graph.mem_vertex,layers] at v
      exact mem_insert_of_mem (mem_image.mpr ⟨i,Graph.mem_vertex.mpr v,rfl⟩)
    · have e : y = x := by cases b <;> simpa [Graph.mem_vertex,layers] using v
      subst y
      exact mem_insert_self _ _
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (l x)) _))

theorem separate (a : ∀ i, |f i| ≤ c) (b : ∀ i, |g i| ≤ c)
    (net : ∀ v, (layers G).div (stack f g z) v = 0) :
    ∃ p q h : E → ℤ, (∀ i, |p i| ≤ c) ∧ (∀ i, |q i| ≤ c) ∧
      (∀ i, |h i| ≤ 2*c) ∧ (∀ v, G.div p v = 0) ∧ (∀ v, G.div q v = 0) ∧
      (∀ i, p i + h i = f i) ∧ (∀ i, q i - h i = g i) ∧
      ∀ x, -G.div h x = z x := by
  have size (i) : -(2*c) ≤ f i+g i ∧ f i+g i ≤ 2*c := by
    have u := abs_le.mp (a i)
    have v := abs_le.mp (b i)
    omega
  have e (x) : G.div (fun i => f i + g i) x = 2*(0:ℤ) := by
    have r := net (false,x)
    have s := net (true,x)
    rw [lower] at r
    rw [upper] at s
    rw [Graph.div_add];omega
  obtain ⟨p,l,w,d⟩ := Graph.piece (C := fun _ => c) (b := fun _ => 0)
    (by decide : (0:ℤ)<2) size e
  refine ⟨p,fun i => f i+g i-p i,fun i => f i-p i,fun i => abs_le.mpr (l i),?_,?_,
    fun x => congrFun w x,?_,fun i => by dsimp only;omega,fun i => by dsimp only;omega,?_⟩
  · intro i
    exact abs_le.mpr (by simpa using d i)
  · intro i
    have := abs_le.mp (a i)
    have := l i
    dsimp only
    apply abs_le.mpr;omega
  · intro x
    rw [Graph.div_sub,w,e];simp
  · intro x
    have r := net (false,x)
    rw [lower] at r
    rw [Graph.div_sub,w,sub_zero]
    omega

end
end Designs.Resolvable.Routing
