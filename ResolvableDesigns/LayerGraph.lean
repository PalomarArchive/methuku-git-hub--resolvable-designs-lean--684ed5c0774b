module

public import ResolvableDesigns.SplitTraffic
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype E] [Fintype F]
  {D m : ℕ} {G : Graph V E} {f g : E → ℤ} {c : ℤ}
variable {A B : I → V} {w u : I → ℤ} {d : ℤ}
variable {a b : I → Bool × V}

def layers (G : Graph V E) : Graph (Bool × V) (E ⊕ E ⊕ V) where
  start := Sum.elim (fun i => (false,G.start i))
    (Sum.elim (fun i => (true,G.start i)) (fun x => (false,x)))
  stop := Sum.elim (fun i => (false,G.stop i))
    (Sum.elim (fun i => (true,G.stop i)) (fun x => (true,x)))

def stack (f g : E → ℤ) (h : V → ℤ) : E ⊕ E ⊕ V → ℤ :=
  Sum.elim f (Sum.elim g h)

theorem lower (G : Graph V E) (f g : E → ℤ) (h : V → ℤ) (x : V) :
    (layers G).div (stack f g h) (false,x) = G.div f x + h x := by
  rw [Graph.div,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [layers,stack,Graph.div,Graph.edge,unit,mul_ite,sum_ite_eq]

theorem upper (G : Graph V E) (f g : E → ℤ) (h : V → ℤ) (x : V) :
    (layers G).div (stack f g h) (true,x) = G.div g x - h x := by
  rw [Graph.div,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [layers,stack,Graph.div,Graph.edge,unit,mul_ite,sum_ite_eq,sub_eq_add_neg,sum_neg_distrib]

theorem magnitude (f g : E → ℤ) (h : V → ℤ) :
    ∑ i, |stack f g h i| = (∑ i, |f i|) + (∑ i, |g i|) + ∑ x, |h x| := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,add_assoc];rfl

omit [Fintype V] in
theorem project_sum (a : I → Bool × V) (w : I → ℤ) (x : V) :
    load (Prod.snd ∘ a) w x = load a w (false,x) + load a w (true,x) := by
  unfold load
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases e : a i with
  | mk b z =>
    cases b <;> simp [e,unit]

omit [Fintype V] in
theorem Traffic.project (t : Traffic a b w d) :
    Traffic (Prod.snd ∘ a) (Prod.snd ∘ b) w (2*d) := by
  refine ⟨t.1,?_,?_⟩
  · intro x
    rw [project_sum,two_mul]
    exact add_le_add (t.2.1 _) (t.2.1 _)
  · intro x
    rw [project_sum,two_mul]
    exact add_le_add (t.2.2 _) (t.2.2 _)

end
end Designs.Resolvable.Routing
