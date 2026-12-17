module

public import ResolvableDesigns.SparseGraph
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing.Graph
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype E] [Fintype F]
  {D m : ℕ} {G : Graph V E} {f g : E → ℤ} {c : ℤ}

/-- One auxiliary vertex records the permitted rounding errors in
the divergences at all original vertices. -/
def cone (G : Graph V E) : Graph (Option V) (E ⊕ V) where
  start := Sum.elim (some ∘ G.start) some
  stop := Sum.elim (some ∘ G.stop) (fun _ => none)

theorem cone_at (G : Graph V E) (h : E ⊕ V → ℤ) (v : V) :
    G.cone.div h (some v) = G.div (fun i => h (.inl i)) v + h (.inr v) := by
  rw [div,Fintype.sum_sum_type]
  simp [cone,div,edge,unit,mul_ite,sum_ite_eq]

theorem cone_out (G : Graph V E) (h : E ⊕ V → ℤ) :
    G.cone.div h none = - ∑ v, h (.inr v) := by
  rw [div,Fintype.sum_sum_type]
  simp [cone,edge,unit,sum_neg_distrib]

theorem bisect (p : ∀ i, 0 ≤ f i) (a : ∀ v, -(2*c) ≤ G.div f v ∧ G.div f v ≤ 2*c) :
    ∃ g : E → ℤ, (∀ i, 0 ≤ g i ∧ g i ≤ f i) ∧
      (∀ v, -c ≤ G.div g v ∧ G.div g v ≤ c) ∧
      ∀ v, -c ≤ G.div (fun i => f i-g i) v ∧ G.div (fun i => f i-g i) v ≤ c := by
  let C := Sum.elim f (fun _ : V => c)
  let d := Sum.elim f (fun v => -G.div f v)
  have z (x : Option V) : G.cone.div d x = 2*(0:ℤ) := by
    cases x with
    | none => rw [cone_out];simp [d,sum_neg_distrib,total]
    | some v => rw [cone_at];simp [d]
  have w : ∀ i, -(2*C i) ≤ d i ∧ d i ≤ 2*C i := by
    intro i
    cases i with
    | inl i => change -(2*f i) ≤ f i ∧ f i ≤ 2*f i;have := p i;omega
    | inr v =>
      have l : -(2*c) ≤ G.div f v ∧ G.div f v ≤ 2*c := a v
      change -(2*c) ≤ -G.div f v ∧ -G.div f v ≤ 2*c
      omega
  obtain ⟨b,p,s,u⟩ := piece (b := fun _ => 0) (by decide : (0:ℤ)<2) w z
  have main := fun v => congrFun s (some v)
  refine ⟨fun i => b (.inl i),?_,?_,?_⟩
  · intro i
    have a := p (.inl i)
    have h := u (.inl i)
    simp only [C,d,Sum.elim_inl] at a h
    dsimp only
    omega
  · intro v
    have r : -c ≤ b (.inr v) ∧ b (.inr v) ≤ c := p (.inr v)
    have e := main v
    rw [cone_at] at e
    omega
  · intro v
    have r := u (.inr v)
    have e := main v
    rw [cone_at] at e
    rw [div_sub]
    simp only [C,d,Sum.elim_inr] at r
    omega

end
end Designs.Resolvable.Routing.Graph
