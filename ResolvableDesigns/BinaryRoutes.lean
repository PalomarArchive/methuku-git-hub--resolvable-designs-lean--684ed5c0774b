module

public import ResolvableDesigns.SymbolicPlan

@[expose] public section
namespace Designs.Resolvable.Network
open Finset
open scoped Classical
noncomputable section

open Routing Rectangles
variable {V E Ω : Type} [Fintype V] [Fintype E] {G : Graph V E}
  {s : Ω → V → Bool} {f : E → ℤ}

/-- A binary input needs one matching edge exactly when it is off. -/
def need (b : Bool) : ℤ := if b then 0 else 1

def Fixed (s : Ω → V → Bool) :=
  ∀ ω θ, ∑ v, need (s ω v) = ∑ v, need (s θ v)

theorem Fixed.reroute (h : Fixed s) (g : G.Expands) (θ ω : Ω) :
    ∃ f, (∀ i, -1 ≤ f i ∧ f i ≤ 1) ∧
      G.div f = fun v => need (s θ v) - need (s ω v) := by
  apply g.route (by decide)
  · rw [sum_sub_distrib,h θ ω,sub_self]
  · intro x
    unfold need; split_ifs <;> decide

/-- Each edge has two tickets. In the reference allocation one goes
to each endpoint. Moving one ticket implements a signed unit flow. -/
abbrev Ticket (V E : Type) := V ⊕ (E × Bool)

def available (s : V → Bool) : Ticket V E → Prop
  | .inl v => s v = false
  | .inr _ => True

def assign (G : Graph V E) (f : E → ℤ) : Ticket V E → V
  | .inl v => v
  | .inr (i,false) => if f i < 0 then G.stop i else G.start i
  | .inr (i,true) => if 0 < f i then G.start i else G.stop i

omit [Fintype V] [Fintype E] in
theorem pair_net (G : Graph V E) (i : E) (x) (h : -1 ≤ f i ∧ f i ≤ 1) :
    (∑ b : Bool, unit (assign G f (.inr (i,b))) x) =
      unit (G.start i) x + unit (G.stop i) x + f i * G.edge i x := by
  simp only [Fintype.sum_bool,assign,Graph.edge]
  rcases (show f i = -1 ∨ f i = 0 ∨ f i = 1 by omega) with h|h|h <;> rw [h] <;> norm_num <;> omega

def atPoint (G : Graph V E) (s : V → Bool) (f : E → ℤ) (x : V) :=
  univ.filter fun t => available s t ∧ assign G f t = x

def base (G : Graph V E) (x : V) :=
  ∑ i, (unit (G.start i) x + unit (G.stop i) x)

theorem count (G : Graph V E) (s : V → Bool) (a : ∀ i, -1 ≤ f i ∧ f i ≤ 1) (x) :
    ((atPoint G s f x).card:ℤ) = need (s x) + (base G x + G.div f x) := by
  have e (t : Ticket V E) : (if available s t ∧ assign G f t = x then (1:ℤ) else 0) =
      (if available s t then unit (assign G f t) x else 0) := by
    simp [unit,ite_and,eq_comm]
  rw [atPoint,card_filter,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,e,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have j : (∑ v, if available s (.inl v : Ticket V E) then unit v x else 0) = need (s x) := by
    rw [sum_eq_single x]
    · cases t : s x <;> simp [available,unit,need,t]
    · intro y _ m; simp [unit,Ne.symm m]
    · simp
  rw [show (∑ v, if available s (.inl v : Ticket V E)
    then unit (assign G f (.inl v)) x else 0) = _ from j]
  have h (p : E × Bool) : available s (.inr p) := trivial
  simp only [h,ite_true]
  rw [sum_congr rfl (fun i _ => pair_net G i x (a i)),sum_add_distrib]
  rfl

end
end Designs.Resolvable.Network
