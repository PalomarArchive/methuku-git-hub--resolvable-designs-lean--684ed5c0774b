module

public import ResolvableDesigns.PatternBound
public import ResolvableDesigns.ListLoss
import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Filter
variable {n k t g r : ℕ} {p σ γ δ : ℝ} {H : Fin g → Option Bool} {u : Fin g} {s : Bool}
  {U : Finset (Fin g)} {R : Family n k} {X : Fin n → Fin g} {I : Fin r → Fin g}
  {x : Fin n} {i j : Fin r} {T : Face n k}

def pre (X : Fin n → Fin g) (U : Finset (Fin g)) := univ.filter fun x => X x ∈ U

def ratio (U : Finset (Fin g)) : ℝ := (U.card:ℝ)/g

def Even (X : Fin n → Fin g) (σ : ℝ) :=
  ∀ U, |((pre X U).card:ℝ)-n*ratio U| ≤ σ*n

def lift (H : Fin g → Option Bool) (X : Fin n → Fin g) (I : Fin r → Fin g) (s : Bool) :
    Board n r := fun i => pre X (marks H s (I i))

def across (Y : Board n r) (x : Fin n) := univ.filter fun i => x ∈ Y i

@[simp] theorem mem_pre : x ∈ pre X U ↔ X x ∈ U := by simp [pre]

@[simp] theorem mem_mark {v : Fin g} : v ∈ marks H s u ↔ H (u+v) = some s := by simp [marks]

@[simp] theorem mem_joint {v : Fin g} : v ∈ joint H s U ↔ ∀ i ∈ U, H (i+v) = some s :=
  by simp [joint]

theorem across_lift (H : Fin g → Option Bool) (X : Fin n → Fin g) (I : Fin r → Fin g)
    (s : Bool) (x : Fin n) : across (lift H X I s) x = pre I (marks H s (X x)) := by
  ext i
  simp [lift,across,add_comm]

theorem palette_lift (H : Fin g → Option Bool) (X : Fin n → Fin g) (I : Fin r → Fin g)
    (s : Bool) (T : Face n k) :
    palette (lift H X I s) T = pre I (joint H s (T.val.image X)) := by
  ext i
  simp [palette,lift,subset_iff,add_comm]

theorem apart (H : Fin g → Option Bool) (X : Fin n → Fin g) (I : Fin r → Fin g) (i : Fin r) :
    Disjoint (lift H X I true i) (lift H X I false i) := by
  apply disjoint_left.mpr
  intro x a b
  have e := (mem_mark.mp (mem_pre.mp a)).symm.trans (mem_mark.mp (mem_pre.mp b))
  contradiction

theorem pair_eq (H : Fin g → Option Bool) (s : Bool) (u v : Fin g) :
    marks H s u ∩ marks H s v = joint H s {u,v} := by
  ext x
  simp

theorem ratio_bounds (U : Finset (Fin g)) : 0 ≤ ratio U ∧ ratio U ≤ 1 := by
  have l : (U.card:ℝ) ≤ g := by exact_mod_cast (card_le_univ U).trans_eq (Fintype.card_fin g)
  exact ⟨by unfold ratio;positivity,div_le_one_of_le₀ l (by positivity)⟩

theorem Pattern.fraction (a : Pattern k p σ H) (hg : 0 < g)
    (s : Bool) (v : U.card ≤ k) :
    |ratio (joint H s U) - p^U.card| ≤ σ := by
  have gp : (0:ℝ) < g := by positivity
  rw [ratio,div_sub' gp.ne',abs_div,abs_of_pos gp,div_le_iff₀ gp]
  exact a.good s U v

theorem Pattern.single (a : Pattern k p σ H) (hg : 0 < g) (hk : 1 ≤ k)
    (s : Bool) (u : Fin g) : |ratio (marks H s u) - p| ≤ σ := by
  have e : marks H s u = joint H s {u} := by ext;simp
  rw [e]
  simpa using a.fraction hg s (by simpa using hk : ({u} : Finset (Fin g)).card ≤ k)

theorem Even.estimate (h : Even X σ) {q : ℝ} (v : |ratio U - q| ≤ σ) :
    |((pre X U).card:ℝ)-n*q| ≤ 2*σ*n := by
  have a := abs_le.mp (h U)
  have b := abs_le.mp v
  have c := mul_le_mul_of_nonneg_left b.1 (Nat.cast_nonneg (α := ℝ) n)
  have d := mul_le_mul_of_nonneg_left b.2 (Nat.cast_nonneg (α := ℝ) n)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end Designs.Resolvable.ArrayPlan
