module

public import ResolvableDesigns.ReserveLayout

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Filter
variable {n k t g r : ℕ} {p σ γ δ : ℝ} {H : Fin g → Option Bool} {u : Fin g} {s : Bool}
  {U : Finset (Fin g)} {R : Family n k} {X : Fin n → Fin g} {I : Fin r → Fin g}
  {x : Fin n} {i j : Fin r} {T : Face n k}
variable {F : Family n k} {ν : ℝ} {v : ℕ}
open Omissions
variable {Z Y W : Board n r} {m : ℕ} {S : Finset (Fin r)} {τ : ℝ}
variable {A : Family n k}

def regularPart (X : Fin n → Fin g) (R : Family n k) := R \ exceptional X R

theorem regular_distinct (h : T ∈ regularPart X R) : distinct X T :=
  Classical.byContradiction fun v => (mem_sdiff.mp h).2
    (mem_filter.mpr ⟨(mem_sdiff.mp h).1,v⟩)

theorem kept (h : Balanced X R σ) (U : Finset (Fin g)) :
    R.card*(ratio U)^k-2*σ*R.card ≤ ((internal (regularPart X R) (pre X U)).card:ℝ) := by
  have sub : internal R (pre X U) ⊆
      internal (regularPart X R) (pre X U) ∪ exceptional X R := by
    intro T u
    obtain ⟨t,e⟩ := mem_filter.mp u
    by_cases m : T ∈ exceptional X R
    · exact mem_union.mpr (Or.inr m)
    exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨t,m⟩,e⟩))
  have z := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at z
  linarith only [(abs_le.mp (h.total U)).1,h.distinct,z]

namespace Schema
variable (h : Schema k R p σ τ H X I)
include h

theorem link (x : Fin n) (i : Fin r) :
    (1-τ)*p^k*degree R {x} ≤ ((Patch.link R (lift H X I true) x i).card:ℝ) := by
  let U := marks H true (I i)
  have v := (abs_le.mp (h.points.link x U)).1
  have u : p^k - (k:ℝ)*σ ≤ (ratio U)^(k-1) := by
    have l : ((k-1:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    have w := (abs_le.mp (h.tol.ratio_one h.pat h.pos true (I i) (k-1))).1
    unfold U
    linarith only [w,mul_le_mul_of_nonneg_right l h.tol.slack.le,
      pow_le_pow_of_le_one h.tol.pos.le h.tol.p_one (Nat.sub_le k 1)]
  change _ ≤ ((through R x (pre X U)).card:ℝ)
  have b : (1-τ)*p^k+σ ≤ (ratio U)^(k-1) :=
    by linarith only [u,h.tol.weak,h.tol.slack]
  linarith only [v,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) (degree R {x}))]

theorem col (i : Fin r) :
    (1-τ)*p^k*R.card ≤ ((Patch.incident (regularPart X R) (lift H X I true) i).card:ℝ) := by
  let U := marks H true (I i)
  have b : (1-τ)*p^k+2*σ ≤ (ratio U)^k := by
    unfold U
    linarith only [h.tol.weak,h.tol.slack,
      (abs_le.mp (h.tol.ratio_one h.pat h.pos true (I i) k)).1]
  change _ ≤ ((internal (regularPart X R) (pre X U)).card:ℝ)
  linarith only [kept h.points U,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) R.card)]

theorem pair (i j : Fin r) :
    (1-τ)*(p^k)^2*R.card ≤ ((Patch.common (regularPart X R) (lift H X I true) i j).card:ℝ) := by
  let U : Finset (Fin g) := {I i,I j}
  have s : U.card ≤ 2 := by
    unfold U
    exact (card_insert_le _ _).trans_eq (by simp)
  have e : Patch.common (regularPart X R) (lift H X I true) i j =
      internal (regularPart X R) (pre X (joint H true U)) := by
    unfold internal Patch.common
    have eq : pre X (joint H true U) = lift H X I true i ∩ lift H X I true j := by
      ext y;simp [lift,U]
    rw [eq]
    exact filter_congr fun _ _ => subset_inter_iff.symm
  have b : (1-τ)*(p^k)^2+2*σ ≤ (ratio (joint H true U))^k := by
    have g := pow_le_pow_left₀ (pow_nonneg h.tol.pos.le _)
      (pow_le_pow_of_le_one h.tol.pos.le h.tol.p_one s) k
    rw [← pow_mul,mul_comm (2:ℕ),pow_mul] at g
    linarith only [g,h.tol.precision,h.tol.slack,
      (abs_le.mp (h.tol.ratio_power (s := true) h.pat h.pos (s.trans h.tol.block) k)).1]
  rw [e]
  linarith only [kept h.points (joint H true U),
    mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) R.card)]

end Schema

end
end Designs.Resolvable.ArrayPlan
