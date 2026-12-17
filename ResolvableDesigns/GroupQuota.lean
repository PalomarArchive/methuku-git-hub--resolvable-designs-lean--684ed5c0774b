module

public import ResolvableDesigns.GroupLaw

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

theorem one_rate (v : 1 ≤ m) (h : (S.powersetCard m).Nonempty) (j : Fin r) :
    (uniformOn (S.powersetCard m) h).prob (fun Z => j ∈ Z) * S.card =
      if j ∈ S then (m:ℝ) else 0 := by
  rw [uniform_prob]
  by_cases z : j ∈ S
  · rw [ite_eq_left z]
    have u : 1 ≤ S.card := card_pos.mpr ⟨j,z⟩
    have a := Nat.add_one_mul_choose_eq (S.card-1) (m-1)
    rw [Nat.sub_add_cancel u,Nat.sub_add_cancel v] at a
    have d := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr h)
    rw [div_mul_eq_mul_div,div_eq_iff d.ne',mul_comm _ (S.card:ℝ),mul_comm (m:ℝ)]
    have f : (S.powersetCard m).filter (fun T => j ∈ T) =
        (S.powersetCard m).filter (fun T => {j} ⊆ T) := by ext; simp
    rw [f]
    rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr z)
      (by simpa using v),card_singleton,card_powersetCard]
    exact_mod_cast a
  · rw [ite_eq_right z,filter_false_of_mem (fun _ w t => z ((mem_powersetCard.mp w).1 t))]
    simp

structure Room (R : Family n k) (Z : Board n r) : Prop where
  pos : ∀ x : Fin n, 1 ≤ degree R {x}
  fit : ∀ x : Fin n, degree R {x} ≤ (across Z x).card

variable (h : Room R Z)
namespace Room

include h in
theorem nonempty (x : Fin n) : ((across Z x).powersetCard (degree R {x})).Nonempty :=
  powersetCard_nonempty.mpr (h.fit x)

def sample (x : Fin n) := uniformOn _ (h.nonempty x)

def columns (f : Fin n → Finset (Fin r)) : Board n r :=
  fun i => univ.filter fun x => i ∈ f x

theorem picked (j : (product h.sample).Ω) (x : Fin n) :
    (product h.sample).value j x ⊆ across Z x ∧
      ((product h.sample).value j x).card = degree R {x} :=
  mem_powersetCard.mp ((show ∀ x, (h.sample x).Ω from j) x).property

theorem correct (j : (product h.sample).Ω) :
    (∀ i, columns ((product h.sample).value j) i ⊆ Z i) ∧
    (∀ x, (across (columns ((product h.sample).value j)) x).card = degree R {x}) := by
  constructor
  · intro i x m
    exact (mem_filter.mp ((h.picked j x).1 (mem_filter.mp m).2)).2
  · intro x
    have e : across (columns ((product h.sample).value j)) x = (product h.sample).value j x :=
      by ext i;simp [across,columns]
    rw [e,(h.picked j x).2]

end Room

end
end Designs.Resolvable.ArrayPlan
