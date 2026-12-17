module

public import ResolvableDesigns.GroupQuota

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
namespace Room
variable (h : Room R Z)

def alive (i : Fin r) (_ : Fin n) (S : Finset (Fin r)) := i ∈ S

instance aliveDec (i : Fin r) (x : Fin n) : DecidablePred (alive i x) :=
  fun S => decidableMem i S

attribute [-instance] Nat.decidableForallFin in
theorem as_hits (f : Fin n → Finset (Fin r)) (i : Fin r) :
    columns f i = hits univ (fun x => {x}) (alive i) f := by
  ext x
  simp [columns,hits,alive]

theorem column_change (i : Fin r) :
    Change (fun f => ((columns (n := n) f i).card:ℝ)) 1 := by
  simp_rw [as_hits]
  refine count_change (A := univ) (S := fun x => {x}) (P := alive i) ?_
  intro j
  have e : univ.filter (fun y => j ∈ ({y} : Finset (Fin n))) = {j} := by ext;simp [eq_comm]
  rw [e,card_singleton,Nat.cast_one]

def expected (i : Fin r) := mean (product h.sample) (fun f => ((columns f i).card:ℝ))

def prob (x : Fin n) (i : Fin r) := (h.sample x).prob (alive i x)

theorem expected_eq (i : Fin r) : h.expected i = ∑ x, h.prob x i := by
  unfold expected
  simp_rw [as_hits]
  have e := count_mean h.sample univ (fun x => {x}) (alive i)
  simp only [prod_singleton] at e
  exact e

theorem total (i : Fin r) :
    (weight R (Z i):ℝ) = ∑ x, h.prob x i * (across Z x).card := by
  have eq : Z i = univ.filter (fun x => x ∈ Z i) := by ext;simp
  rw [weight,Nat.cast_sum,eq,sum_filter]
  apply sum_congr rfl
  intro x _
  have e := one_rate (h.pos x) (h.nonempty x) i
  have t : i ∈ across Z x ↔ x ∈ Z i := by simp [across]
  refine Eq.trans ?_ e.symm
  simp only [t]

theorem expected_bounds (rows : ∀ x, |((across Z x).card:ℝ)-r*p| ≤ 2*σ*r) (i : Fin r) :
    h.expected i * (p-2*σ)*r ≤ weight R (Z i) ∧
      (weight R (Z i):ℝ) ≤ h.expected i * (p+2*σ)*r := by
  rw [h.total,h.expected_eq]
  have u (x : Fin n) := abs_le.mp (rows x)
  have v (x : Fin n) : 0 ≤ h.prob x i := by
    unfold prob Draw.prob
    exact sum_nonneg fun j _ => ((h.sample x).pos j).le
  simp only [sum_mul,mul_assoc]
  constructor
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by linarith [u x]) (v x)
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by linarith [u x]) (v x)

end Room

end
end Designs.Resolvable.ArrayPlan
