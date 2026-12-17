module

public import ResolvableDesigns.ExpLoss

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

open Real
variable {α : Type} {s t u x y d e a b : ℝ}

def penalty (t x a : ℝ) := barrier t 1 x a + barrier t (-1) x a

theorem penalty_pos (t x a : ℝ) : 0 < penalty t x a :=
  add_pos (exp_pos _) (exp_pos _)

theorem penalty_zero (t a : ℝ) : penalty t 0 a = 2*exp (-(t*a)) := by
  simp [penalty,barrier,two_mul]

theorem penalty_lt (ht : 0 < t) (h : penalty t x a < 1) : |x| < a := by
  have pos (s : ℝ) : 0 < barrier t s x a := exp_pos _
  have le (s : ℝ) (l : barrier t s x a < 1) : s*x < a := by
    have g := exp_lt_one_iff.mp l
    exact sub_neg.mp (neg_of_mul_neg_right g ht.le)
  unfold penalty at h
  have v := le 1 (by linarith [pos (-1)])
  have w := le (-1) (by linarith [pos 1])
  rw [abs_lt]
  constructor <;> linarith

def risk {ι : Type} (I : Finset ι) (t a : ℝ) (z : ι → ℝ) :=
  ∑ i ∈ I, penalty t (z i) a

theorem risk_nonneg {ι : Type} (I : Finset ι) (t a : ℝ) (z : ι → ℝ) :
    0 ≤ risk I t a z := sum_nonneg fun _ _ => (penalty_pos _ _ _).le

theorem risk_bound {ι : Type} {I : Finset ι} {z : ι → ℝ} (ht : 0 < t)
    (g : risk I t a z < 1) : ∀ i ∈ I, |z i| < a :=
  fun _ hi => penalty_lt ht ((single_le_sum (fun _ _ => (penalty_pos _ _ _).le) hi).trans_lt g)

theorem risk_initial {ι : Type} {I : Finset ι} {z : ι → ℝ}
    (size : 4*I.card ≤ exp (t*a)) (eq : ∀ i ∈ I, z i = 0) : risk I t a z ≤ 1/2 := by
  unfold risk
  rw [sum_congr rfl (fun i hi => by rw [eq i hi,penalty_zero]),sum_const,nsmul_eq_mul,
    exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith

/-- A local estimate for a single quantity. The sign of the deviation
may change between steps. -/
def Drift (p : Draw α) (t u e x : ℝ) (next : p.Ω → ℝ) :=
  ∃ (d : ℝ) (L : p.Ω → ℝ), (∀ i, next i = x+d-L i) ∧ (∀ i, 0 ≤ L i ∧ L i ≤ u) ∧
    |d - ∑ i, p.w i * L i| + t*u*(∑ i, p.w i * L i) ≤ e

theorem Drift.step {p : Draw α} {next : p.Ω → ℝ} (g : Drift p t u (b-a) x next)
    (ht : 0 ≤ t) (small : t*u ≤ 1) :
    ∑ j, p.w j * penalty t (next j) b ≤ penalty t x a := by
  obtain ⟨d,L,h,bnd,s⟩ := g
  simp only [penalty,h,mul_add,sum_add_distrib]
  exact add_le_add (barrier_step p L (abs_one (α := ℝ)) ht bnd small s x)
    (barrier_step p L (by norm_num : |(-1:ℝ)| = 1) ht bnd small s x)

end
end Designs.Resolvable.Nibble
