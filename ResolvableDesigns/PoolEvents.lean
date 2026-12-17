module

public import ResolvableDesigns.RandomLink

@[expose] public section
namespace Designs.Resolvable.Sampling
open Finset
open scoped Classical
noncomputable section

open Real Greedy Omissions Exchange
variable {n k m : ℕ} {p b u a γ η : ℝ} {A V : Finset (Fin n)}
    {B : Family n k} {x y : Fin n} {X : Fin n → Bool}
    {hp : 0 < p} {lt : p < 1}

def admissiblePool (A : Finset (Fin n)) (B : Family n k) (m : ℕ) (η : ℝ)
    (U : Finset (Fin n)) :=
  U ⊆ A ∧ m ≤ U.card ∧ ∀ x, ((link B U x).card:ℝ) ≤ η*(m:ℝ)^(k-1)

def deviation (A : Finset (Fin n)) (B : Family n k) (_hp : 0 < p) (_lt : p < 1)
    (γ : ℝ) : Option (Fin n) → (Fin n → Bool) → Prop
  | none, X => 2*γ*n ≤ |((pool A X).card:ℝ) - A.card*p|
  | some x, X => 2*γ*n*(n:ℝ)^(k-2) ≤
      |((link B (pool A X) x).card:ℝ) - (link B A x).card*p^(k-1)|

theorem dev_prob (A : Finset (Fin n)) (B : Family n k) (hp : 0 < p) (lt : p < 1)
    (hn : 0 < n) (hγ : 0 < γ) (small : γ ≤ 1) (x : Option (Fin n)) :
    (product (flips n hp lt)).prob (deviation A B hp lt γ x) ≤ 2*exp (-(γ^2*n)) := by
  have c : (univ : Finset (Fin n)).card ≤ n := by simp
  cases x with
  | none =>
    have u := scaled_tails (flips n hp lt)
      (on_univ _) (pool_change A) c zero_lt_one hγ small (mul_one _).le
    rw [pool_mean] at u
    exact u
  | some x =>
    have u := scaled_tails (flips n hp lt) (on_univ _) (link_change B A x) c
      (by positivity) hγ small le_rfl
    rw [link_mean] at u
    exact u

theorem pool_success (A : Finset (Fin n)) (B : Family n k) (hp : 0 < p) (lt : p < 1)
    (hn : 0 < n) (hγ : 0 < γ) (small : γ ≤ 1)
    (cut : 4*((n:ℝ)+1) ≤ exp (γ^2*n)) (many : m + 2*γ*n ≤ A.card*p)
    (host : (delta 1 B:ℝ)*p^(k-1) + 2*γ*n*(n:ℝ)^(k-2) ≤ η*(m:ℝ)^(k-1)) :
    1/2 ≤ (poolDraw A hp lt).prob (admissiblePool A B m η) := by
  change 1/2 ≤ (product (flips n hp lt)).prob (fun X => admissiblePool A B m η (pool A X))
  refine simult _ univ _ (deviation A B hp lt γ) ?_ (fun x _ =>
    dev_prob A B hp lt hn hγ small x) (by simpa using cut)
  intro X bad
  by_contra h
  have g (x : Option (Fin n)) : ¬deviation A B hp lt γ x X :=
    fun v => h ⟨x,mem_univ _,v⟩
  apply bad
  refine ⟨filter_subset _ _,?_,?_⟩
  · have z := (abs_lt.mp (lt_of_not_ge (g none))).1
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [z,many]
  · intro x
    have z := (abs_lt.mp (lt_of_not_ge (g (some x)))).2
    have e := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr (link_upper B A x)) (pow_nonneg hp.le (k-1))
    linarith only [e,z,host]

end
end Designs.Resolvable.Sampling
