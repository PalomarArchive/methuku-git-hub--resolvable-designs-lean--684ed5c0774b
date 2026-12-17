module

public import ResolvableDesigns.Resolutions
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Designs.Resolvable
open Finset
noncomputable section

variable {n k t J K v : ℕ} {ι : Type} [Fintype ι]

/-- Give each atom a separate set of positions. -/
theorem repeat_atoms (Q : ι → Family n k) (c : ι → ℕ) :
    ∃ p : Fin (∑ i, c i) → Family n k, (∀ j, ∃ i, p j = Q i) ∧
      ∀ T : Family n k, (univ.filter fun j => T ⊆ p j).card =
        ∑ i with T ⊆ Q i, c i := by
  let Ω := Σ i, Fin (c i)
  have size : Fintype.card Ω = ∑ i, c i := by simp [Ω, Fintype.card_sigma]
  let e : Fin (∑ i, c i) ≃ Ω := (Fintype.equivFinOfCardEq size).symm
  refine ⟨fun j => Q (e j).1, fun j => ⟨_, rfl⟩, ?_⟩
  intro T
  rw [card_filter, Fintype.sum_equiv e _ (fun z => if T ⊆ Q z.1 then 1 else 0)
    (fun _ => rfl), Fintype.sum_sigma, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : T ⊆ Q i <;> simp [h]

/-- A single denominator suffices for all atoms and every test. -/
theorem integer_weights (w : ι → ℝ) (pos : ∀ i, 0 < w i) (total : ∑ i, w i = 1) :
    ∃ A : ℕ, 1 ≤ A ∧ ∃ c : ι → ℕ, A ≤ ∑ i, c i ∧
      ∀ i, (c i : ℝ) ≤ 2 * (A : ℝ) * w i := by
  let A := univ.sup (fun i => ⌈1 / w i⌉₊) + 1
  let c := fun i => ⌈(A : ℝ) * w i⌉₊
  have lower (i : ι) : 1 ≤ (A : ℝ) * w i := by
    apply (div_le_iff₀ (pos i)).mp
    apply (Nat.le_ceil _).trans
    exact Nat.cast_le.mpr ((Finset.le_sup (f := fun i => ⌈1 / w i⌉₊)
      (mem_univ i)).trans (Nat.le_succ _))
  refine ⟨A, Nat.succ_pos _, c, ?_, ?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sum]
    calc
      (A : ℝ) = ∑ i, (A : ℝ) * w i := by rw [← mul_sum, total, mul_one]
      _ ≤ ∑ i, (c i : ℝ) := sum_le_sum fun i _ => Nat.le_ceil _
  · intro i
    have h := lower i
    apply (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans
    rw [mul_assoc, two_mul]
    exact add_le_add le_rfl h

/-- Convert a 1/(2 J n^d)-spread real law into the exact integer inequality (2.1). -/
theorem round_spread (Q : ι → Family n k) (w : ι → ℝ)
    (pos : ∀ i, 0 < w i) (total : ∑ i, w i = 1)
    (spread : ∀ T : Family n k, (((2 * (J * n ^ d k t)) ^ T.card : ℕ) : ℝ) *
      (∑ i with T ⊆ Q i, w i) ≤ 1) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ p : Fin l → Family n k,
      (∀ j, ∃ i, p j = Q i) ∧ ListBound t J p := by
  obtain ⟨A, ha, c, size, upper⟩ := integer_weights w pos total
  obtain ⟨p, mem, count⟩ := repeat_atoms Q c
  refine ⟨_, ha.trans size, p, mem, ?_⟩
  intro T
  by_cases ht : T = ∅
  · subst T
    simp
  rw [count]
  apply le_trans _ size
  let b := J * n ^ d k t
  let s := univ.filter fun i => T ⊆ Q i
  have h2 : b ^ T.card * 2 ≤ (2 * b) ^ T.card := by
    rw [mul_pow 2 b T.card, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (fun h => ht (card_eq_zero.mp h)) _)
  have hw : 0 ≤ ∑ i ∈ s, w i := sum_nonneg fun i _ => (pos i).le
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_sum]
  calc
    ((b ^ T.card : ℕ) : ℝ) * (∑ i ∈ s, (c i : ℝ)) ≤
        ((b ^ T.card : ℕ) : ℝ) * (∑ i ∈ s, 2 * (A : ℝ) * w i) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => upper i) (Nat.cast_nonneg _)
    _ = A * (((b ^ T.card * 2 : ℕ) : ℝ) * (∑ i ∈ s, w i)) := by
      rw [← mul_sum, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, ← mul_assoc, mul_comm _ (A : ℝ),
        mul_assoc, mul_assoc]
    _ ≤ A * ((((2*b) ^ T.card : ℕ) : ℝ) * (∑ i ∈ s, w i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) hw)
        (Nat.cast_nonneg A)
    _ ≤ A * (1 : ℝ) := mul_le_mul_of_nonneg_left (spread T) (Nat.cast_nonneg A)
    _ = A := mul_one _

/-- The law is allowed to depend on the prohibited family C. -/
def ForcingLaws (t v J K : ℕ) (goal : Family n k → Prop) : Prop :=
  ∀ C : Family n k, K * delta 1 C ≤ n ^ (k-1) →
    ∃ S : Finset (Family n k), ∃ w : S → ℝ,
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ i : S, i.val ∈ forcing t v J goal ∧ Disjoint i.val C) ∧
      (∀ T : Family n k, (((2 * (J * n ^ d k t)) ^ T.card : ℕ) : ℝ) *
        (∑ i : S with T ⊆ i.val, w i) ≤ 1)

theorem packing_hyp_of_laws {goal : Family n k → Prop} (ht : 2 ≤ t)
    (laws : ForcingLaws t v J K goal) : PackingHyp t J K (forcing t v J goal) := by
  refine ⟨fun _ h => ⟨h.1, h.2.1⟩, by omega, fun _ C hc => ?_⟩
  obtain ⟨S, w, pos, total, ok, spread⟩ := laws C hc
  obtain ⟨l, hl, p, mem, bound⟩ := round_spread (fun i : S => i.val) w pos total spread
  refine ⟨l, hl, p, ?_, bound⟩
  intro j
  obtain ⟨i, eq⟩ := mem j
  rw [eq]
  exact ok i

end
end Designs.Resolvable
