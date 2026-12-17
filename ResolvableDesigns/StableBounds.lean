module

public import ResolvableDesigns.SurvivingLists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u v a d s l : ℕ} {z : Face n k × Fin r}
  {B W X F : Board n r} {D P : Family n k} {f : Colouring n k r}
  {U : Board n r} {R' A : Family n k} {j : Fin r} {m : ℕ}
  {p : ℝ}

/-- Conditions on the original array, before seeing a completion. The
family A may exclude the blocks meeting fewer than k point groups. -/
structure Robust (Y F : Board n r) (R A : Family n k) (p : ℝ) (m u v : ℕ) : Prop where
  pos : 0 < p
  small : p ≤ 1
  large : 8 ≤ p*r
  block : 0 < k
  many : m < R.card
  sub : A ⊆ R
  deg : ((k * delta 1 R : ℕ) : ℝ) ≤ p^2 * r / 1024
  lower : ∀ T ∈ R, p*r/2 + ((k*u : ℕ) : ℝ) ≤ (palette Y T).card
  size : ∀ T ∈ A, ((palette Y T).card : ℝ) ≤ (1+p/1024)*p*r
  cap : ∀ i, ((F i).card : ℝ)*r ≤ (1+p/1024) * ((R.card : ℝ)-m) * k
  col : ∀ i, (1-p/1024)*p*R.card + ((m + v * delta 1 R : ℕ) : ℝ) ≤
    (incident A Y i).card
  pair : ∀ i j, i ≠ j → p^2*R.card/2 + ((m + 2*(v * delta 1 R) : ℕ) : ℝ) ≤
    (common A Y i j).card

theorem Robust.stable (h : Robust Y F R A p m u v) : Stable R Y F m u v := by
  intro R' sub cut U inc rows cols q counts
  have hp := h.pos
  have hp' := h.small
  have low : R.card ≤ R'.card + m := by
    have e := card_sdiff_add_card_eq_card sub
    omega
  have up : (R'.card : ℝ) ≤ R.card := Nat.cast_le.mpr (card_le_card sub)
  refine ⟨card_pos.mp (by have a := h.many; omega),trimmed A U R',p,
    hp,hp',by simpa using h.large,?_,?_,?_,?_,?_,?_,?_⟩
  · intro T
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr (remaining_degree sub T)).trans h.deg
  · intro T
    rw [Fintype.card_fin]
    have b := h.lower T.val (sub T.property)
    have z := Nat.cast_le (α := ℝ) |>.mpr (palette_loss T.val rows)
    rw [Nat.cast_add] at z
    exact le_of_add_le_add_right (b.trans z)
  · intro T i hi
    exact mem_filter.mpr ⟨mem_univ _,(trimmed_mem.mp hi).2⟩
  · intro T
    rw [Fintype.card_fin]
    by_cases a : T.val ∈ A
    · exact (Nat.cast_le.mpr (card_le_card (trimmed_subset inc T))).trans (h.size T.val a)
    · simp only [trimmed,ite_eq_right a,card_empty,Nat.cast_zero]
      positivity
  · intro i
    rw [Fintype.card_fin,Fintype.card_coe]
    have kp : (0 : ℝ) < k := Nat.cast_pos.mpr h.block
    apply le_of_mul_le_mul_right _ kp
    have le : (q i : ℝ)*k ≤ (F i).card := by
      exact_mod_cast (Nat.le_add_right _ _).trans_eq (counts i)
    have lo : (R.card : ℝ)-m ≤ R'.card := by rw [sub_le_iff_le_add];exact_mod_cast low
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg r)).trans ((h.cap i).trans ?_)
    gcongr
  · intro i
    rw [Fintype.card_coe]
    have eq := Nat.cast_le (α := ℝ) |>.mpr (incident_loss h.sub cut (cols i))
    rw [Nat.cast_add] at eq
    refine le_trans ?_ (le_of_add_le_add_right ((h.col i).trans eq))
    exact mul_le_mul_of_nonneg_left up (mul_nonneg (by linarith) hp.le)
  · intro i j ne
    rw [Fintype.card_coe]
    have eq := Nat.cast_le (α := ℝ) |>.mpr (common_loss h.sub cut cols i j)
    rw [Nat.cast_add] at eq
    refine le_trans ?_ (le_of_add_le_add_right ((h.pair i j ne).trans eq))
    gcongr

end
end Designs.Resolvable.Patch
