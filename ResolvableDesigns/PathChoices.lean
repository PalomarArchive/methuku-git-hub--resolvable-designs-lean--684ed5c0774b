module

public import ResolvableDesigns.PathSections
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

variable {n k r m : ℕ}

abbrev Plan (m : ℕ) := Fin m → Option (Fin 4)

def active (a : Plan m) := univ.filter fun i => a i = none

def endState (b : Bool) : Fin 5 := if b then Fin.last 4 else 0

def allows (d : Option (Fin 4)) (b : Bool) (j : Fin 5) : Prop :=
  match d with
  | none => j = endState b
  | some i => j = i.castSucc ∨ j = i.succ

def supports (a : Plan m) (P : Word m → Prop) :=
  ∀ b : Fin m → Bool, ∃ w, P w ∧ ∀ i, allows (a i) (b i) (w i)

def prepend (d : Option (Fin 4)) (a : Plan m) : Plan (m+1) := Fin.cons d a

theorem count_active (d : Option (Fin 4)) (a : Plan m) :
    (active (prepend d a)).card = (if d = none then 1 else 0) + (active a).card := by
  rw [active,card_filter,Fin.sum_univ_succ,active,card_filter]
  simp only [prepend,Fin.cons_zero,Fin.cons_succ]

theorem prepend_support {a : Plan m} {P : Word (m+1) → Prop} {d : Option (Fin 4)}
    {Q : Word m → Prop} (ok : supports a Q)
    (step : ∀ w, Q w → ∀ b, ∃ j, P (join j w) ∧ allows d b j) :
    supports (prepend d a) P := by
  intro b
  obtain ⟨w,h,g⟩ := ok (fun i => b i.succ)
  obtain ⟨j,v,u⟩ := step w h (b 0)
  refine ⟨join j w,v,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa [join,prepend] using u
  | succ i => simpa [join,prepend] using g i

theorem on_edge {a : Plan m} {P : Word (m+1) → Prop} {j : Fin 4}
    (ok : supports a (pair P j)) : supports (prepend (some j) a) P := by
  apply prepend_support ok
  intro w g _
  rcases g with h|h
  · exact ⟨j.castSucc,h,Or.inl rfl⟩
  · exact ⟨j.succ,h,Or.inr rfl⟩

theorem on_ends {a : Plan m} {P : Word (m+1) → Prop}
    (ok : supports a (ends P)) : supports (prepend none a) P := by
  apply prepend_support ok
  intro w g b
  cases b
  · exact ⟨0,g.1,rfl⟩
  · exact ⟨Fin.last 4,g.2,rfl⟩

theorem choices (P : Word m → Prop) (ne : 0 < count P) :
    ∃ a, supports a P ∧ (count P : ℝ) ≤ (9/2:ℝ)^m * 2^(active a).card := by
  induction m with
  | zero =>
    obtain ⟨w,hw⟩ := card_pos.mp ne
    have h : count P ≤ 1 := card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
    refine ⟨fun _ => none,fun _ => ⟨w,(mem_filter.mp hw).2,fun i => Fin.elim0 i⟩,?_⟩
    simpa [active] using (Nat.cast_le (α := ℝ) |>.mpr h)
  | succ m ih =>
    rcases alternative P with ⟨j,u⟩|u
    · obtain ⟨a,ok,b⟩ := ih (pair P j) (by omega)
      refine ⟨prepend (some j) a,on_edge ok,?_⟩
      have v : 2*(count P : ℝ) ≤ 9*count (pair P j) := by exact_mod_cast u
      rw [count_active,ite_eq_right (by simp : some j ≠ none),zero_add,pow_succ]
      linarith
    · obtain ⟨a,ok,b⟩ := ih (ends P) (by omega)
      refine ⟨prepend none a,on_ends ok,?_⟩
      have v : (count P : ℝ) ≤ 9*count (ends P) := by exact_mod_cast u
      rw [count_active,ite_eq_left rfl,add_comm 1,pow_succ,pow_succ]
      linarith

/-- The five states leave a positive proportion of free positions.
This direct estimate avoids a binomial tail calculation. -/
theorem many_active (P : Word m → Prop) (size : (24/5 : ℝ)^m ≤ count P) :
    ∃ a, supports a P ∧ m ≤ 12*(active a).card := by
  have n : 0 < (count P : ℝ) := lt_of_lt_of_le (by positivity) size
  obtain ⟨a,g,u⟩ := choices P (Nat.cast_pos.mp n)
  refine ⟨a,g,?_⟩
  have le : (16/15:ℝ)^m ≤ 2^(active a).card := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (9/2:ℝ)^m)
    rw [← mul_pow,show (9/2:ℝ)*(16/15) = 24/5 by norm_num]
    exact size.trans u
  have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) ≤ (16/15:ℝ)^12) (active a).card
  rw [← pow_mul] at g
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 16/15)).mp (le.trans g)

end
end Designs.Resolvable.Exchange
