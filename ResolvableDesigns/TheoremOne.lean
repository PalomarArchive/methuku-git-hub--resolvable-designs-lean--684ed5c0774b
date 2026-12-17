module

public import ResolvableDesigns.Schedule
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

public section
namespace Designs.Resolvable
open Finset

variable {n k t h u : ℕ} {γ : ℝ}

/-- Choose simultaneous rules by minimizing the number of exceptional
orderings for the whole system. This choice is independent of u. -/
theorem optimal (F : Family n k) (t h : ℕ) (γ : ℝ) :
    ∃ Φ : (a : Schedule h) → Rules n k a,
    ∀ u, (∃ Ψ : (a : Schedule h) → Rules n k a, Except u F fun w =>
      ∀ a : Schedule h, Valid n k t a → Goal t γ a (Ψ a) w) →
    Except u F fun w => Hits t h w ∧ ∀ a : Schedule h, Valid n k t a → Goal t γ a (Φ a) w := by
  classical
  let P := fun m : ℕ => ∃ Ψ : (a : Schedule h) → Rules n k a, ∃ Z ⊆ orders F,
    Z.card = m ∧ ∀ w ∈ orders F, w ∉ Z → ∀ a, Valid n k t a → Goal t γ a (Ψ a) w
  have someRules : ∃ m, P m :=
    ⟨_,fun _ _ _ => ∅,orders F,Subset.refl _,rfl,fun _ hw hz => (hz hw).elim⟩
  obtain ⟨Φ,Z,sub,eq,ok⟩ := Nat.find_spec someRules
  refine ⟨Φ,?_⟩
  rintro u ⟨Ψ,Y,hy,err,good⟩
  have le := eq.le.trans (Nat.find_min' someRules (m := Y.card) ⟨Ψ,Y,hy,rfl,good⟩)
  refine ⟨Z,sub,(Nat.mul_le_mul_left u le).trans err,fun w hw hz => ?_⟩
  exact ⟨hits (ok w hw hz),ok w hw hz⟩

theorem join_schedules {F : Family n k}
    (each : ∀ a : Schedule h, Valid n k t a → ∃ Φ,
      Except (u * (Fintype.card (Schedule h) + 1)) F (Goal t γ a Φ)) :
    ∃ Φ : (a : Schedule h) → Rules n k a, Except u F fun w =>
      ∀ a : Schedule h, Valid n k t a → Goal t γ a (Φ a) w := by
  classical
  let c := Fintype.card (Schedule h)+1
  have all (a : Schedule h) : ∃ Φ, Except (u*c) F
      (fun w => Valid n k t a → Goal t γ a Φ w) := by
    by_cases ok : Valid n k t a
    · obtain ⟨Φ,Z,sub,err,go⟩ := each a ok
      exact ⟨Φ,Z,sub,err,fun w hw hz _ => go w hw hz⟩
    exact ⟨fun _ _ => ∅,∅,empty_subset _,by simp,fun _ _ _ va => (ok va).elim⟩
  unfold Except at all
  choose Φ Z sub err go using all
  refine ⟨Φ,univ.biUnion Z,biUnion_subset.mpr (fun i _ => sub i),?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (Fintype.card (Schedule h)))
    calc
      _ = u*c*(univ.biUnion Z).card := Nat.mul_right_comm ..
      _ ≤ u*c*(∑ i, (Z i).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _i : Schedule h, (orders F).card := by rw [mul_sum]; exact sum_le_sum fun i _ => err i
      _ ≤ _ := by
        rw [sum_const,Nat.nsmul_eq_mul,card_univ,Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  exact fun w hw hz a => go a w hw (fun h => hz (mem_biUnion.mpr ⟨a,mem_univ _,h⟩))

/-- Paper II, Section 2.2. Its only Paper I input is Lemma I.2. -/
theorem main_of_prescribing_and_forcing (lemmaI2 : Prescribing) (prop : PropositionTwo) :
    ResolvableMain := by
  intro k t h hk ht hh γ hg hg'
  obtain ⟨η,pos,go⟩ := scheduled lemmaI2 prop hk ht hh hg hg'
  choose Φ best using fun n (F : Family n k) => optimal F t h γ
  refine ⟨η,pos,Φ,?_⟩
  intro u hu
  obtain ⟨m,b,each⟩ := go (u*(Fintype.card (Schedule h)+1)) (Nat.mul_pos hu (Nat.succ_pos _))
  refine ⟨m,b,fun n hn kn F hf => best n F u ?_⟩
  exact join_schedules (each n hn kn F hf)

end Designs.Resolvable
