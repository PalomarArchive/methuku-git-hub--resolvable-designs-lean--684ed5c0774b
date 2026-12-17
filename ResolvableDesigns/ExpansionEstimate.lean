module

public import ResolvableDesigns.ExpansionRandom
public import ResolvableDesigns.ProductTails
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Resolvable.Routing.Expansion
open Finset
open scoped Classical
noncomputable section

open Greedy Omissions Sampling
variable {V : Type} [Fintype V] [DecidableEq V] {S T A B : Finset V} {n s t : ℕ}
open Equiv
open Real

theorem term {B N L : ℝ} (_b : 0 ≤ B) (n : 0 < N) (_l : 0 ≤ L)
    (w : L ≤ N^2) (c : B^8 ≤ N^5) (p : (2:ℝ)^s ≤ N) :
    N*L*(B/N)^16 ≤ (1/8:ℝ)^s := by
  rw [div_pow,← mul_div_assoc,div_pow,one_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ N*(N^2)*(N^5)^2*N^3 := by
      have h : B^16 ≤ (N^5)^2 := by
        rw [show 16=8*2 by decide,pow_mul]
        exact pow_le_pow_left₀ (by positivity) c _
      have a : (8:ℝ)^s ≤ N^3 := by
        rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,mul_comm,pow_mul]
        exact pow_le_pow_left₀ (by positivity) p _
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left w n.le) h
        (by positivity) (by positivity)) a (by positivity) (by positivity)
    _ = _ := by ring

def bad (s : ℕ) (f : Trials V) :=
  ∃ S T : Finset V, S.card = s ∧ T.card = s+s/8 ∧ confined S T f

theorem size_bound (h : 2*s ≤ Fintype.card V) :
    (random V).prob (bad s) ≤ (1/8:ℝ)^s := by
  let t := s+s/8
  let N := Fintype.card V
  let X := powersetCard s (univ : Finset V) ×ˢ powersetCard t (univ : Finset V)
  have z : ∀ f : Trials V, bad s f → ∃ u ∈ X, confined u.1 u.2 f := by
    rintro f ⟨S,T,w,v,g⟩
    exact ⟨(S,T),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,w⟩,
      mem_powersetCard.mpr ⟨subset_univ _,v⟩⟩,g⟩
  have e (u) (m : u ∈ X) :
      (random V).prob (confined u.1 u.2) = ((t.choose s:ℝ)/(N.choose s))^16 := by
    obtain ⟨a,b⟩ := mem_product.mp m
    rw [prob,(mem_powersetCard.mp a).2,(mem_powersetCard.mp b).2]
  refine (prob_cover _ X _ (fun u => confined u.1 u.2) z).trans ?_
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
  unfold X
  rw [card_product,card_powersetCard,card_powersetCard,card_univ,Nat.cast_mul]
  have q : 8*t ≤ 9*s := by unfold t;omega
  have u : s ≤ t := Nat.le_add_right _ _
  have a : 0 < N.choose s := Nat.choose_pos (by unfold N;omega)
  apply term (by positivity) (by positivity) (by positivity)
  · exact_mod_cast bigger h u q
  · exact_mod_cast small_target h u q
  · exact_mod_cast middle h

end
end Designs.Resolvable.Routing.Expansion
