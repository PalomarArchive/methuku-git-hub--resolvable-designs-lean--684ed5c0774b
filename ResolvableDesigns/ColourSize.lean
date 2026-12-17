module

public import ResolvableDesigns.MatchedPaint

@[expose] public section
namespace Designs.Resolvable.Colour
open Finset Designs.Resolvable.Patch Designs.Resolvable.Greedy
open Designs.Resolvable.Fractional Designs.Resolvable.Nibble
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k} {P R : Family n k}
  {p : Weights n k r} {G : Record n k r} {j : Fin r}

theorem graph_size (A : Family n k) (B : Board n r) (p : Weights n k r) :
    (graph A B p).U.card ≤ n^k + n*r := by
  simp only [graph,card_disjSum]
  apply Nat.add_le_add
  · apply (card_le_univ _).trans
    rw [face_count,N]
    exact Nat.choose_le_pow _ _
  · apply (card_le_univ _).trans
    simp

theorem class_bound (n k v t : ℕ) :
    classes n k t v ≤ v*n^(t-1) := by
  apply (Nat.div_le_self _ _).trans
  exact Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _))

theorem size_bound (hk : t ≤ k) (ht : 2 ≤ t) (hn : 0 < n) (A : Family n k)
    (B : Board n (classes n k t v)) (p : Weights n k (classes n k t v)) :
    4*(((graph A B p).U.card : ℝ) +
      (univ : Finset (Line n (classes n k t v))).card) ≤ (8+8*(v : ℝ))*n^k := by
  have nr : n*classes n k t v ≤ v*n^k := by
    calc
      _ ≤ n*(v*n^(t-1)) := Nat.mul_le_mul_left _ (class_bound n k v t)
      _ = v*n^t := by rw [mul_left_comm n v,← pow_succ',Nat.sub_add_cancel (by omega)]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hk)
  have rc := (Nat.le_mul_of_pos_left (classes n k t v) hn).trans nr
  have nc : n ≤ n^k := (pow_one n).symm.le.trans (Nat.pow_le_pow_right hn (by omega))
  have h : 4*((graph A B p).U.card +
      (univ : Finset (Line n (classes n k t v))).card) ≤ (8+8*v)*n^k := by
    simp only [Line,card_univ,Fintype.card_sum,Fintype.card_fin]
    have e := graph_size A B p
    linarith
  exact_mod_cast h

theorem pair_pos {B : Board n (classes n k t v)} {δ : ℝ}
    (a : LargeBoard P R B δ) (hd : IsDesign t v D) (hk : t ≤ k) (ht : 2 ≤ t) :
    1 ≤ pairDegree n k t v := by
  have hn := a.big
  have e := pair_identity hd hk ht ⟨0,by omega⟩
  have hp : 0 < ((k : ℝ)-1) := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
  by_contra! h
  rw [show pairDegree n k t v = 0 by omega,Nat.cast_zero,zero_mul] at e
  exact (mul_pos hp a.pos).ne e

theorem sizes {B : Board n (classes n k t v)} {δ : ℝ}
    (a : LargeBoard P R B δ) (hd : IsDesign t v D) (hk : t ≤ k) (ht : 2 ≤ t) :
    let r := classes n k t v
    let c := 4*(k : ℝ)/n
    (pairDegree n k t v : ℝ)*(2/r) ≤ c ∧ (r : ℝ)⁻¹ ≤ c ∧ (n : ℝ)⁻¹ ≤ c := by
  have hn := a.big
  have np : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have rp := a.pos
  have h : 1 ≤ (pairDegree n k t v : ℝ) := by exact_mod_cast pair_pos a hd hk ht
  have u := (pair_control hd hk ht hn).2
  dsimp only
  have b : (pairDegree n k t v : ℝ)*(2/classes n k t v) ≤ 4*(k : ℝ)/n := by
    rw [← mul_div_assoc,div_le_div_iff₀ rp np]
    linarith
  refine ⟨b,le_trans ?_ b,?_⟩
  · rw [← one_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) rp.le
  · rw [← one_div]
    have k₁ : 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    exact div_le_div_of_nonneg_right (by linarith) np.le

end
end Designs.Resolvable.Colour
