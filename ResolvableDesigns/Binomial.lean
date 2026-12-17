module

public import ResolvableDesigns.PrefixCount
public import ResolvableDesigns.Schedule
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
namespace Designs.Resolvable
open Finset
noncomputable section
open scoped Classical

variable {n k t h v u : ℕ} {p : ℝ}

/-- The probability of a particular j-subset, and the probability of size j. -/
def atom (p : ℝ) (M j : ℕ) := p ^ j * (1-p) ^ (M-j)
def bin (p : ℝ) (M j : ℕ) := atom p M j * (M.choose j : ℝ)

/-- Independent Bernoulli retention of each allowed block. -/
def bernoulli (F : Family n k) (p : ℝ) (event : Family n k → Prop) : ℝ :=
  ∑ D ∈ (allowed F).powerset, if event D then atom p (allowed F).card D.card else 0

def byRank (F : Family n k) (p : ℝ) (event : Family n k → Prop) (w : History n k) : ℝ :=
  ∑ j ∈ range ((allowed F).card + 1), if event (H w j) then bin p (allowed F).card j else 0

theorem bin_sum (p : ℝ) (M : ℕ) : ∑ j ∈ range (M+1), bin p M j = 1 := by
  unfold bin atom
  rw [← add_pow, add_sub_cancel, one_pow]

theorem bin_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (M j : ℕ) : 0 ≤ bin p M j :=
  mul_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))
    (Nat.cast_nonneg _)

theorem byRank_bounds (F : Family n k) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (event : Family n k → Prop) (w : History n k) :
    0 ≤ byRank F p event w ∧ byRank F p event w ≤ 1 := by
  constructor
  · apply sum_nonneg
    intro j _
    split
    · exact bin_nonneg hp hp' _ _
    · exact le_rfl
  · apply le_trans _ (bin_sum p (allowed F).card).le
    apply sum_le_sum
    intro j _
    split
    · exact le_rfl
    · exact bin_nonneg hp hp' _ _

/-- The prefix length is independent of the ordering. The equality below is
unnormalized so there is no division and the two endpoints p = 0,1 are included. -/
theorem binomial_prefix (F : Family n k) (p : ℝ) (event : Family n k → Prop) :
    ((orders F).card : ℝ) * bernoulli F p event =
      ∑ w ∈ orders F, byRank F p event w := by
  let A := allowed F
  let f := fun D : Family n k => if event D then bin p A.card D.card else 0
  let g := fun (D : Family n k) (w : History n k) =>
    if H w D.card = D then f D else 0
  have col (D : Family n k) (hD : D ∈ A.powerset) :
      ((orders F).card : ℝ) * (if event D then atom p A.card D.card else 0) =
      ∑ w ∈ orders F, g D w := by
    have eq : ((orders F).card : ℝ) =
        ((A.card.choose D.card : ℕ) : ℝ) *
          (((orders F).filter fun w => H w D.card = D).card : ℝ) := by
      rw [← Nat.cast_mul, prefix_weight (F := F) (mem_powerset.mp hD)]
    unfold g
    rw [← sum_filter, sum_const, nsmul_eq_mul, eq]
    unfold f bin
    split
    · rw [mul_comm ((A.card.choose D.card : ℕ) : ℝ), mul_assoc,
        mul_comm ((A.card.choose D.card : ℕ) : ℝ)]
    · simp
  have row (w : History n k) (hw : w ∈ orders F) :
      ∑ D ∈ A.powerset, g D w = byRank F p event w := by
    unfold g
    rw [← sum_filter]
    symm
    apply sum_bij (fun j _ => H w j)
    · intro j hj
      have le := Nat.le_of_lt_succ (mem_range.mp hj)
      exact mem_filter.mpr ⟨mem_powerset.mpr (rank_subset hw j), by rw [rank_card hw le]⟩
    · intro i hi j hj eq
      have eq' := congrArg Finset.card eq
      rwa [rank_card hw (Nat.le_of_lt_succ (mem_range.mp hi)),
        rank_card hw (Nat.le_of_lt_succ (mem_range.mp hj))] at eq'
    · intro D hD
      obtain ⟨s,e⟩ := mem_filter.mp hD
      exact ⟨D.card, mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp s))), e⟩
    · intro j hj
      unfold f
      rw [rank_card hw (Nat.le_of_lt_succ (mem_range.mp hj))]
  unfold bernoulli
  rw [mul_sum, sum_congr rfl col, sum_comm]
  exact sum_congr rfl row

/-- With the flag set, require the quantitative resolution bound at strength
at least two. With the flag clear, ask only for a resolution. -/
def Contains (t v : ℕ) (γ : ℝ) (strong : Bool) (G : Family n k) : Prop :=
  ∃ D ⊆ G, ResolvableDesign t v D ∧ (strong = true → 2 ≤ t → Many t v γ D)

variable {γ : ℝ} {strong : Bool}

theorem good_prefix {w : History n k} {Φ : (a : Schedule h) → Rules n k a}
    (success : ∀ a, Valid n k t a → Goal t γ a (Φ a) w)
    (hv : 1 ≤ v) (vh : v ≤ h) (adm : Admissible n k t v) (j : ℕ) :
    Contains t v γ strong (H w j) ↔ MinDegree t v (H w j) := by
  constructor
  · rintro ⟨D,sub,⟨design,_⟩,_⟩ e
    exact (design.2 e).symm.le.trans (degree_mono sub _)
  intro deg
  let a : Schedule h :=
    ⟨⟨⟨1,Nat.lt_succ_of_le (hv.trans vh)⟩,fun _ => ⟨v,Nat.lt_succ_of_le vh⟩⟩,le_rfl,
      fun _ => hv,by change (∑ _ : Fin 1, v) ≤ h; simpa using vh⟩
  let i : Stage a := ⟨0,Nat.zero_lt_one⟩
  have eq : level a i = v := by
    have hs : ∀ j : Stage a, j ≤ i := fun j => Nat.le_of_lt_succ j.isLt
    simp only [level,hs,ite_true]
    change (∑ _ : Fin 1, v) = v
    simp
  obtain ⟨r,time,ok,_⟩ := success a (fun _ => adm)
  have tau := time i
  rw [eq] at tau
  have le : r i ≤ j := le_of_not_gt fun lt => tau.2.2 j lt deg
  exact ⟨_,(ok i).2.1.trans (H_mono _ le),(ok i).2.2.1,fun _ => (ok i).2.2.2⟩

/-- Uniform error estimate for the first reduction in Corollary 3. -/
theorem window_transfer {F : Family n k} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hv : 1 ≤ v) (vh : v ≤ h) (adm : Admissible n k t v)
    {Φ : (a : Schedule h) → Rules n k a}
    (high : Except u F fun w => ∀ a, Valid n k t a → Goal t γ a (Φ a) w) :
    (u : ℝ) * |bernoulli F p (Contains t v γ strong) - bernoulli F p (MinDegree t v)| ≤ 1 := by
  obtain ⟨Z, sub, bnd, ok⟩ := high
  have pos : 0 < ((orders F).card : ℝ) := by
    rw [orders_card]
    exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  have loss (w : History n k) (hw : w ∈ orders F) :
      |byRank F p (Contains t v γ strong) w - byRank F p (MinDegree t v) w| ≤
        if w ∈ Z then (1 : ℝ) else 0 := by
    by_cases hz : w ∈ Z
    · rw [ite_eq_left hz]
      obtain ⟨a,b⟩ := byRank_bounds F hp hp' (Contains t v γ strong) w
      obtain ⟨c,d⟩ := byRank_bounds F hp hp' (MinDegree t v) w
      exact abs_sub_le_iff.mpr ⟨(sub_le_self _ c).trans b, (sub_le_self _ a).trans d⟩
    · have eq : byRank F p (Contains t v γ strong) w = byRank F p (MinDegree t v) w := by
        apply sum_congr rfl
        intro j _
        simp only [good_prefix (ok w hw hz) hv vh adm]
      rw [eq, sub_self, abs_zero, ite_eq_right hz]
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one, mul_left_comm]
  have eqabs (r : ℝ) : ((orders F).card : ℝ) * |r| = |((orders F).card : ℝ) * r| := by
    rw [abs_mul, abs_of_pos pos]
  rw [eqabs, mul_sub, binomial_prefix, binomial_prefix, ← sum_sub_distrib]
  have sumle := (abs_sum_le_sum_abs _ _).trans (sum_le_sum loss)
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr sub] at sumle
  apply (mul_le_mul_of_nonneg_left sumle (Nat.cast_nonneg u)).trans
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr bnd

end
end Designs.Resolvable
