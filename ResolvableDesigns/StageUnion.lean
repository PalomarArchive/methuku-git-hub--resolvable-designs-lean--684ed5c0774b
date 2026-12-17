module

public import ResolvableDesigns.Assignment

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

variable {Ω β : Type} [DecidableEq β]

/-- Split each test into its possible origins. This estimate does not
require independence of the two families. -/
theorem union_spread (G : Finset Ω) (w : Ω → ℝ) (hw : ∀ x ∈ G, 0 ≤ w x)
    (D E : Ω → Finset β) {q : ℝ}
    (joint : ∀ U V : Finset β, Disjoint U V →
      (∑ x ∈ G with U ⊆ D x ∧ V ⊆ E x, w x) ≤ q^U.card * q^V.card)
    (T : Finset β) :
    (∑ x ∈ G with T ⊆ D x ∪ E x, w x) ≤ (2*q)^T.card := by
  refine (cover G w hw T.powerset (fun x => T ⊆ D x ∪ E x)
    (fun U x => U ⊆ D x ∧ T \ U ⊆ E x) ?_).trans ?_
  · intro x _ sub
    refine ⟨T ∩ D x, mem_powerset.mpr inter_subset_left,inter_subset_right,?_⟩
    intro z hz
    obtain ⟨m,h⟩ := mem_sdiff.mp hz
    exact (mem_union.mp (sub m)).resolve_left (fun b => h (mem_inter.mpr ⟨m,b⟩))
  · calc
      _ ≤ ∑ _ ∈ T.powerset, q^T.card := by
        apply sum_le_sum
        intro U hu
        apply (joint U (T \ U) sdiff_disjoint.symm).trans_eq
        rw [mul_comm,← pow_add,card_sdiff_add_card_eq_card (mem_powerset.mp hu)]
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_pow]

/-- After retaining at least half the mass, one extra factor two suffices
for every nonempty test. The empty test uses normalization exactly. -/
theorem conditioned (G : Finset Ω) (w : Ω → ℝ) (D : Ω → Finset β)
    {q : ℝ} (hq : 0 ≤ q) (mass : 1 ≤ 2 * ∑ x ∈ G, w x)
    (bound : ∀ T, (∑ x ∈ G with T ⊆ D x, w x) ≤ q^T.card)
    (T : Finset β) :
    (∑ x ∈ G with T ⊆ D x, w x / (∑ y ∈ G, w y)) ≤ (2*q)^T.card := by
  have g : 0 < ∑ x ∈ G, w x := by linarith
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  rcases T.eq_empty_or_nonempty with e|ne
  · subst T
    simp [g.ne']
  · rw [div_le_iff₀ g,mul_pow,mul_comm ((2:ℝ)^_),mul_assoc]
    exact (bound T).trans (le_mul_of_one_le_right (by positivity)
      (mass.trans (mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by norm_num) (card_pos.mpr ne).ne') g.le)))

end
end Designs.Resolvable.Batches
