module

public import ResolvableDesigns.ExcludedCount
public import ResolvableDesigns.RecordCells

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q l d : ℕ} {V : Finset (Fin n)} {R : Roots n l}
  {x : Fin n} {u : Fin l} {T : Face n k} {A : Face n (2*k)}
  {B D : Family n k} {G : Family n (2*k)} {ε η β ρ : ℝ}

theorem ground_supply (hk : 1 ≤ k) (hm : 1 ≤ m) (room : 4*m*k ≤ V.card) :
    ∃ d : Draw (Family n (2*k)), d.Spread (Omissions.rate (2*k) V.card) ∧
      ∀ x, Omissions.Matching (d.value x) ∧ 2*m ≤ (d.value x).card ∧
      ∀ A ∈ d.value x, A.val ⊆ V := by
  let S := Omissions.cut (2*k) V
  have u : 1 ≤ 2*k := by omega
  have h := Omissions.cut_size (2*k) V
  have w : 2*m ≤ V.card/(2*k) := by
    rw [Nat.le_div_iff_mul_le u]
    convert room using 1
    ring
  have p : 2*k ≤ S.card := by
    rw [show S.card = _ from h]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have half : V.card ≤ 2*S.card := by
    have z : V.card ≤ S.card+2*k := Omissions.cut_lower u V
    omega
  have pos : 0 < V.card := lt_of_lt_of_le (by positivity) room
  have ne := Omissions.perfect_nonempty h
  refine ⟨Omissions.uniformOn _ ne,?_,?_⟩
  · intro D
    rw [Omissions.uniform_prob ne,div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ne)),
      mul_comm (Omissions.rate _ _ ^ _)]
    exact Omissions.uniform_spread u pos half h D
  · intro x
    obtain ⟨g,a⟩ := Omissions.mem_perfect.mp x.property
    refine ⟨g,?_,?_⟩
    · have e := g.card
      rw [a,h] at e
      exact w.trans_eq (Nat.eq_of_mul_eq_mul_right u e)
    · intro A t p hp
      apply Omissions.cut_sub (2*k) V
      rw [← a]
      exact mem_biUnion.mpr ⟨A,t,hp⟩

theorem Host.moment (h : Host B V η) (R : Roots n l) (hk : 1 ≤ k)
    (p : 0 < V.card) (hη : 384*η*Omissions.factor (2*k)*V.card ≤ m) (i : Option (Fin l)) :
    Omissions.rate (2*k) V.card * (excluded R B V i).card ≤ (m:ℝ)/192 := by
  have a : (0:ℝ) < V.card := Nat.cast_pos.mpr p
  refine (mul_le_mul_of_nonneg_left (h.excluded_count hk R i)
    (Omissions.rate_pos _ p).le).trans ?_
  rw [Omissions.rate,show (V.card:ℝ)^(2*k)=(V.card:ℝ)^(2*k-1)*V.card by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*k)]]
  have e := pow_pos a (2*k-1)
  field_simp
  linarith

end
end Designs.Resolvable.Exchange
