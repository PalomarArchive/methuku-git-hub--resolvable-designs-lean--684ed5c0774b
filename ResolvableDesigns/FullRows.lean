module

public import ResolvableDesigns.CellTotals
public import ResolvableDesigns.LocalOrders

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {n k q : ℕ} {U : Fin n → Finset (Fin q)} {V : Finset (Fin n)} {σ C : ℝ}

theorem Inside.full_sub (g : Inside U V) (hq : 1 ≤ q) : full U ⊆ V := by
  intro x hx
  apply g x
  rw [(mem_filter.mp hx).2]
  exact ⟨⟨0,hq⟩,mem_univ _⟩

theorem Inside.not_full (g : Inside U V) :
    (V \ full U).card ≤ missing U V := by
  have e : (V \ full U).card = ∑ x ∈ V, if U x = univ then 0 else 1 := by
    rw [show V \ full U = V.filter (fun x => U x ≠ univ) by ext;simp [full]]
    simpa only [sum_const,smul_eq_mul,mul_one,ne_eq,ite_not] using
      (sum_filter (s := V) (fun x => U x ≠ univ) (fun _ => (1:ℕ)))
  have u := g.add_missing
  have l : (V \ full U).card + total U ≤ q*V.card := by
    rw [e,g.total_eq,← sum_add_distrib,mul_comm q,
      ← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x _
    split
    · next h => simp [h]
    · next h =>
      have t := card_lt_card (ssubset_univ_iff.mpr h)
      rw [card_univ,Fintype.card_fin] at t
      omega
  omega

theorem Inside.lower_full (g : Inside U V) (hq : 1 ≤ q) :
    V.card ≤ (full U).card + missing U V := by
  have h := g.not_full
  rw [card_sdiff_of_subset (g.full_sub hq)] at h
  omega

theorem Inside.enough (g : Inside U V) (hq : 1 ≤ q)
    (loss : (missing U V:ℝ) ≤ σ/2*V.card) :
    (1-σ/2)*V.card ≤ ((full U).card:ℝ) := by
  have h : (V.card:ℝ) ≤ (full U).card + (missing U V:ℝ) := by
    exact_mod_cast g.lower_full hq
  linarith

end
end Designs.Resolvable.Omissions
