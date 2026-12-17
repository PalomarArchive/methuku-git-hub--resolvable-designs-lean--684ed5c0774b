module

public import ResolvableDesigns.GroupRealisation
public import ResolvableDesigns.DistinctChoices

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q l d : ℕ} {V : Finset (Fin n)} {R : Roots n l}
  {x : Fin n} {u : Fin l} {T : Face n k} {A : Face n (2*k)}
  {B D : Family n k} {G : Family n (2*k)} {ε η β ρ : ℝ}
  {a : Plan m} {L : Fin l → Finset (Fin m)} {H : Finset (Fin l × Fin m)}
  {f : Fin 3 → Fin q} {U : Face n k} {C : Board n q}
  {Y : Tiles k m V} {hk : 1 ≤ k} {i j : Fin m}

def groundFactor (k : ℕ) := 2*Omissions.factor (2*k)

theorem ground_cost (hk : 1 ≤ k) (p : 0 < V.card) {A : Finset (Fin n)}
    (h : A.card ≤ 2*k) :
    (Omissions.superblocks (2*k) V A).card*(2*Omissions.rate (2*k) V.card) ≤
      groundFactor k*V.card/(V.card:ℝ)^A.card := by
  have u : (0:ℝ) < V.card := Nat.cast_pos.mpr p
  have v : ((Omissions.superblocks (2*k) V A).card:ℝ) ≤ (V.card:ℝ)^(2*k-A.card) :=
    by exact_mod_cast Omissions.superblock_count (2*k) V A
  refine (mul_le_mul_of_nonneg_right v
    (mul_nonneg zero_le_two (Omissions.rate_pos (2*k) p).le)).trans_eq ?_
  have e : (V.card:ℝ)^(2*k-A.card)*(V.card:ℝ)^A.card =
      (V.card:ℝ)^(2*k-1)*V.card := by
    rw [← pow_add,Nat.sub_add_cancel h,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*k)]
  unfold Omissions.rate groundFactor
  field_simp
  linarith only [congrArg (fun z : ℝ => z * Omissions.factor (2*k)) e]

theorem realised_bound (hk : 1 ≤ k) (p : 0 < V.card)
    (d : Draw (Family n (2*k))) (s : d.Spread (2*Omissions.rate (2*k) V.card))
    (ex : ∃ G, realised R V D G) :
    d.prob (realised R V D) ≤
    (groundFactor k*V.card)^(groups R D).card / (V.card:ℝ)^internalCount R V D := by
  let A (z : groups R D) := Omissions.superblocks (2*k) V (needs R V D z.val)
  have u (G : Family n (2*k)) (h : realised R V D G) :
      ∃ b : (groups R D) ↪ Face n (2*k), ∀ z, b z ∈ G ∧ b z ∈ A z := by
    obtain ⟨b,v⟩ := h.2
    exact ⟨b,fun z => ⟨(v z).1,mem_filter.mpr ⟨mem_univ _,(v z).2⟩⟩⟩
  obtain ⟨G,_,b,v⟩ := ex
  have hp := mul_nonneg zero_le_two (Omissions.rate_pos (2*k) p).le
  refine (distinct_bound s hp A (realised R V D) u).trans ?_
  have e (z : groups R D) := ground_cost hk p
    ((card_le_card (v z).2.1).trans_eq (b z).property)
  refine (prod_le_prod₀ (fun z _ => mul_nonneg (Nat.cast_nonneg (A z).card) hp)
    (fun z _ => e z)).trans_eq ?_
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_coe,prod_pow_eq_pow_sum]
  congr 2
  exact sum_attach (groups R D) (fun z => (needs R V D z).card)

end
end Designs.Resolvable.Exchange
