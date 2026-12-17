module

public import ResolvableDesigns.ForbiddenLinks

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q l d : ℕ} {V : Finset (Fin n)} {R : Roots n l}
  {x : Fin n} {u : Fin l} {T : Face n k} {A : Face n (2*k)}
  {B D : Family n k} {G : Family n (2*k)} {ε η β ρ : ℝ}

theorem union_bound {X : Type} {b : Finset X} {j : ℕ} (f : X → Finset (Fin n))
    (size : ∀ x ∈ b, (f x).card = j) (bound : (b.card:ℝ) ≤ η*(V.card:ℝ)^j) (w : j ≤ d) :
    ((b.biUnion fun x => Omissions.superblocks d V (f x)).card:ℝ) ≤
      η*(V.card:ℝ)^d := by
  have e (x : X) (a : x ∈ b) : (Omissions.superblocks d V (f x)).card ≤ V.card^(d-j) :=
    by simpa only [size x a] using Omissions.superblock_count d V (f x)
  have t : (b.biUnion (fun x => Omissions.superblocks d V (f x))).card ≤
      b.card*V.card^(d-j) :=
    card_biUnion_le.trans ((sum_le_sum e).trans_eq (by rw [sum_const,smul_eq_mul]))
  refine (Nat.cast_le.mpr t).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right bound (by positivity)).trans_eq ?_
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le w]

theorem Host.link_count (h : Host B V η) (x : Fin n) :
    ((atRoot B V x).card:ℝ) ≤ η*(V.card:ℝ)^(2*k) :=
  union_bound (fun T : Face n k => T.val.erase x) (fun T t => by
    rw [card_erase_of_mem (mem_filter.mp t).2.1,T.property]) (h x) (by omega)

theorem Host.excluded_count (h : Host B V η) (hk : 1 ≤ k) (R : Roots n l)
    (u : Option (Fin l)) :
    ((excluded R B V u).card:ℝ) ≤ 2*η*(V.card:ℝ)^(2*k) := by
  cases u with
  | none =>
    have b : ((banned B V).card:ℝ) ≤ η*(V.card:ℝ)^(2*k) :=
      union_bound Subtype.val (fun T _ => T.property) (h.internal_bound hk) (by omega)
    change ((banned B V).card:ℝ) ≤ _
    linarith only [b,Nat.cast_nonneg (banned B V).card (α := ℝ)]
  | some u =>
    refine (Nat.cast_le.mpr (card_union_le (atRoot B V (R.x u))
      (atRoot B V (R.y u)))).trans ?_
    rw [Nat.cast_add]
    linarith only [h.link_count (R.x u),h.link_count (R.y u)]

end
end Designs.Resolvable.Exchange
