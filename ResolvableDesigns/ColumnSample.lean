module

public import ResolvableDesigns.PartitionAtom
public import ResolvableDesigns.BadRecord
public import ResolvableDesigns.DrawBind
import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k q M : ℕ} {S : Board n q} {V F : Finset (Fin n)}
  {A Z : Board n q} {c d : Colouring n k q} {D E : Family n k}

def uniformOn {X : Type} (W : Finset X) (h : W.Nonempty) : Draw X where
  Ω := W
  value u := u.val
  w _ := (W.card:ℝ)⁻¹
  pos _ := inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr h))
  mass := by
    have hp : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']

theorem uniform_prob {X : Type} {W : Finset X} (h : W.Nonempty)
    (P : X → Prop) [DecidablePred P] :
    (uniformOn W h).prob P = ((W.filter P).card:ℝ)/W.card := by
  rw [Draw.prob,sum_filter]
  change (∑ x : W, if P x.val then (W.card:ℝ)⁻¹ else 0) = _
  refine (sum_attach W (fun x => if P x then (W.card:ℝ)⁻¹ else 0)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,div_eq_mul_inv]

def columns (k : ℕ) (S : Board n q) : Finset (Colouring n k q) :=
  Fintype.piFinset fun i => perfect k (S i)

@[simp] theorem mem_columns : c ∈ columns k S ↔ ∀ i, c i ∈ perfect k (S i) :=
  Fintype.mem_piFinset

structure Ready (k M : ℕ) (S : Board n q) : Prop where
  pos : 0 < M
  order : 1 ≤ k
  large : ∀ i, M ≤ 2*(S i).card
  upper : ∀ i, (S i).card ≤ M
  mult : ∀ i, ∃ m, (S i).card = m*k

namespace Ready

theorem nonempty (h : Ready k M S) : (columns k S).Nonempty :=
  Fintype.piFinset_nonempty.mpr fun i => perfect_nonempty (h.mult i).choose_spec

def sample (h : Ready k M S) := uniformOn (columns k S) h.nonempty

theorem valid (h : Ready k M S) (u : h.sample.Ω) (i : Fin q) :
    h.sample.value u i ∈ perfect k (S i) := mem_columns.mp u.property i

theorem prob (h : Ready k M S) (d : Colouring n k q) :
    h.sample.prob (fun c => ∀ i, d i ⊆ c i) =
      ∏ i, ((extensions (S i) (d i)).card:ℝ)/(perfect k (S i)).card := by
  have e : (columns k S).filter (fun c => ∀ i, d i ⊆ c i) =
      Fintype.piFinset (fun i => extensions (S i) (d i)) := by
    ext c
    simp only [mem_filter,mem_columns,Fintype.mem_piFinset,extensions,forall_and]
  rw [sample,uniform_prob,e,columns,Fintype.card_piFinset,Fintype.card_piFinset,
    Nat.cast_prod,Nat.cast_prod,prod_div_distrib]

end Ready

end
end Designs.Resolvable.Omissions
