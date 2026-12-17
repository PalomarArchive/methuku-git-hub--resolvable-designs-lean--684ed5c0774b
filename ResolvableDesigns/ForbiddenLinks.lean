module

public import ResolvableDesigns.GroundTail
public import ResolvableDesigns.SwitchPairs

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q l d : ℕ} {V : Finset (Fin n)} {R : Roots n l}
  {x : Fin n} {u : Fin l} {T : Face n k} {A : Face n (2*k)}
  {B D : Family n k} {G : Family n (2*k)} {ε η β ρ : ℝ}

/-- Only a link into V is assumed small. The entire forbidden
degree at a root can be larger. -/
def link (B : Family n k) (V : Finset (Fin n)) (x : Fin n) :=
  B.filter fun T => x ∈ T.val ∧ T.val.erase x ⊆ V

def Host (B : Family n k) (V : Finset (Fin n)) (η : ℝ) :=
  ∀ x, ((link B V x).card:ℝ) ≤ η*(V.card:ℝ)^(k-1)

theorem Host.internal_bound (b : Host B V η) (hk : 1 ≤ k) :
    ((B ∩ Omissions.within k V).card:ℝ) ≤ η*(V.card:ℝ)^k := by
  have s : B ∩ Omissions.within k V ⊆ V.biUnion (link B V) := by
    intro T h
    obtain ⟨t,v⟩ := mem_inter.mp h
    have a := Omissions.mem_within.mp v
    obtain ⟨x,hx⟩ := card_pos.mp (hk.trans_eq T.property.symm)
    exact mem_biUnion.mpr ⟨x,a hx,mem_filter.mpr ⟨t,hx,(erase_subset _ _).trans a⟩⟩
  have z := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card s).trans card_biUnion_le)
  rw [Nat.cast_sum] at z
  refine z.trans ((sum_le_sum fun x _ => b x).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,mul_left_comm,← pow_succ',Nat.sub_add_cancel hk]

def banned (B : Family n k) (V : Finset (Fin n)) :=
  (B ∩ Omissions.within k V).biUnion fun T => Omissions.superblocks (2*k) V T.val

def atRoot (B : Family n k) (V : Finset (Fin n)) (x : Fin n) :=
  (link B V x).biUnion fun T => Omissions.superblocks (2*k) V (T.val.erase x)

def excluded (R : Roots n l) (B : Family n k) (V : Finset (Fin n)) :
    Option (Fin l) → Family n (2*k)
  | none => banned B V
  | some u => atRoot B V (R.x u) ∪ atRoot B V (R.y u)

end
end Designs.Resolvable.Exchange
