module

public import ResolvableDesigns.TileTags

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
  {b : Tag n k l}

def groups (R : Roots n l) (D : Family n k) := D.image (tag R)

def needs (R : Roots n l) (V : Finset (Fin n)) (D : Family n k) (b : Tag n k l) :=
  (D.filter fun T => tag R T = b).biUnion fun T => T.val ∩ V

def requested (R : Roots n l) (D : Family n k) :=
  univ.filter fun u => Sum.inr u ∈ groups R D

def internalCount (R : Roots n l) (V : Finset (Fin n)) (D : Family n k) :=
  ∑ b ∈ groups R D, (needs R V D b).card

def pure (b : Tag n k l) : ℕ := Sum.elim (fun _ => 1) (fun _ => 0) b

def ProperTest (R : Roots n l) (V : Finset (Fin n)) (D : Family n k) :=
  Omissions.Matching D ∧ ∀ T ∈ D, T.val ⊆ V ∨ ∃ u, rooted V R T u

theorem ProperTest.point_count (h : ProperTest R V D) (out : R.inside V) (hk : 1 ≤ k)
    (t : T ∈ D) : (T.val ∩ V).card = (k-1)+pure (tag R T) := by
  rcases h.2 T t with a|⟨u,r⟩
  · rw [tag_pure out a,inter_eq_left.mpr a,T.property]
    exact (Nat.sub_add_cancel hk).symm
  · rw [tag_root out r]
    change _ = k-1+0
    have e := inside_root out r
    omega

theorem ProperTest.size_eq (h : ProperTest R V D) (out : R.inside V) (hk : 1 ≤ k) :
    internalCount R V D = D.card*(k-1) + ∑ T ∈ D, pure (tag R T) := by
  have e (b : Tag n k l) : (needs R V D b).card =
      ∑ T ∈ D with tag R T = b, (T.val ∩ V).card := by
    apply card_biUnion
    intro T t U v ne
    exact (h.1 T (mem_filter.mp t).1 U (mem_filter.mp v).1 ne).mono
      inter_subset_left inter_subset_left
  rw [internalCount,sum_congr rfl (fun b _ => e b),groups,
    sum_fiberwise_of_maps_to (g := tag R) (fun T t => mem_image_of_mem _ t),
    sum_congr rfl (fun _ t => h.point_count out hk t),sum_add_distrib,sum_const,smul_eq_mul]

end
end Designs.Resolvable.Exchange
