module

public import ResolvableDesigns.AddCentral

@[expose] public section
namespace Designs.Resolvable.Centres
open Finset
open scoped Classical
noncomputable section

open Greedy Batches Filter
variable {ι : Type} {n k t v m r j h : ℕ}
  {x y : Fin n} {z : Fin r} {S U : Finset ι} {i l : ι} {K : Board n r} {F G P C : Family n k}
  {δ γ ε η : ℝ} {T : Face n k} {f : ι → Face n k}
variable {J : Pattern ι n r}

theorem Light.engaged (a : Light J K S t h δ) (s : U ⊆ S) (f : ι → Face n k) (z : Fin r) :
    ((used J K U f z).card:ℝ) ≤ (1+k)*δ*n := by
  have l : atCol J U z ⊆ atCol J S z := filter_subset_filter _ s
  have b : ((atCol J U z).card:ℝ) ≤ δ*n :=
    (Nat.cast_le.mpr (card_le_card l)).trans (a.columns z)
  have v (i : ι) (_ : i ∈ atCol J U z) : (rest J f i).card ≤ k :=
    (card_le_card (erase_subset _ _)).trans_eq (f i).property
  have c : ((atCol J U z).biUnion (rest J f)).card ≤ (atCol J U z).card*k :=
    card_biUnion_le.trans ((sum_le_sum v).trans_eq (by rw [sum_const,smul_eq_mul]))
  apply (Nat.cast_le.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]
  have w := (Nat.cast_le (α := ℝ)).mpr c
  rw [Nat.cast_mul] at w
  linarith only [a.reserved z,w,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) k)]

theorem Light.banned (hp : 0 ≤ δ) (a : Light J K S t h δ) (s : U ⊆ S) (f : ι → Face n k) (m : i ∈ S) :
    ((Centres.banned J K U f i).card:ℝ) ≤ h*(1+k)*δ*n := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun z _ => a.engaged s f z)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have l := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (a.locks i m))
    (by positivity : 0 ≤ (1+(k:ℝ))*δ*n)
  linarith only [l]

def clashes (k : ℕ) (x : Fin n) (V : Finset (Fin n)) :=
  (V.erase x).biUnion fun y => completions k {x,y}

theorem clash_count (hk : 2 ≤ k) (V : Finset (Fin n)) :
    (clashes k x V).card ≤ V.card*n^(k-2) := by
  have e (y) (m : y ∈ V.erase x) : (completions k {x,y}).card ≤ n^(k-2) := by
    have u := card_pair (mem_erase.mp m).1.symm
    exact (completions_le _ (u.le.trans hk)).trans_eq (by rw [u])
  apply card_biUnion_le.trans
  apply (sum_le_sum e).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))

theorem no_clash {V : Finset (Fin n)} (p : x ∈ T.val) (a : T ∉ clashes k x V) :
    Disjoint (T.val.erase x) V := by
  apply disjoint_left.mpr
  intro y l s
  obtain ⟨ne,m⟩ := mem_erase.mp l
  exact a (mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨ne,s⟩,mem_filter.mpr
    ⟨mem_univ _,insert_subset p (singleton_subset_iff.mpr m)⟩⟩)

end
end Designs.Resolvable.Centres
