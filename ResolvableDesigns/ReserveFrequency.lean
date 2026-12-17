module

public import ResolvableDesigns.PointFlags

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Filter
variable {n k t g r : ℕ} {p σ γ δ : ℝ} {H : Fin g → Option Bool} {u : Fin g} {s : Bool}
  {U : Finset (Fin g)} {R : Family n k} {X : Fin n → Fin g} {I : Fin r → Fin g}
  {x : Fin n} {i j : Fin r} {T : Face n k}

theorem pair_load (ht : 2 ≤ t) (hk : t ≤ k) (h : IsPacking t R)
    {x y : Fin n} (ne : x ≠ y) : (Patch.both R x y).card ≤ n^(t-2) := by
  let U : Face n 2 := ⟨{x,y},card_pair ne⟩
  have v : (Patch.both R x y).card = degree R U.val := by
    simp [Patch.both,degree,U,insert_subset_iff]
  rw [v]
  apply le_trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega : t-2 ≤ k-2)))
  rw [← flags R U ht]
  apply (sum_le_sum fun e _ => (degree_le_delta R e).trans h).trans
  rw [sum_const,smul_eq_mul,mul_one]
  have m := completions_le (k := t) U.val (U.property.le.trans ht)
  rw [U.property] at m
  exact m

theorem star_frequency (ht : 2 ≤ t) (hk : t ≤ k) (h : IsPacking t R)
    (x y : Fin n) : ((star R x).filter fun T => y ∈ Sampling.erased x T).card ≤ n^(t-2) := by
  by_cases u : x = y
  · subst y; simp [Sampling.erased]
  apply le_trans _ (pair_load ht hk h u)
  apply card_le_card
  intro T z
  obtain ⟨m,v⟩ := mem_filter.mp z
  exact mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2,(mem_erase.mp v).2⟩

attribute [-instance] Nat.decidableForallFin in
theorem link_eq (R : Family n k) (X : Fin n → Fin g) (x : Fin n) (U : Finset (Fin g)) :
    R.filter (fun T => x ∈ T.val ∧ T.val.erase x ⊆ pre X U) =
      hits (star R x) (Sampling.erased x) (belongs U) X := by
  ext T
  simp [hits,star,Sampling.erased,belongs,subset_iff,and_assoc]

attribute [-instance] Nat.decidableForallFin in
theorem incident_eq (R : Family n k) (X : Fin n → Fin g) (U : Finset (Fin g)) :
    R.filter (fun T => T.val ⊆ pre X U) = hits R Subtype.val (belongs U) X := by
  unfold hits
  exact filter_congr (fun T _ => ⟨fun v _ z => mem_pre.mp (v z),fun v _ z => mem_pre.mpr (v _ z)⟩)

theorem block_frequency (R : Family n k) (x : Fin n) :
    (R.filter fun T => x ∈ T.val).card ≤ delta 1 R := by
  rw [show (R.filter fun T => x ∈ T.val) = star R x from rfl,star_size]
  exact degree_le_delta R (⟨{x},card_singleton _⟩ : Face n 1)

theorem weight_frequency (R : Family n k) (x : Fin n) :
    ((flagsOf R).filter fun z => x ∈ ({z.2} : Finset (Fin n))).card ≤ delta 1 R := by
  rw [flag_freq]
  exact degree_le_delta R (⟨{x},card_singleton _⟩ : Face n 1)

end
end Designs.Resolvable.ArrayPlan
