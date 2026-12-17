module

public import ResolvableDesigns.PointDraw

@[expose] public section
namespace Designs.Resolvable.Sampling
open Finset
open scoped Classical
noncomputable section

open Real Greedy Omissions Exchange
variable {n k m : ℕ} {p b u a γ η : ℝ} {A V : Finset (Fin n)}
    {B : Family n k} {x y : Fin n} {X : Fin n → Bool}
    {hp : 0 < p} {lt : p < 1}

def erased (x : Fin n) (T : Face n k) := T.val.erase x

attribute [-instance] Nat.decidableForallFin in
theorem link_pool (B : Family n k) (A : Finset (Fin n)) (x : Fin n) (X : Fin n → Bool) :
    link B (pool A X) x = hits (link B A x) (erased x) pass X := by
  ext T
  rw [link,hits,link,mem_filter,mem_filter,mem_filter]
  simp only [pool,subset_iff,mem_filter,pass,erased,forall_and,and_assoc]

theorem link_mean (B : Family n k) (A : Finset (Fin n)) (x : Fin n)
    (hp : 0 < p) (lt : p < 1) :
    mean (product (flips n hp lt)) (fun X => ((link B (pool A X) x).card : ℝ)) =
      (link B A x).card*p^(k-1) := by
  simp_rw [link_pool]
  refine count_uniform (A := link B A x) (S := erased x) ?_ (P := pass) (pass_rate hp lt)
  intro z v
  rw [erased,card_erase_of_mem (mem_filter.mp v).2.1,z.property]

theorem link_frequency (B : Family n k) (A : Finset (Fin n)) (x y : Fin n) :
    ((link B A x).filter fun T => y ∈ erased x T).card ≤ n^(k-2) := by
  by_cases e : x = y
  · subst y
    simp [erased]
  have sub : (link B A x).filter (fun T => y ∈ erased x T) ⊆ superblocks k univ {x,y} := by
    intro T h
    obtain ⟨v,w⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _,insert_subset (mem_filter.mp v).2.1
      (singleton_subset_iff.mpr (mem_erase.mp w).2),subset_univ _⟩
  refine (card_le_card sub).trans ((superblock_count _ _ _).trans_eq ?_)
  simp [e]

theorem link_change (B : Family n k) (A : Finset (Fin n)) (x : Fin n) :
    Change (fun X => ((link B (pool A X) x).card : ℝ)) ((n:ℝ)^(k-2)) := by
  simp_rw [link_pool]
  refine count_change (A := link B A x) (S := erased x) (P := pass) ?_
  exact fun y => by exact_mod_cast link_frequency B A x y

theorem link_upper (B : Family n k) (A : Finset (Fin n)) (x : Fin n) :
    (link B A x).card ≤ delta 1 B := by
  let r : Face n 1 := ⟨{x},card_singleton x⟩
  apply le_trans _ (degree_le_delta B r)
  apply card_le_card
  intro T t
  exact mem_filter.mpr ⟨(mem_filter.mp t).1,singleton_subset_iff.mpr (mem_filter.mp t).2.1⟩

end
end Designs.Resolvable.Sampling
