module

public import ResolvableDesigns.TwoColumns
public import ResolvableDesigns.CleanFamily

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k q M : ℕ} {S : Board n q} {V F : Finset (Fin n)}
  {A Z : Board n q} {c d : Colouring n k q} {D E : Family n k}
  {T R : Face n k} {i j : Fin q} {B : Family n k}

theorem Ready.drop_one (h : Ready k M S) (V : Finset (Fin n)) (B : Family n k)
    (i : Fin q) (T : Face n k) :
    h.sample.prob (fun c => T ∈ dropped V B c i) ≤
    (if T ∈ B then rate k M else 0) +
      q*(k:ℝ)^2*V.card^(k-2)*rate k M^2 := by
  by_cases b : T ∈ B
  · rw [ite_eq_left b]
    refine le_trans ?_ (le_add_of_le_of_nonneg (h.single i T) (by positivity))
    exact Draw.prob_le _ _ _ (fun _ m => (mem_filter.mp m).1)
  rw [ite_eq_right b,zero_add]
  let G := (univ.erase i) ×ˢ (collisions T V)
  have e := Batches.cover univ h.sample.w (fun u _ => (h.sample.pos u).le) G
    (fun u => T ∈ dropped V B (h.sample.value u) i)
    (fun z u => T ∈ h.sample.value u i ∧ z.2 ∈ h.sample.value u z.1) (by
      intro u _ t
      obtain ⟨m,l⟩ := mem_filter.mp t
      obtain ⟨j,ne,R,r,v⟩ := l.resolve_left b
      exact ⟨(j,R),mem_product.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,r⟩,m,v⟩)
  refine e.trans ((sum_le_sum fun z g => h.double
    (ne_of_mem_erase (mem_product.mp g).1) T z.2).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have l : G.card ≤ q*k^2*V.card^(k-2) := by
    unfold G
    rw [card_product,mul_assoc]
    exact Nat.mul_le_mul ((card_le_univ _).trans_eq (Fintype.card_fin q))
      (collision_count T V)
  exact_mod_cast l

def mean {X : Type} (d : Draw X) (f : X → ℝ) :=
  ∑ u, d.w u * f (d.value u)

theorem mean_count {X Y : Type} [DecidableEq Y] (d : Draw X) (f : X → Finset Y)
    (A : Finset Y) (h : ∀ u, f (d.value u) ⊆ A) :
    mean d (fun x => ((f x).card:ℝ)) = ∑ t ∈ A, d.prob (fun x => t ∈ f x) := by
  simp only [mean,Draw.prob,sum_filter]
  rw [sum_comm (s := A)]
  apply sum_congr rfl
  intro u _
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (h u),sum_const,nsmul_eq_mul,mul_comm]

end
end Designs.Resolvable.Omissions
