module

public import ResolvableDesigns.ScriptArms

@[expose] public section
namespace Designs.Resolvable.Select
open Finset
open scoped Classical
noncomputable section

open Requests Exchange Rectangles
variable {n k r t H : ℕ} {Ω I : Type} {x z : Fin n} {i j : Fin r}
  {L : Fin r → Finset (Fin r)} {K X Y W : Board n r}
variable {f g : Ω → Sheet n r} {S : Finset I}
variable {A : I → Fin r} {b v : I → Fin n} {u : Ω → I} {c : Fin r}
variable [Fintype I] {P : I → Wire n r} {h : ℕ}

theorem arms_total (x : Fin n) (v : I → Fin n) (u : Ω → I)
    (d : ∀ i, A i ≠ c) (e : Function.Injective A) (z : Option I → Fin n) (ω) :
    ∑ i, (arms x c A v u).remainder (z i) i ω =
      strip (z none) c A (fun i => z (some i)) univ -
      (dot (z none) (A (u ω)) + ∑ i, dot (z (some i)) (mate c A i (u ω))) := by
  have t : c ∉ univ.image A := by simp [d]
  have k (i : I) : (∑ y ∈ ({c,A i} : Finset (Fin r)), dot (z (some i)) y) =
      dot (z (some i)) c + dot (z (some i)) (A i) := by
    rw [sum_insert (by simpa using (d i).symm),sum_singleton]
  simp only [Script.remainder,Fintype.sum_option,arms,sum_insert t,
    sum_image e.injOn,k,sum_sub_distrib,strip,sum_add_distrib]
  abel

theorem arms_good (x : Fin n) (v : I → Fin n) (u : Ω → I)
    (d : ∀ i, A i ≠ c) (e : Function.Injective A)
    (l : ∀ i, LocalPair L (A i) c) (z : Fintype.card I+1 ≤ h) :
    (arms x c A v u).Good L h := by
  refine ⟨?_,arms_valid _ _ _ _ _,demand_bound (by simpa using z)
    (arms_range _ _ _ _ _),?_⟩
  · rintro (_|i)
    · simpa [arms,d,card_image_of_injective _ e] using z
    · have p := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
      simpa [arms,(d i).symm] using (show 2 ≤ h by omega)
  · intro y r
    have m (i) (_ : i ∈ (univ : Finset I)) : y none ≠ y (some i) :=
      r none (some i) (by simp) c (by simp [arms]) (by simp [arms])
    refine (star_offer (v := fun i => y (some i)) m (fun i _ => d i)
      (fun i _ => l i) u).eq ?_
    intro ω
    rw [arms_total x v u d e,eq_sub_iff_add_eq]
    exact star_sum _ _ _ _ (mem_univ _)

theorem make_one (x : Fin n) (u : Ω → I)
    (s : ∀ i, (P i).b ≠ v i) (d : ∀ i, (P i).a ≠ c)
    (e : Function.Injective (colours P)) (l : ∀ i, LocalPair L (P i).a c)
    (z : Fintype.card I+1 ≤ h) :
    Makes L h (fun ω => tips v c P univ +
      ∑ i, state x c (P i) (decide (i = u ω))) := by
  refine ⟨_,inferInstance,arms x c (colours P) v u,
    arms_good _ _ _ d e l z,?_⟩
  simp only [arms_main]
  exact choose_one x (fun _ => mem_univ _) (fun i _ => s i) (fun i _ => d i)
    (fun i _ => l i)

theorem make_rest (u : Ω → I) (s : ∀ j, x ≠ v j) (a : ∀ j, z ≠ (P j).b)
    (d : ∀ j, (P j).a ≠ c) (p : ∀ j, (P j).a ≠ i)
    (e : Function.Injective (colours P)) (l : ∀ j, LocalPair L (P j).a c)
    (w : ∀ j, LocalPair L (P j).a i) (b : Fintype.card I+1 ≤ h) :
    Makes L h (fun ω => further x z i c P v univ +
      ∑ j, state x i (P j) (!(decide (j = u ω)))) := by
  refine ⟨_,inferInstance,arms z c (colours P) v u,
    arms_good _ _ _ d e l b,?_⟩
  simp only [arms_main]
  exact choose_rest (fun _ => mem_univ _) (fun j _ => a j) (fun j _ => s j)
    (fun j _ => d j) (fun j _ => p j) (fun j _ => l j) (fun j _ => w j)

end
end Designs.Resolvable.Select
