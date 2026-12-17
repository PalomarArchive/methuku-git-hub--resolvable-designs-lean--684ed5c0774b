module

public import ResolvableDesigns.AdaptiveBatches

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Exchange
variable {ι : Type} {n k t m q r l : ℕ} {a p η κ C : ℝ} {i : ι}
  {R : Roots n l} {A V : Finset (Fin n)} {B : ι → Finset (Fin n)}
  {F D : Family n k} {T : Face n k} {f : Fin 3 → Fin q} {x : Fin n}

def sites (R : Roots n l) := univ.biUnion R.ends

theorem sites_away (h : R.inside V) : Disjoint V (sites R) := by
  apply disjoint_left.mpr
  intro x v w
  obtain ⟨u,_,m⟩ := mem_biUnion.mp w
  exact disjoint_left.mp (h u) v m

theorem sites_card (R : Roots n l) : (sites R).card ≤ 2*l := by
  refine card_biUnion_le.trans ?_
  have e (u : Fin l) : (R.ends u).card = 2 := by simp [Roots.ends,R.ne u]
  simp_rw [e]
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]

theorem position (s : Switches R V F f D) (v : R.inside V) (h : T ∈ D) :
    (T.val ∩ sites R).card ≤ 1 ∧ T.val \ sites R ⊆ V := by
  rcases s.kind T h with u|⟨j,y,w,_,b⟩
  · rw [disjoint_iff_inter_eq_empty.mp ((sites_away v).mono_left u)]
    exact ⟨by simp,sdiff_subset.trans u⟩
  · have a : y ∈ sites R := mem_biUnion.mpr ⟨j,mem_univ _,w⟩
    have z : T.val ∩ sites R ⊆ {y} := by
      intro x m
      obtain ⟨l,t⟩ := mem_inter.mp m
      exact mem_singleton.mpr (by
        by_contra ne
        exact disjoint_left.mp (sites_away v) (b (mem_erase.mpr ⟨ne,l⟩)) t)
    refine ⟨(card_le_card z).trans_eq (card_singleton y),?_⟩
    intro x m
    obtain ⟨l,t⟩ := mem_sdiff.mp m
    exact b (mem_erase.mpr ⟨fun e => t (e.symm ▸ a),l⟩)

theorem local_entry (base : AuxiliaryLaw k n m a η) (localLaw : SwitchLaw k q m κ η C)
    (room : n ≤ 2*A.card) (out : R.inside A) (hl : (l:ℝ) ≤ κ*m)
    (cost : (delta 1 F:ℝ) ≤ auxiliaryTolerance k η * (n:ℝ)^(k-1))
    (pos : 0 ≤ C) (f : Fin 3 → Fin q) (i : ι) (eq : B i = sites R) :
    ∃ e : Draw (Entry n k), EntryBound B i e (8*a) (C/(m:ℝ)^(k-1)) ∧
      ∀ j, (e.value j).1 ⊆ A ∧ ((e.value j).1).card = m ∧
        Switches R (e.value j).1 F f (e.value j).2 := by
  obtain ⟨d,s,u⟩ := base A room F cost
  have v (j : d.Ω) : R.inside (d.value j) := fun x => (out x).mono_left (u j).1
  choose g w h using fun j => localLaw n l _ (u j).2.1 hl R (v j) F (u j).2.2 f
  refine ⟨d.bind g Prod.mk,⟨?_,?_⟩,fun j => ⟨(u j.1).1,(u j.1).2.1,(h j.1 j.2).1⟩⟩
  · intro U
    rw [Draw.prob_bind]
    apply le_trans _ (s U)
    rw [Draw.prob,sum_filter]
    apply sum_le_sum
    intro j _
    by_cases t : U ⊆ d.value j <;> simp [Draw.prob,t,Draw.mass]
  · intro H
    rw [Draw.prob_bind,mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (s (aux B i H)) (by positivity))
    rw [Draw.prob,sum_filter,sum_mul]
    apply sum_le_sum
    intro j _
    by_cases z : aux B i H ⊆ d.value j
    · rw [ite_eq_left z]
      exact mul_le_mul_of_nonneg_left (w j H) (d.pos j).le
    · have no (u : (g j).Ω) : ¬H ⊆ (g j).value u := by
        intro sub
        apply z
        intro x hx
        obtain ⟨T,t,b⟩ := mem_biUnion.mp hx
        rw [eq] at b
        exact (position (h j u).1 (v j) (sub t)).2 b
      rw [ite_eq_right z,zero_mul,Draw.prob,filter_false_of_mem (fun u _ => no u),
        sum_empty,mul_zero]

end
end Designs.Resolvable.Batches
