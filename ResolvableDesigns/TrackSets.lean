module

public import ResolvableDesigns.MatchTime

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {V β : Type} [DecidableEq V] {b : ℕ} {c : ℝ}

namespace Graph
variable {H : Graph V β} {M : Finset β} {A T : Finset V} {v : V}
variable {p L D C τ ξ t m : ℝ} {N j : ℕ}
variable {ι : Type} {I : Finset ι} {Φ : ι → Sets V}
variable {J : Finset V} {r : ℕ}

def singletons (J : Finset V) (r : ℕ) : Sets V where
  ι := V
  index := J
  pts v := {v}
  w _ := (r : ℝ)⁻¹
  rank := 1

theorem singleton_test (u : J ⊆ H.U) (hb : 1 ≤ b) (hr : 0 < (r : ℝ))
    (small : (r : ℝ)⁻¹ ≤ c) (size : J.card ≤ r) :
    (singletons J r).Test H.U b c := by
  refine ⟨hb,fun _ _ => card_singleton _,fun _ hx => singleton_subset_iff.mpr (u hx),
    fun _ _ => (inv_pos.mpr hr).le,?_,?_⟩
  · intro y
    change (∑ x ∈ J with y ∈ ({x} : Finset V), (r : ℝ)⁻¹) ≤ c
    rw [sum_filter]
    simp only [mem_singleton]
    rw [sum_ite_eq]
    by_cases mem : y ∈ J
    · simpa [mem] using small
    · simpa [mem] using ((inv_pos.mpr hr).le.trans small)
  · change (∑ _ ∈ J, (r : ℝ)⁻¹) ≤ 1
    rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_one hr]
    exact_mod_cast size

theorem singleton_value (A J : Finset V) (r : ℕ) :
    (singletons J r).value A = ((J ∩ A).card : ℝ) / r := by
  change (∑ x ∈ J with ({x} : Finset V) ⊆ A, (r : ℝ)⁻¹) = _
  simp only [singleton_subset_iff,filter_mem_eq_inter,sum_const,nsmul_eq_mul,div_eq_mul_inv]

/-- A family of possibly overlapping sets, each with its own scale. -/
structure Controls (H : Graph V β) (c : ℝ) (I : Finset ι) (Z : ι → Finset V)
    (scale : ι → ℕ) : Prop where
  sub : ∀ i ∈ I, Z i ⊆ H.U
  length : ∀ i ∈ I, (Z i).card ≤ scale i
  pos : ∀ i ∈ I, 0 < (scale i : ℝ)
  least : ∀ i ∈ I, (scale i : ℝ)⁻¹ ≤ c

theorem Tuning.leaves [DecidableEq β] (s : Tuning b ξ)
    (a : H.Unit b c) (hc : 0 ≤ c) (ht : 1 ≤ t) (cost : t*(b*c) ≤ s.τ)
    (hm : 0 ≤ m) (price : ∀ f ∈ H.E, H.w f ≤ m)
    {Z : ι → Finset V} {scale : ι → ℕ} (g : H.Controls c I Z scale)
    (small : 4*((H.U.card : ℝ) + I.card) ≤ Real.exp (t*s.τ)) :
    ∃ d : Draw (Finset β), d.Spread (2*s.L/s.D*m) ∧
      ∀ h, H.Matching (d.value h) ∧
        ∀ i ∈ I, ((Z i ∩ H.rest (d.value h)).card : ℝ) ≤ ξ * scale i := by
  let Φ := Sum.elim (H.link b) (fun i => singletons (Z i) (scale i))
  have obs : H.Observations b c (H.U.disjSum I) Φ := by
    refine ⟨?_,fun v hv => ⟨Sum.inl v,inl_mem_disjSum.mpr hv,rfl⟩⟩
    rintro (v|i) hi
    · exact a.test hc (inl_mem_disjSum.mp hi)
    · have h := inr_mem_disjSum.mp hi
      exact singleton_test (g.sub i h) s.block (g.pos i h) (g.least i h) (g.length i h)
  obtain ⟨d,cost,ok⟩ := s.matching a hc ht cost hm price obs
    (by rwa [card_disjSum,Nat.cast_add])
  refine ⟨d,cost,fun h => ⟨(ok h).1,?_⟩⟩
  intro i hi
  have u := (ok h).2 (Sum.inr i) (inr_mem_disjSum.mpr hi) rfl
  change (singletons (Z i) (scale i)).value _ ≤ ξ at u
  rwa [singleton_value,div_le_iff₀ (g.pos i hi)] at u

end Graph

end
end Designs.Resolvable.Nibble
