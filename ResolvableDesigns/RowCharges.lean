module

public import ResolvableDesigns.AvailableRows

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Exchange
variable {ι : Type} [DecidableEq ι] {n k t m q r w L b c : ℕ} {a p η κ C ε : ℝ}
  {S A : Finset ι} {i j : ι} {x : Fin n} {y : Fin r} {V : Finset (Fin n)}
  {D G F : Family n k} {h : Journal ι n k} {K : Board n r} {e : Entry n k}
variable {J : ι → Task n r q}

theorem update_count (h : Journal ι n k) (hi : i ∉ S) (e : Entry n k) (x : Fin n) :
    (usedAt (h.add i e) (insert i S) x).card =
      (usedAt h S x).card + if x ∈ e.1 then 1 else 0 := by
  have v : S.filter (fun z => x ∈ (h.add i e).points z) = usedAt h S x := by
    refine filter_congr ?_
    intro j t
    have ne : j ≠ i := fun z => hi (z ▸ t)
    simp only [Journal.add,Function.update_of_ne ne]
  rw [usedAt,filter_insert,v]
  by_cases z : x ∈ e.1 <;> simp [Journal.add,z,usedAt,hi]

theorem atPoint_insert (J : ι → Task n r q) (hi : i ∉ S) (x : Fin n) :
    (atPoint J (insert i S) x).card =
      (atPoint J S x).card + if x ∈ rootsOf J i then 1 else 0 := by
  unfold atPoint
  rw [filter_insert]
  split <;> simp_all

omit [DecidableEq ι] in
theorem charge (s : Switches (J i).roots V F (J i).tones D) (out : (J i).roots.inside V)
    (x : Fin n) : degree D {x} ≤
      (if x ∈ rootsOf J i then 1 else 0) + q * (if x ∈ V then 1 else 0) := by
  by_cases r : x ∈ rootsOf J i
  · rw [ite_eq_left r]
    obtain ⟨u,_,z⟩ := mem_biUnion.mp r
    rw [s.root_degree out z]
    exact Nat.le_add_right _ _
  rw [ite_eq_right r,zero_add]
  by_cases v : x ∈ V
  · rw [ite_eq_left v,mul_one]
    exact s.degree x
  rw [ite_eq_right v,mul_zero]
  by_contra! e
  obtain ⟨T,t⟩ := card_pos.mp e
  obtain ⟨a,b⟩ := mem_filter.mp t
  exact v ((position s out a).2 (mem_sdiff.mpr ⟨singleton_subset_iff.mp b,r⟩))

def Charges (J : ι → Task n r q) (S : Finset ι) (h : Journal ι n k) (w : ℕ) :=
  ∀ x, (usedAt h S x).card ≤ w ∧
    degree h.total {x} ≤ (atPoint J S x).card + q * (usedAt h S x).card

theorem Charges.extend (g : Charges J S h w) (hi : i ∉ S) (v : e.1 ⊆ available J K h S w i)
    (s : Switches (J i).roots e.1 F (J i).tones e.2)
    (fresh : Disjoint h.total e.2) : Charges J (insert i S) (h.add i e) w := by
  have out : (J i).roots.inside e.1 := fun z => (away_roots J K h S w i z).mono_left v
  intro x
  rw [update_count h hi,Journal.total_add,degree_union fresh,atPoint_insert J hi]
  constructor
  · by_cases m : x ∈ e.1
    · rw [ite_eq_left m];exact (admitted (v m)).1
    · rw [ite_eq_right m,add_zero];exact (g x).1
  · rw [mul_add]
    exact (Nat.add_le_add (g x).2 (charge s out x)).trans_eq (add_add_add_comm _ _ _ _)

omit [DecidableEq ι] in
theorem Charges.deg (g : Charges J S h w) (cap : Capacity A J K m w b c) (sub : S ⊆ A) :
    delta 1 h.total ≤ c + q*w := by
  apply delta_one
  intro x
  exact (g x).2.trans (Nat.add_le_add
    ((card_le_card (filter_subset_filter _ sub)).trans (cap.per x))
    (Nat.mul_le_mul_left _ (g x).1))

end
end Designs.Resolvable.Batches
