module

public import ResolvableDesigns.BatchSeparation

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

def Realises (J : ι → Task n r q) (K : Board n r) (A : Finset ι) (m : ℕ) (D : Family n k) :=
  ∃ W Z, Reserved J K A W ∧ Represents J A W Z D ∧ ∀ i ∈ A, (W i).card = m

structure Progress (J : ι → Task n r q) (K : Board n r) (G F : Family n k) (t m w : ℕ)
    (S : Finset ι) (h : Journal ι n k) : Prop where
  size : ∀ i ∈ S, (h.points i).card = m
  pack : IsPacking t (G ∪ h.total)
  prev : Disjoint G h.total
  safe : Disjoint h.total F
  used : Charges J S h w
  fix : Reserved J K S h.points
  shows : ∃ Z, Represents J S h.points Z h.total

omit [DecidableEq ι] in
theorem start (pack : IsPacking t G) : Progress J K G F t m w ∅ (Journal.empty ι n k) := by
  have e : (Journal.empty ι n k).total = ∅ := by simp [Journal.total,Journal.empty]
  refine ⟨by simp,by rwa [e,union_empty],by simp [e],by simp [e],?_,
    ⟨by simp,by simp,by simp⟩,fun _ => ∅,by simp [e],by simp,by simp⟩
  intro x
  simp [usedAt,e,degree]

theorem Progress.extend (g : Progress J K G F t m w S h) (hk : t < k) (ht : 2 ≤ t)
    (hi : i ∉ S) (v : e.1 ⊆ available J K h S w i) (z : e.1.card = m)
    (s : Switches (J i).roots e.1 (forbidden t F (G ∪ h.total)) (J i).tones e.2) :
    Progress J K G F t m w (insert i S) (h.add i e) := by
  have dis := fresh hk.le s.safe
  obtain ⟨l,u⟩ := disjoint_union_left.mp dis
  obtain ⟨Z,b⟩ := g.shows
  refine ⟨?_,?_,?_,?_,g.used.extend hi v s u,g.fix.extend hi v,_,b.extend hi u s⟩
  · intro j w
    rcases mem_insert.mp w with rfl|w
    · simpa [Journal.add] using z
    · have ne : j ≠ i := fun e => hi (e ▸ w)
      simpa only [Journal.add,Function.update_of_ne ne] using g.size j w
  · rw [Journal.total_add,← union_assoc]
    exact packing_extend hk.le g.pack (lift_packing s.linear ht) s.safe
  · rw [Journal.total_add]
    exact disjoint_union_right.mpr ⟨g.prev,l⟩
  · rw [Journal.total_add]
    exact disjoint_union_left.mpr ⟨g.safe,disjoint_host s.safe⟩

structure Installed (J : ι → Task n r q) (K : Board n r) (A : Finset ι)
    (G F : Family n k) (t m w c : ℕ) (D : Family n k) : Prop where
  pack : IsPacking t (G ∪ D)
  prev : Disjoint G D
  safe : Disjoint D F
  degree : delta 1 D ≤ c+q*w
  plays : Realises J K A m D

omit [DecidableEq ι] in
theorem Progress.done (g : Progress J K G F t m w A h) (cap : Capacity A J K m w b c) :
    Installed J K A G F t m w c h.total :=
  ⟨g.pack,g.prev,g.safe,g.used.deg cap Subset.rfl,_,g.shows.choose,g.fix,g.shows.choose_spec,g.size⟩

end
end Designs.Resolvable.Batches
