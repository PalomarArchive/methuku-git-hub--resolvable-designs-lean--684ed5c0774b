module

public import ResolvableDesigns.RowCharges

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
variable {W : ι → Finset (Fin n)} {Z : ι → Family n k}

structure Reserved (J : ι → Task n r q) (K : Board n r)
    (S : Finset ι) (W : ι → Finset (Fin n)) : Prop where
  out : ∀ i ∈ S, (J i).roots.inside (W i)
  clear : ∀ i ∈ S, ∀ y ∈ namesOf J i, Disjoint (W i) (K y)
  sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ y ∈ namesOf J i, y ∈ namesOf J j →
    Disjoint (W i) (W j)

omit [DecidableEq ι] in
theorem free_earlier (v : V ⊆ available J K h S w i) (m : j ∈ S) (u : y ∈ namesOf J i)
    (z : y ∈ namesOf J j) : Disjoint V (h.points j) := by
  apply disjoint_left.mpr
  intro x a b
  exact (admitted (v a)).2 y u (mem_union.mpr (Or.inr
    (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨m,z⟩,b⟩)))

theorem Reserved.extend (a : Reserved J K S h.points)
    (hi : i ∉ S) (v : e.1 ⊆ available J K h S w i) :
    Reserved J K (insert i S) (h.add i e).points := by
  have eq (j : ι) (m : j ∈ S) : (h.add i e).points j = h.points j := by
    exact Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ m)) _ _
  have at_i : (h.add i e).points i = e.1 := by simp [Journal.add]
  constructor
  · intro j m
    rcases mem_insert.mp m with rfl|m
    · rw [at_i]; exact fun u => (away_roots J K h S w j u).mono_left v
    · rw [eq _ m];exact a.out j m
  · intro j m y t
    rcases mem_insert.mp m with rfl|m
    · rw [at_i]
      exact disjoint_left.mpr fun _ u l => (admitted (v u)).2 y t (mem_union.mpr (Or.inl l))
    · rw [eq _ m];exact a.clear _ m _ t
  · intro j m l z ne y u g
    rcases mem_insert.mp m with rfl|mj <;> rcases mem_insert.mp z with rfl|z
    · exact (ne rfl).elim
    · rw [at_i,eq _ z];exact free_earlier v z u g
    · rw [at_i,eq _ mj];exact (free_earlier v mj g u).symm
    · rw [eq _ z,eq _ mj];exact a.sep _ mj _ z ne _ u g

structure Represents (J : ι → Task n r q) (S : Finset ι) (W : ι → Finset (Fin n))
    (Z : ι → Family n k) (D : Family n k) : Prop where
  total : S.biUnion Z = D
  dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Z i) (Z j)
  works : ∀ i ∈ S, Switches (J i).roots (W i) ∅ (J i).tones (Z i)

theorem Represents.extend (s : Represents J S h.points Z h.total)
    (hi : i ∉ S) (g : Disjoint h.total e.2)
    (z : Switches (J i).roots e.1 F (J i).tones e.2) :
    Represents J (insert i S) (h.add i e).points
      (Function.update Z i e.2) (h.add i e).total := by
  have ne (j : ι) (m : j ∈ S) : j ≠ i := fun l => hi (l ▸ m)
  have u (j : ι) (m : j ∈ S) : Disjoint (Z j) e.2 :=
    g.mono_left (by rw [← s.total];exact subset_biUnion_of_mem Z m)
  constructor
  · rw [biUnion_insert,Function.update_self,biUnion_congr rfl
      (fun j m => Function.update_of_ne (ne j m) _ _),s.total,Journal.total_add,union_comm]
  · intro j m l v a
    rcases mem_insert.mp m with rfl|mj <;> rcases mem_insert.mp v with rfl|v
    · exact (a rfl).elim
    · rw [Function.update_self,Function.update_of_ne (ne _ v)];exact (u _ v).symm
    · rw [Function.update_self,Function.update_of_ne (ne _ mj)];exact u _ mj
    · rw [Function.update_of_ne (ne _ mj),Function.update_of_ne (ne _ v)]
      exact s.dis _ mj _ v a
  · intro j m
    rcases mem_insert.mp m with rfl|m
    · simp only [Journal.add,Function.update_self]
      exact ⟨z.linear,disjoint_empty_right _,z.kind,z.play⟩
    · simp only [Journal.add,Function.update_of_ne (ne _ m)]
      exact s.works j m

end
end Designs.Resolvable.Batches
