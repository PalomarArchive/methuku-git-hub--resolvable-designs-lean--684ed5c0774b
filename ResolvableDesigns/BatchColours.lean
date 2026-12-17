module

public import ResolvableDesigns.BatchInternal
public import ResolvableDesigns.ScheduleLaw

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Exchange
variable {ι : Type} {n k t m q r w L b c : ℕ} {a p η κ ε : ℝ}
  {S A : Finset ι} {i j : ι} {x : Fin n} {y : Fin r} {V : Finset (Fin n)}
  {D G F : Family n k} {h : Journal ι n k} {K : Board n r} {e : Entry n k}
variable {J : ι → Task n r q}
variable {W : ι → Finset (Fin n)} {C : ι → Board n r}

theorem Internal.combine (s : Internal J K A W C)
    {d : ∀ i, Fin (J i).l → Bool} (z : LegalReply J K A d) (i : ι) (u : i ∈ A)
    (j : ι) (v : j ∈ A) (ne : i ≠ j) (y : Fin r) :
    Disjoint ((C i ⊔ response J d i) y) ((C j ⊔ response J d j) y) := by
  rw [Pi.sup_apply,Pi.sup_apply,sup_eq_union,sup_eq_union,disjoint_union_left,
    disjoint_union_right,disjoint_union_right]
  exact ⟨⟨s.sep i u j v ne y,(s.free _ u _).mono_right (z.1 _ v _)⟩,
    ⟨(s.free _ v _).symm.mono_left (z.1 _ u _),z.2 i u j v ne y⟩⟩

structure Answers (J : ι → Task n r q) (K : Board n r) (A : Finset ι)
    (m : ℕ) (D : Family n k) (X : Board n r) : Prop where
  free : ∀ y, Disjoint (X y) (K y)
  cap : ∀ y, (X y).card ≤ (atName J A y).card*m
  play : ∀ d, LegalReply J K A d → Exact D (X ⊔ unionBoard A (response J d))

theorem Realises.answers (h : Realises J K A m D) :
    ∃ X, Answers J K A m D X := by
  obtain ⟨W,Z,s,v,size⟩ := h
  have all (i : ι) : ∃ C : Board n q, i ∈ A →
      (∀ j, C j ⊆ W i) ∧ (J i).roots.switches (J i).tones (Z i) C := by
    by_cases t : i ∈ A
    · obtain ⟨C,u,g⟩ := (v.works i t).play
      exact ⟨C,fun _ => ⟨u,g⟩⟩
    · exact ⟨⊥,fun g => (t g).elim⟩
  choose L ok using all
  let C := fun i => pushCols (J i).names (L i)
  have a : Internal J K A W C := s.internal (fun i m => (ok i m).1)
  refine ⟨unionBoard A C,?_,a.cap size,?_⟩
  · intro y
    exact (disjoint_biUnion_left _ _ _).mpr (fun i m => a.free i m y)
  · intro d l
    have g (i : ι) (m : i ∈ A) : Exact (Z i) (C i ⊔ response J d i) := by
      have t := rename ((ok i m).2 (d i)) (J i).names
      rw [push_sup,push_choice] at t
      exact t
    have e := exact_union A Z (fun i => C i ⊔ response J d i) g v.dis (a.combine l)
    rw [v.total] at e
    have eq : unionBoard A (fun i => C i ⊔ response J d i) =
        unionBoard A C ⊔ unionBoard A (response J d) := by
      funext y
      ext x
      simp only [unionBoard,Pi.sup_apply,sup_eq_union,mem_union,mem_biUnion]
      exact ⟨fun ⟨i,m,v⟩ => v.elim (fun t => Or.inl ⟨i,m,t⟩) (fun t => Or.inr ⟨i,m,t⟩),
        fun t => t.elim (fun ⟨i,m,v⟩ => ⟨i,m,Or.inl v⟩) (fun ⟨i,m,v⟩ => ⟨i,m,Or.inr v⟩)⟩
    rwa [eq] at e

end
end Designs.Resolvable.Batches
