module

public import ResolvableDesigns.InputPaths

@[expose] public section
namespace Designs.Resolvable.Inputs
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network
variable {n r h l : ℕ} {Ω V A B : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r}

def merge (S : Source A Ω n r) (T : Source B Ω n r) : Source (A ⊕ B) Ω n r where
  x := Sum.elim S.x T.x
  i := Sum.elim S.i T.i
  bit := fun ω => Sum.elim (S.bit ω) (T.bit ω)
  group
    | .inl u => (S.group u).image Sum.inl
    | .inr v => (T.group v).image Sum.inr
  symm := by
    rintro (u|u) (v|v) <;> simp <;> first | apply S.symm | apply T.symm
  small := by
    rintro (v|v)
    · exact card_image_le.trans (S.small v)
    · exact card_image_le.trans (T.small v)

theorem Supply.add {c d : Ω → Sheet n r} {N : Sheet n r} (p : Supply q L h a b M)
    (v : Supply q L h c d N) :
    Supply q L h (fun ω => a ω + c ω) (fun ω => b ω + d ω) (M+N) := by
  obtain ⟨A,k,S,e⟩ := p
  obtain ⟨B,m,T,u⟩ := v
  refine ⟨_,inferInstance,merge S T,?_,?_,?_⟩
  · simpa only [Source.density,merge,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using
      add_le_add e.bound u.bound
  · intro ω θ
    have z (ω) : (merge S T).active ω = S.active ω + T.active ω := by
      simp only [Source.active,merge,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
      rfl
    rw [z,z,add_sub_add_comm,e.change,u.change,add_sub_add_comm]
  · intro K P t
    have s : S.Placed q K (fun i => P (.inl i)) := by
      refine ⟨fun i => t.num (.inl i),fun i j => t.free (.inl i) (.inl j),
        ?_,fun i => t.high (.inl i),fun i => t.low (.inl i),fun i => t.mid (.inl i)⟩
      exact fun i j h ne => t.inj (.inl i) (.inl j) (mem_image_of_mem Sum.inl h)
        (fun g => ne (Sum.inl.inj g))
    have w : T.Placed q K (fun i => P (.inr i)) := by
      refine ⟨fun i => t.num (.inr i),fun i j => t.free (.inr i) (.inr j),
        ?_,fun i => t.high (.inr i),fun i => t.low (.inr i),fun i => t.mid (.inr i)⟩
      exact fun i j h ne => t.inj (.inr i) (.inr j) (mem_image_of_mem Sum.inr h)
        (fun g => ne (Sum.inr.inj g))
    apply ((e.send _ _ s).add (u.send _ _ w)).trans
    · intro ω
      simp only [Source.paint,merge,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
      abel
    · simp only [Source.charge,merge,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,le_refl]

theorem Supply.sum {S : Finset V} {a b : V → Ω → Sheet n r} {M : V → Sheet n r}
    (v : ∀ i ∈ S, Supply q L h (a i) (b i) (M i)) :
    Supply q L h (fun ω => ∑ i ∈ S, a i ω) (fun ω => ∑ i ∈ S, b i ω) (∑ i ∈ S, M i) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Supply.empty (Ω := Ω) (n := n) (q := q) (L := L) (h := h))
  | @insert i S no ih =>
    have t := ih fun j m => v j (mem_insert_of_mem m)
    exact ((v i (mem_insert_self _ _)).add t).eq
      (fun _ => by rw [sum_insert no]) (fun _ => by rw [sum_insert no]) (by rw [sum_insert no])

end
end Designs.Resolvable.Inputs
