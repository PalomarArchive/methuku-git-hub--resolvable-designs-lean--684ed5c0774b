module

public import ResolvableDesigns.QuotaReach

@[expose] public section
namespace Designs.Resolvable.Quota
open Finset
open scoped Classical
noncomputable section

variable {β ι : Type} [Fintype ι] [DecidableEq β] [DecidableEq ι]
  {L : β → Finset ι} {N : β → Finset β} {q : ι → ℕ} {c : ι → Finset β}

/-- If no augmentation is possible, all eligible moves into S from its
exterior are blocked by conflicts. -/
structure Blocked (L : β → Finset ι) (N : β → Finset β) (q : ι → ℕ)
    (c : ι → Finset β) (S : Finset ι) : Prop where
  valid : Valid L N q c
  missing : ∃ x, x ∉ occupied c
  ne : S.Nonempty
  tight : ∀ i ∉ S, (c i).card = q i
  wall : ∀ x ∉ S.biUnion c, ∀ i ∈ S, i ∈ L x → ∃ y ∈ c i, y ∈ N x

theorem wall_of_closed (sym : ∀ x y, y ∈ N x → x ∈ N y)
    {S : Finset ι} (h : Closed L N q c S)
    (largest : ∀ d, Valid L N q d → (occupied d).card ≤ (occupied c).card)
    (x : β) (out : x ∉ S.biUnion c) (i : ι) (hi : i ∈ S) (allow : i ∈ L x) :
    ∃ y ∈ c i, y ∈ N x := by
  by_contra! free
  by_cases hx : x ∈ occupied c
  · obtain ⟨b,hb⟩ := used.mp hx
    exact h.cross sym hi (fun m => out (mem_biUnion.mpr ⟨b,m,hb⟩)) hb allow free
  · obtain ⟨d,v,eq,sub,lt,_⟩ := h.1 i hi
    have e := largest _ (v.move sym lt allow fun y hy => free y (sub hy))
    rw [occupied_move,eq,card_insert_of_notMem hx] at e
    omega

variable [Fintype β]

theorem exact_colouring (sym : ∀ x y, y ∈ N x → x ∈ N y)
    (total : ∑ i, q i = Fintype.card β)
    (expand : ∀ c S, Blocked L N q c S → False) :
    ∃ c, Valid L N q c ∧ occupied c = univ ∧ ∀ i, (c i).card = q i := by
  let A := univ.filter (Valid L N q)
  have empty : Valid L N q (fun _ => ∅) := by constructor <;> simp
  have ne : A.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  obtain ⟨c,hc,top⟩ := exists_max_image A (fun c => (occupied c).card) ne
  have v := (mem_filter.mp hc).2
  have size : (occupied c).card = ∑ i,(c i).card := v.size univ
  obtain ⟨S,h⟩ := closed_exists L N q c
  have e : occupied c = univ := by
    by_contra bad
    have miss : ∃ x, x ∉ occupied c := by
      by_contra! no
      exact bad (eq_univ_of_forall no)
    have nonempty : S.Nonempty := by
      by_contra! nil
      have f (i : ι) : (c i).card = q i := h.full v i (by simp [nil])
      rw [sum_congr rfl (fun i _ => f i),total] at size
      exact bad (eq_univ_of_card _ size)
    exact expand c S ⟨v,miss,nonempty,h.full v,
      wall_of_closed sym h (fun d hd => top d (mem_filter.mpr ⟨mem_univ _,hd⟩))⟩
  refine ⟨c,v,e,?_⟩
  intro i
  by_contra no
  have lt := sum_lt_sum (fun j _ => v.cap j) ⟨i,mem_univ _,lt_of_le_of_ne (v.cap i) no⟩
  rw [← size,e,card_univ,total] at lt
  exact lt_irrefl _ lt

end
end Designs.Resolvable.Quota
