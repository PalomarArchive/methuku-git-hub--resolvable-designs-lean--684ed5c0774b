module

public import ResolvableDesigns.QuotaMove

@[expose] public section
namespace Designs.Resolvable.Quota
open Finset
open scoped Classical
noncomputable section

variable {β ι : Type} [Fintype ι] [DecidableEq β] [DecidableEq ι]
  {L : β → Finset ι} {N : β → Finset β} {q : ι → ℕ} {c : ι → Finset β}

/-- A reached colour can be made deficient while leaving every unreached
class unchanged. Its new class must be contained in its old one. -/
def Reach (L : β → Finset ι) (N : β → Finset β) (q : ι → ℕ)
    (c : ι → Finset β) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∃ d : ι → Finset β, Valid L N q d ∧ occupied d = occupied c ∧
    d i ⊆ c i ∧ (d i).card < q i ∧ ∀ j ∉ S, d j = c j

def Closed (L : β → Finset ι) (N : β → Finset β) (q : ι → ℕ)
    (c : ι → Finset β) (S : Finset ι) : Prop :=
  Reach L N q c S ∧ ∀ T, Reach L N q c T → T.card ≤ S.card

variable {S : Finset ι}

omit [DecidableEq ι] in
theorem closed_exists (L : β → Finset ι) (N : β → Finset β) (q : ι → ℕ) (c : ι → Finset β) :
    ∃ S, Closed L N q c S := by
  let A := univ.filter (Reach L N q c)
  have ne : A.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Reach]⟩⟩
  obtain ⟨S,hS,h⟩ := exists_max_image A Finset.card ne
  exact ⟨S,(mem_filter.mp hS).2,fun T ht => h T (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

theorem Closed.enter (h : Closed L N q c S) (a : ι) (d : ι → Finset β)
    (v : Valid L N q d) (eq : occupied d = occupied c)
    (sub : d a ⊆ c a) (lt : (d a).card < q a)
    (rest : ∀ j ∉ S, j ≠ a → d j = c j) : a ∈ S := by
  by_contra no
  have r : Reach L N q c (insert a S) := by
    intro i hi
    rcases mem_insert.mp hi with e|hi
    · subst i
      exact ⟨d,v,eq,sub,lt,fun j hj =>
        rest j (fun z => hj (mem_insert_of_mem z)) (fun e => hj (mem_insert.mpr (Or.inl e)))⟩
    · obtain ⟨b,w,o,t,u,m⟩ := h.1 i hi
      exact ⟨b,w,o,t,u,fun j hj => m j (fun z => hj (mem_insert_of_mem z))⟩
  exact (card_lt_card (ssubset_insert no)).not_ge (h.2 _ r)

theorem Closed.full (h : Closed L N q c S) (v : Valid L N q c) (a : ι) (ha : a ∉ S) :
    (c a).card = q a :=
  (v.cap a).eq_or_lt.resolve_right fun lt =>
    ha (h.enter a c v rfl (Subset.refl _) lt (fun _ _ _ => rfl))

/-- A free move from outside would enlarge the reached set. -/
theorem Closed.cross (h : Closed L N q c S)
    (sym : ∀ x y, y ∈ N x → x ∈ N y)
    {a b : ι} (ha : a ∈ S) (hb : b ∉ S)
    {x : β} (hx : x ∈ c b) (allow : a ∈ L x)
    (free : ∀ y ∈ c a, y ∉ N x) : False := by
  obtain ⟨d,v,eq,sub,lt,rest⟩ := h.1 a ha
  have hd : x ∈ d b := by rwa [rest b hb]
  have ne : b ≠ a := fun e => hb (e.symm ▸ ha)
  have legal := v.move sym lt allow fun y hy => free y (sub hy)
  apply hb
  apply h.enter b (move x a d) legal
  · rw [occupied_move,insert_eq_of_mem (used.mpr ⟨b,hd⟩),eq]
  · rw [move,ite_eq_right ne,rest b hb]
    exact erase_subset _ _
  · rw [move,ite_eq_right ne]
    exact (card_erase_lt_of_mem hd).trans_le (v.cap b)
  · intro j hj nj
    have e : j ≠ a := fun z => hj (z.symm ▸ ha)
    have nx : x ∉ d j := fun m => nj (v.unique j b x m hd)
    rw [move,ite_eq_right e,erase_eq_of_notMem nx,rest j hj]

end
end Designs.Resolvable.Quota
