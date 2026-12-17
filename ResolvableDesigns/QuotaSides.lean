module

public import ResolvableDesigns.QuotaLists

@[expose] public section
namespace Designs.Resolvable.Quota
open Finset
open scoped Classical
noncomputable section

variable {β ι : Type} [Fintype β] [Fintype ι] [DecidableEq β] [DecidableEq ι]
  {L : β → Finset ι} {N : β → Finset β} {q : ι → ℕ} {c : ι → Finset β}
  {S : Finset ι} {A : β → Finset ι} {d a z w l E M : ℕ}

theorem Blocked.large_side (h : Blocked L N q c S)
    (sym : ∀ x y, y ∈ N x → x ∈ N y)
    (degree : ∀ x, (N x).card ≤ d) (sub : ∀ x, A x ⊆ L x)
    (col : ∀ i, z ≤ (univ.filter fun x => i ∈ A x).card)
    (cap : ∀ i, q i ≤ M) (ample : (a+d)*M < z) :
    a ≤ S.card := by
  obtain ⟨i,hi⟩ := h.ne
  have inc : (univ.filter fun x => i ∈ A x) ⊆ S.biUnion c ∪ (c i).biUnion N := by
    intro x hx
    by_cases m : x ∈ S.biUnion c
    · exact mem_union.mpr (Or.inl m)
    obtain ⟨y,hy,bad⟩ := h.wall x m i hi (sub x (mem_filter.mp hx).2)
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨y,hy,sym _ _ bad⟩))
  have left : (S.biUnion c).card ≤ S.card*M := by
    rw [h.valid.size]
    simpa using sum_le_sum (s := S) (fun j _ => (h.valid.cap j).trans (cap j))
  have right : ((c i).biUnion N).card ≤ M*d := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (s := c i) (fun y _ => degree y)).trans
    simpa using Nat.mul_le_mul_right d ((h.valid.cap i).trans (cap i))
  have y := (col i).trans ((card_le_card inc).trans
    ((card_union_le _ _).trans (Nat.add_le_add left right)))
  by_contra! no
  apply ample.not_ge
  rw [add_mul,mul_comm d]
  exact y.trans (Nat.add_le_add_right (Nat.mul_le_mul_right M no.le) _)

theorem Blocked.few_forward (h : Blocked L N q c S)
    (degree : ∀ x, (N x).card ≤ d) (sub : ∀ x, A x ⊆ L x) :
    links A (S.biUnion c)ᶜ S ≤ Fintype.card β * d := by
  unfold links
  refine (sum_le_sum (fun x hx => h.exterior (mem_compl.mp hx) (sub x) (degree x))).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_univ _)

/-- Near balance between the demand of a colour and its list occurrences
also bounds the number of incidences in the opposite direction. -/
theorem Blocked.few_backward (h : Blocked L N q c S)
    (size : ∀ x, (A x).card ≤ l)
    (col : ∀ i, z ≤ (univ.filter fun x => i ∈ A x).card)
    (balance : ∀ i, l * q i ≤ z + E) :
    links A (S.biUnion c) Sᶜ ≤ links A (S.biUnion c)ᶜ S + Fintype.card ι * E := by
  let Y := S.biUnion c
  have all : S.card*z ≤ links A Y S + links A Yᶜ S := by
    have eq : links A Y S + links A Yᶜ S = links A univ S := by
      unfold links
      rw [sum_add_sum_compl]
    rw [eq,transpose]
    simpa using sum_le_sum (s := S) (fun i _ => col i)
  have tot : links A Y S + links A Y Sᶜ ≤ S.card*z + S.card*E := by
    rw [links_split]
    refine (sum_le_sum (fun x _ => size x)).trans ?_
    rw [sum_const,smul_eq_mul,show Y.card = _ from h.valid.size S,mul_comm, mul_sum]
    simpa only [sum_const,smul_eq_mul,mul_add] using sum_le_sum
      (s := S) (fun i _ => (Nat.mul_le_mul_left l (h.valid.cap i)).trans (balance i))
  change links A Y Sᶜ ≤ links A Yᶜ S + _
  have e := Nat.mul_le_mul_right E (card_le_univ S)
  omega

end
end Designs.Resolvable.Quota
