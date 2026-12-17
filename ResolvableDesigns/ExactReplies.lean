module

public import ResolvableDesigns.UniqueCells

@[expose] public section
namespace Designs.Resolvable.Select
open Finset
open scoped Classical
noncomputable section

open Requests Exchange Rectangles
variable {n k r t H : ℕ} {Ω I : Type} {x z : Fin n} {i j : Fin r}
  {L : Fin r → Finset (Fin r)} {K X Y W : Board n r}
variable {f g : Ω → Sheet n r} {S : Finset I}

theorem block_cover {A : I → Face n k} (inj : Set.InjOn A S)
    (u : I → Fin r) (h : (∑ i ∈ S, block (A i) (u i)) ≤ mark K) :
    ∃ B, Exact (S.image A) B ∧ mark B = ∑ i ∈ S, block (A i) (u i) := by
  let Y := fun i => onlyAt (A i).val (u i)
  have e : Count S Y = ∑ i ∈ S, block (A i) (u i) :=
    sum_congr rfl fun _ _ => mark_block _ _
  have d := e.le.trans h
  refine ⟨_,?_,(count_union d).trans e⟩
  have b : (S.biUnion fun i => {A i}) = S.image A := by ext; simp [eq_comm]
  rw [← b]
  refine exact_union S (fun i => {A i}) Y (fun i _ => exact_one (A i) (u i)) ?_ (fun _ a _ b => count_sep d a b)
  intro i a j s ne
  exact disjoint_singleton.mpr (fun w => ne (inj a s w))

theorem request_cover [Fintype I] (R : I → Request n r) (e : I → Bool)
    (h : (∑ i, reply (R i) (e i)) ≤ mark K) :
    Requests.Valid univ R K e ∧ mark (result univ R e) = ∑ i, reply (R i) (e i) := by
  let Y := fun i => (R i).cells (e i)
  have a : Count univ Y = ∑ i, reply (R i) (e i) :=
    sum_congr rfl fun _ _ => mark_reply _ _
  have z := a.le.trans h
  exact ⟨⟨fun _ u => of_mark_le ((count_ge Y u).trans z),fun _ a _ b => count_sep z a b⟩,(count_union z).trans a⟩

theorem cover_of_sum {J : Type} [Fintype J] {A : I → Face n k}
    (inj : Set.InjOn A S) (u : I → Fin r) (R : J → Request n r) (e : J → Bool)
    (a : (∑ i ∈ S, block (A i) (u i)) + ∑ j, reply (R j) (e j) = mark K) :
    ∃ B, Exact (S.image A) B ∧ Requests.Valid univ R K e ∧
      (∀ i, Disjoint (B i) (result univ R e i)) ∧ B ⊔ result univ R e = K := by
  have l : 0 ≤ (∑ i ∈ S, block (A i) (u i)) := by
    simp only [← mark_block]
    exact count_nonneg S _
  have z : 0 ≤ (∑ j, reply (R j) (e j)) := by
    simp only [← mark_reply]
    exact count_nonneg univ _
  obtain ⟨B,b,f⟩ := block_cover inj u ((le_add_of_nonneg_right z).trans a.le)
  obtain ⟨v,c⟩ := request_cover R e ((le_add_of_nonneg_left l).trans a.le)
  exact ⟨B,b,v,join_split (by rw [f,c,a])⟩

structure Target (X Y : Board n r) where
  board : Board n r
  sub : ∀ i, board i ⊆ X i
  col : ∀ i, (board i).card = (Y i).card
  rows : ∀ x, row board x = row Y x

variable {γ : ℝ}

theorem plan_of_offers {A : I → Face n k} (inj : Set.InjOn A S)
    (a : ∀ i, X i ⊆ K i) (b : ∀ i, W i ⊆ K i) (s : ∀ i, Disjoint (W i) (X i))
    (thin : Thin K t γ) (l : ∀ i, (L i).card ≤ H)
    (sub : ∀ i, Y i ⊆ X i) (u : Target X Y → I → Fin r)
    (o : Offers L (fun J : Target X Y =>
      mark W + mark J.board - ∑ i ∈ S, block (A i) (u J i))) :
    Arrangement (S.image A) X Y t (H*H) H γ := by
  obtain ⟨T,inst,R,adj,h⟩ := o
  have p : Covers (S.image A) univ R K W X Y := by
    intro Z z c r
    let J : Target X Y := ⟨Z,z,c,r⟩
    obtain ⟨e,w⟩ := h J
    have q : (∑ i ∈ S, block (A i) (u J i)) + (∑ j, reply (R j) (e j)) = mark (W ⊔ Z) := by
      rw [w,mark_join (fun i => (s i).mono_right (z i))]
      change _ + (mark W + mark Z - _) = _
      abel
    obtain ⟨B,d,v,f,g⟩ := cover_of_sum inj _ _ _ q
    exact ⟨B,e,d,⟨fun i hi j => (v.1 _ hi j).trans (union_subset (b j) ((z j).trans (a j))),
      v.2⟩,f,g⟩
  obtain ⟨_,_,_,v,_⟩ := p Y sub (fun _ => rfl) (fun _ => rfl)
  exact ⟨T,univ,R,K,W,thin.sparse adj l v,a,b,s,p⟩

end
end Designs.Resolvable.Select
