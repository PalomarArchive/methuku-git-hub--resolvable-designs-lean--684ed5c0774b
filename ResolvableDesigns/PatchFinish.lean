module

public import ResolvableDesigns.QuotaBoard

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u v a d s l : ℕ} {z : Face n k × Fin r}
  {B W X F : Board n r} {D P : Family n k} {f : Colouring n k r}

/-- The list estimates required after deleting up to m reserve blocks,
u cells per row and v cells per column. -/
def Stable (R : Family n k) (Y F : Board n r) (m u v : ℕ) :=
  ∀ R' ⊆ R, (R \ R').card ≤ m →
    ∀ U : Board n r, (∀ i, U i ⊆ Y i) →
    (∀ x : Fin n, (univ.filter fun i => x ∈ Y i ∧ x ∉ U i).card ≤ u) →
    (∀ i, (Y i \ U i).card ≤ v) →
    ∀ q : Fin r → ℕ, (∀ i, q i*k + (Y i \ U i).card = (F i).card) →
      R'.Nonempty ∧ ∃ (A : R' → Finset (Fin r)) (p : ℝ),
        Quota.Regular (fun T : R' => palette U T.val) A (conflicts R') q p

/-- All ordinary colours now occur in the two records. -/
theorem record_union (D : Family n k) (f : Colouring n k r) (G : Record n k r) :
    tickets D (f ⊔ given G) ⊆ tickets D f ∪ G := by
  rintro ⟨T,i⟩ hz
  obtain ⟨m,a,g⟩ := mem_filter.mp hz
  rcases mem_union.mp g with h|h
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨m,a,h⟩))
  · exact mem_union.mpr (Or.inr (given_mem.mp h))

theorem Initial.ready (h : Initial D P R E B H f) (g : State H Y R E b c ∅ G)
    (supply : Supply H Y R E b c u v a s d l)
    (layout : Layout W X Y B F) (flex : Flexible P W X Y) (dvd : k ∣ n)
    (enough : ∀ i, v*k ≤ (F i).card)
    (stable : Stable R Y F (demands H E).card u (v*k)) :
    Ready D P (R ∪ P) W X Y (tickets (D \ (R ∪ P)) f ∪ G) := by
  obtain ⟨q,col,total⟩ := h.quotas g layout flex dvd (fun i =>
    (supply.col_loss g i).trans (enough i))
  obtain ⟨ne,A,p,ok⟩ := stable (R \ selected G) sdiff_subset g.loss (unused Y G)
    (fun _ => sdiff_subset) (supply.row_loss g) (supply.col_loss g) q col
  exact ⟨_,_,_,q,A,p,ne,h.remainder g layout flex,record_union _ _ _,total,ok⟩

theorem Initial.fill (h : Initial D P R E B H f)
    (supply : Supply H Y R E b c u v a s d l)
    (layout : Layout W X Y B F) (flex : Flexible P W X Y) (dvd : k ∣ n)
    (enough : ∀ i, v*k ≤ (F i).card)
    (stable : Stable R Y F (demands H E).card u (v*k)) :
    ∃ e : Draw (Record n k r), e.Spread (l : ℝ)⁻¹ ∧
      ∀ j, Ready D P (R ∪ P) W X Y (tickets (D \ (R ∪ P)) f ∪ e.value j) := by
  obtain ⟨e,cost,ok⟩ := supply.draw
  exact ⟨e,cost,fun j => h.ready (ok j) supply layout flex dvd enough stable⟩

end
end Designs.Resolvable.Patch
