module

public import ResolvableDesigns.PartitionCost

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} [Fintype X] [DecidableEq X]
  {S : Finset X} {P : Finset (Finset X)} {n k m M B : ℕ}

/-- An unordered partition of a finite set into unordered k-sets. -/
structure Parts (k : ℕ) (S : Finset X) (P : Finset (Finset X)) : Prop where
  size : ∀ A ∈ P, A.card = k
  sep : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B
  covers : P.biUnion id = S

def partitions (k : ℕ) (S : Finset X) :=
  (univ : Finset (Finset (Finset X))).filter (Parts k S)

@[simp] theorem mem_partitions : P ∈ partitions k S ↔ Parts k S P := by
  simp [partitions]

omit [Fintype X] in
theorem Parts.total (h : Parts k S P) : S.card = P.card*k := by
  rw [← h.covers,card_biUnion]
  · simp only [id_eq]
    rw [sum_congr rfl h.size,sum_const,smul_eq_mul]
  exact fun A ha B hb ne => h.sep A ha B hb ne

omit [Fintype X] in
theorem Parts.sub (h : Parts k S P) {A : Finset X} (ha : A ∈ P) : A ⊆ S := by
  rw [← h.covers]
  exact fun _ hx => mem_biUnion.mpr ⟨A,ha,hx⟩

def decode (b : (Fin m × Fin k) ≃ S) :=
  univ.image fun i => univ.image fun j => (b (i,j)).val

omit [Fintype X] in
theorem Parts.label (h : Parts k S P) (e : P.card = m) :
    ∃ b : (Fin m × Fin k) ≃ S, decode b = P := by
  let a : Fin m ≃ P := Fintype.equivOfCardEq (by simp [e])
  let r (i : Fin m) : Fin k ≃ (a i).val :=
    Fintype.equivOfCardEq (by simp [h.size _ (a i).property])
  let f : Fin m × Fin k → S := fun t =>
    ⟨(r t.1 t.2).val,h.sub (a t.1).property (r t.1 t.2).property⟩
  have su : Function.Surjective f := by
    intro x
    have v : x.val ∈ P.biUnion id := (congrArg (fun s => x.val ∈ s) h.covers).mpr x.property
    obtain ⟨A,ha,hx⟩ := mem_biUnion.mp v
    obtain ⟨i,t⟩ := a.surjective ⟨A,ha⟩
    have g : x.val ∈ (a i).val := by rw [t]; exact hx
    obtain ⟨j,u⟩ := (r i).surjective ⟨x.val,g⟩
    exact ⟨(i,j),Subtype.ext (congrArg (fun t : (a i).val => t.val) u)⟩
  let b := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨su,by simp [h.total,e]⟩)
  have t (i : Fin m) :
      (univ.image fun j => (b (i,j)).val) = (a i).val := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨j,_,rfl⟩
      exact (r i j).property
    · intro hx
      obtain ⟨j,u⟩ := (r i).surjective ⟨x,hx⟩
      exact ⟨j,mem_univ _,congrArg Subtype.val u⟩
  refine ⟨b,?_⟩
  ext A
  simp only [decode,t,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩; exact (a i).property
  · intro h
    obtain ⟨i,u⟩ := a.surjective ⟨A,h⟩
    exact ⟨i,congrArg Subtype.val u⟩

end
end Designs.Resolvable.Omissions
