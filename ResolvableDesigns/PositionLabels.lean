module

public import ResolvableDesigns.MaskScale
public import ResolvableDesigns.PartitionBound

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {n k q : ℕ} {U : Fin n → Finset (Fin q)} {V : Finset (Fin n)} {C : ℝ}
  {D : Family n k} {T R : Face n k} {x : Fin n} {i j : Fin q}

def through (D : Family n k) (x : Fin n) := D.filter fun T => x ∈ T.val

@[simp] theorem mem_through : T ∈ through D x ↔ T ∈ D ∧ x ∈ T.val := by simp [through]

def families (k : ℕ) (U : Fin n → Finset (Fin q)) :=
  (univ : Finset (Family n k)).filter fun D => ∀ x, (through D x).card = (U x).card

@[simp] theorem mem_families :
    D ∈ families k U ↔ ∀ x, (through D x).card = (U x).card := by simp [families]

/-- Distinguish the d(x) positions at x. -/
abbrev Labels (D : Family n k) (U : Fin n → Finset (Fin q)) :=
  ∀ x, (U x) ≃ (through D x)

theorem labels_card (h : D ∈ families k U) :
    Fintype.card (Labels D U) = multiplicity U := by
  unfold Labels multiplicity
  rw [Fintype.card_pi]
  apply prod_congr rfl
  intro x _
  let e : (U x) ≃ (through D x) := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,mem_families.mp h x])
  rw [Fintype.card_equiv e,Fintype.card_coe]

def slots (U : Fin n → Finset (Fin q)) := univ.filter fun c : Fin n × Fin q => c.2 ∈ U c.1

theorem slots_card (U : Fin n → Finset (Fin q)) : (slots U).card = total U := by
  rw [show (slots U).card = ∑ _ ∈ slots U, (1:ℕ) by simp,slots,sum_filter,
    Fintype.sum_prod_type]
  simp [total]

def tag (a : Labels D U) (T : Face n k) :=
  univ.filter fun c : Fin n × Fin q => ∃ h : c.2 ∈ U c.1, (a c.1 ⟨c.2,h⟩).val = T

@[simp] theorem mem_tag (a : Labels D U) :
    (x,i) ∈ tag a T ↔ ∃ h : i ∈ U x, (a x ⟨i,h⟩).val = T := by simp [tag]

theorem tag_point (a : Labels D U) (u : (x,i) ∈ tag a T) : x ∈ T.val := by
  obtain ⟨m,rfl⟩ := (mem_tag a).mp u
  exact (mem_through.mp (a x ⟨i,m⟩).property).2

theorem tag_project (a : Labels D U) (ht : T ∈ D) : (tag a T).image Prod.fst = T.val := by
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨⟨x,i⟩,u,rfl⟩
    exact tag_point a u
  · intro hx
    obtain ⟨i,e⟩ := (a x).surjective ⟨T,mem_through.mpr ⟨ht,hx⟩⟩
    exact ⟨(x,i.val),(mem_tag a).mpr ⟨i.property,congrArg Subtype.val e⟩,rfl⟩

end
end Designs.Resolvable.Omissions
