module

public import ResolvableDesigns.RootVisits
public import ResolvableDesigns.PrefixWeights

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

variable {Ω ι α : Type} [DecidableEq ι] [DecidableEq α] {n k : ℕ}

def tagged (i : ι) (S : Finset α) : Finset (ι × α) := S.image (Prod.mk i)

def points (A : Finset ι) (V : ι → Finset α) := A.biUnion fun i => tagged i (V i)

theorem tagged_mem {i : ι} {S : Finset α} {j : ι} {y : α} :
    (j,y) ∈ tagged i S ↔ j = i ∧ y ∈ S := by
  simp [tagged,eq_comm,and_comm]

theorem points_mem {A : Finset ι} {V : ι → Finset α} {i : ι} {y : α} :
    (i,y) ∈ points A V ↔ i ∈ A ∧ y ∈ V i := by
  simp [points,tagged_mem]

theorem fresh_count {A : Finset ι} {i : ι} (hi : i ∈ A)
    (V : ι → Finset α) (T : Finset α) :
    (tagged i T \ points A V).card = (T \ V i).card := by
  have e : tagged i T \ points A V = tagged i (T \ V i) := by
    ext ⟨j,y⟩
    simp only [mem_sdiff,tagged_mem,points_mem]
    by_cases h : j = i
    · simp [h,hi]
    · simp [h]
  rw [e,tagged,card_image_of_injective _ (by intro x y e; exact congrArg Prod.snd e)]

def required (B : ι → Finset (Fin n)) (T : Face n k) (i : ι) :=
  tagged i (T.val \ B i)

/-- The uncoloured spread estimate before conditioning on the retained histories.
Here p is the individual block cost inside a given batch. -/
theorem spread (G : Finset Ω) (w : Ω → ℝ) (hw : ∀ x ∈ G, 0 ≤ w x)
    (D : Ω → Finset (Face n k × ι)) (A : Finset ι) (B : ι → Finset (Fin n))
    (V : Ω → ι → Finset (Fin n))
    (legal : ∀ x ∈ G, ∀ z ∈ D x, z.2 ∈ slots A B z.1.val ∧ z.1.val \ B z.2 ⊆ V x z.2)
    {a p b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (fixed : ∀ H, (∑ x ∈ G with H ⊆ D x, w x) ≤ p^H.card * a^(need (required B) H).card)
    (visits : ∀ x ∈ G, Visits k A B (V x) a b c) (T : Family n k) :
    (∑ x ∈ G with T ⊆ (D x).image Prod.fst, w x) ≤
      (p * (2^k * a^k * b + k * (2^(k-1) * a^(k-1) * c)))^T.card := by
  refine batch_spread G w hw D (fun y => slots A B y.val) (required B) (fun x => points A (V x))
    ?_ ha ha' hp (by positivity) fixed ?_ T
  · intro x hx z hz
    obtain ⟨hi,sub⟩ := legal x hx z hz
    refine ⟨hi,?_⟩
    rintro ⟨i,y⟩ h
    obtain ⟨rfl,hy⟩ := tagged_mem.mp h
    exact points_mem.mpr ⟨(mem_filter.mp hi).1,sub hy⟩
  · intro x hx y
    apply le_trans _ ((visits x hx).bound ha y.val y.property)
    exact le_of_eq (sum_congr rfl fun i hi =>
      congrArg (fun m : ℕ => a^m) (fresh_count (mem_filter.mp hi).1 _ _))

end
end Designs.Resolvable.Batches
