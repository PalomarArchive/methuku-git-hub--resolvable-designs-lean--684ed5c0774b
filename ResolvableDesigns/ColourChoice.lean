module

public import ResolvableDesigns.ColourSaturation

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network Inputs
variable {n r h l : ℕ} {Ω V U : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K X Y : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r} {S : Source V Ω n r}
variable {m g : ℕ} {p : Fin n → Fin m} {D : Frame (Fin n) (Fin r)} {E : Labels U n r}
  {α β δ ε η : ℝ}
variable [Fintype U]
variable {s : Finset U} {A : U → Fin r} {u v : U} {y : Fin r}

/-- A valid partial assignment of private colours. The exclusions
include the marked board and all original indices in the same row. -/
structure Colours (E : Labels U n r) (X : Board n r) (q : Fin r → Fin l)
    (α : ℝ) (s : Finset U) (A : U → Fin r) : Prop where
  num : ∀ u ∈ s, q (A u) = q (E.y u)
  outside : ∀ u ∈ s, ∀ v, E.x u = E.x v → A u ≠ E.y v
  free : ∀ u ∈ s, E.x u ∉ X (A u)
  separate : ∀ u ∈ s, ∀ v ∈ s, E.x u = E.x v ∨ u ∈ E.other v → u ≠ v → A u ≠ A v
  cap : ∀ i, (uses s A i:ℝ) ≤ α*n

structure Legal (E : Labels U n r) (X : Board n r) (q : Fin r → Fin l)
    (α : ℝ) (s : Finset U) (A : U → Fin r) (u : U) (y : Fin r) : Prop where
  num : q y = q (E.y u)
  outside : ∀ v, E.x u = E.x v → y ≠ E.y v
  free : E.x u ∉ X y
  separate : ∀ v ∈ s, E.x u = E.x v ∨ u ∈ E.other v → y ≠ A v
  cap : (uses s A y:ℝ)+1 ≤ α*n

omit [Fintype U] in
theorem union_real {A : Type} [DecidableEq A] (s t : Finset A) :
    ((s ∪ t).card:ℝ) ≤ s.card + t.card := by exact_mod_cast card_union_le s t

omit [Fintype U] in
theorem avoid {A : Type} {s t : Finset A} (a : (t.card:ℝ) < s.card) :
    ∃ y ∈ s, y ∉ t := by
  by_contra h
  push Not at h
  exact a.not_ge (Nat.cast_le.mpr (card_le_card h))

theorem Colours.available (b : Colours E X q α s A) (u : U)
    (w : Width E X p q g δ) (d : 0 ≤ δ) (p : 32*δ ≤ α) (l : δ ≤ 1/16)
    (z : 2 ≤ α*n) (t : 16 ≤ g) :
    ∃ y, Legal E X q α s A u y := by
  let j := q (E.y u)
  let r := E.region q (E.x u) j
  let C := fibre q j
  let B := C.filter fun i => α*n < (uses s A i : ℝ)+1
  let M := univ.filter fun i => q i = j ∧ E.x u ∈ X i
  let D := (E.other u).image A
  have g₀ : (16:ℝ) ≤ g := by exact_mod_cast t
  have e : (B.card:ℝ) ≤ g/4 := saturated w b.num d _ p z
  have a : ((r.image A).card:ℝ) ≤ δ*g :=
    (Nat.cast_le.mpr card_image_le).trans (w.region _ _)
  have k : ((r.image E.y).card:ℝ) ≤ δ*g :=
    (Nat.cast_le.mpr card_image_le).trans (w.region _ _)
  have c : (D.card:ℝ) ≤ 4 := by exact_mod_cast (show D.card ≤ 4 from
    card_image_le.trans (E.small u))
  have m : (M.card:ℝ) ≤ δ*g := w.marked _ _
  have v : ((B ∪ M ∪ D ∪ r.image A ∪ r.image E.y).card:ℝ) < C.card := by
    have h : (g:ℝ) ≤ C.card := by exact_mod_cast (w.cols.size j).1
    linarith only [union_real B M,union_real (B ∪ M) D,union_real (B ∪ M ∪ D) (r.image A),
      union_real (B ∪ M ∪ D ∪ r.image A) (r.image E.y),m,h,c,e,a,k,g₀,
      mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) g)]
  obtain ⟨y,f,s⟩ := avoid v
  have i := in_fibre.mp f
  simp only [mem_union,not_or] at s
  obtain ⟨⟨⟨⟨h,o⟩,j'⟩,l⟩,m⟩ := s
  refine ⟨y,i,?_,fun e => o (mem_filter.mpr ⟨mem_univ _,i,e⟩),?_,
    le_of_not_gt fun e => h (mem_filter.mpr ⟨f,e⟩)⟩
  · intro v a e
    exact m (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,a.symm,e ▸ i⟩,e.symm⟩)
  · intro v p a e
    rcases a with a|a
    · exact l (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,a.symm,
        (b.num v p).symm.trans ((congrArg q e.symm).trans i)⟩,e.symm⟩)
    · exact j' (mem_image.mpr ⟨v,E.symm _ _ a,e.symm⟩)

end
end Designs.Resolvable.Layout
