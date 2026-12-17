module

public import ResolvableDesigns.PotentialRun

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {β : Type} [DecidableEq β] {p q : ℝ} {S : Finset β} {w : β → ℝ}

structure Chance (S : Finset β) (w : β → ℝ) : Prop where
  pos : ∀ x ∈ S, 0 < w x
  slack : ∑ x ∈ S, w x < 1

def Chance.draw (a : Chance S w) : Draw (Finset β) where
  Ω := Option S
  value u := u.elim ∅ fun x => {x.val}
  w u := u.elim (1-∑ x ∈ S, w x) fun x => w x.val
  pos u := by
    cases u with
    | none => exact sub_pos.mpr a.slack
    | some x => exact a.pos x.val x.property
  mass := by
    rw [Fintype.sum_option]
    change 1 - (∑ x ∈ S, w x) + (∑ x : S, w x.val) = 1
    rw [← sum_attach S w]
    simp

omit [DecidableEq β] in
theorem Chance.expectation (a : Chance S w) (g : Finset β → ℝ) :
    ∑ u, a.draw.w u * g (a.draw.value u) =
    (1-∑ x ∈ S, w x)*g ∅ + ∑ x ∈ S, w x * g {x} := by
  change ∑ u : Option S, _ = _
  rw [Fintype.sum_option,← sum_attach S (fun x => w x * g {x})]
  rfl

theorem Chance.test (a : Chance S w) (T : Finset β) :
    a.draw.prob (T ⊆ ·) = (if T ⊆ ∅ then 1-∑ x ∈ S, w x else 0)
      + ∑ x ∈ S, if T ⊆ {x} then w x else 0 := by
  have b := a.expectation (fun Z => if T ⊆ Z then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at b
  rw [Draw.prob,sum_filter]
  exact b

theorem Chance.spread (a : Chance S w) (hp : 0 ≤ p) (c : ∀ x ∈ S, w x ≤ p) :
    a.draw.Spread p := by
  intro T
  rcases T.eq_empty_or_nonempty with e|⟨x,hx⟩
  · subst T
    simp only [Draw.prob,empty_subset,filter_true,Draw.mass,card_empty,pow_zero,le_refl]
  rw [a.test,ite_eq_right (fun h => notMem_empty x (h hx)),zero_add]
  by_cases one : T = {x}
  · subst T
    by_cases h : x ∈ S
    · simpa [h] using c x h
    · simp [h,hp]
  · rw [sum_eq_zero (fun y _ => ite_eq_right ?_)]
    · exact pow_nonneg hp _
    · intro h
      have e := mem_singleton.mp (h hx)
      subst y
      exact one (Subset.antisymm h (singleton_subset_iff.mpr hx))

omit [DecidableEq β] in
theorem Chance.legal (a : Chance S w) (ok : Finset β → Prop)
    (init : ok ∅) (step : ∀ x ∈ S, ok {x}) : ∀ i, ok (a.draw.value i)
  | none => init
  | some x => step x.val x.property

end
end Designs.Resolvable.Nibble
