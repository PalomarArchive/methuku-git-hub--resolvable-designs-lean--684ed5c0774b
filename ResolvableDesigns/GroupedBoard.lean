module

public import ResolvableDesigns.RichLists
import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Filter
variable {n k t g r : ℕ} {p σ γ δ : ℝ} {H : Fin g → Option Bool} {u : Fin g} {s : Bool}
  {U : Finset (Fin g)} {R : Family n k} {X : Fin n → Fin g} {I : Fin r → Fin g}
  {x : Fin n} {i j : Fin r} {T : Face n k}
variable {F : Family n k} {ν : ℝ} {v : ℕ}
open Omissions
variable {Z Y W : Board n r} {m : ℕ} {S : Finset (Fin r)} {τ : ℝ}
variable {A : Family n k}
variable {Q : Board n r}

/-- The spare board is a union of complete products of groups. -/
structure Grouped (g : ℕ) (p : ℝ) (W : Board n r) : Prop where
  witness : ∃ (X : Fin n → Fin g) (I : Fin r → Fin g) (J : Fin g → Finset (Fin g)),
    Sized X ∧ Sized I ∧ (∀ i x, x ∈ W i ↔ X x ∈ J (I i)) ∧
      (∀ j, ((J j).card:ℝ) ≤ 3*p*g) ∧
      ∀ j, ((univ.filter fun i => j ∈ J i).card:ℝ) ≤ 3*p*g

theorem Schema.grouped (h : Schema k R p σ τ H X I) (a : Sized X) (b : Sized I) :
    Grouped g p (lift H X I true ⊔ lift H X I false) := by
  let J := fun i => marks H true i ∪ marks H false i
  have l (i : Fin g) : ((J i).card:ℝ) ≤ 3*p*g := by
    have e (s : Bool) : ((marks H s i).card:ℝ)-g*p ≤ σ*g := by
      have z := h.pat.good s {i} (by simp;have := h.tol.block;omega)
      have v : joint H s {i} = marks H s i := by ext; simp
      simpa [v] using (abs_le.mp z).2
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    linarith only [e true,e false,mul_le_mul_of_nonneg_right h.tol.slack_le
      (Nat.cast_nonneg (α := ℝ) g),mul_nonneg h.tol.slack.le (Nat.cast_nonneg (α := ℝ) g)]
  refine ⟨X,I,J,a,b,fun i x => by simp [J,lift],l,?_⟩
  intro j
  have eq : (univ.filter fun i => j ∈ J i) = J j := by ext;simp [J,add_comm]
  rw [eq]
  exact l j

theorem Even.weaken (h : Even X σ) (z : σ ≤ τ) : Even X τ :=
  fun U => (h U).trans (mul_le_mul_of_nonneg_right z (by positivity))

def ArrayLaw (g n k t v : ℕ) (δ p τ : ℝ) : Prop :=
  Admissible n k t v → ∀ R : Family n k, Regular t δ R →
    ∃ Y Z Q : Board n (classes n k t v), Lists R Y Z Q p τ ∧ Grouped g p (Y ⊔ Z)

theorem arrays (hk : t ≤ k) (ht : 2 ≤ t) (hv : 1 ≤ v) (a : Accurate k p σ τ)
    (tiny : τ ≤ p^k/8192) (hg : 0 < g) (scale : 4*(k:ℝ)^2 ≤ σ*g)
    (pat : Pattern k p σ H) (hd : 0 < δ) (room : rowFactor k*δ ≤ p/2*classFactor k t) :
    ∀ᶠ n : ℕ in atTop, ArrayLaw g n k t v δ p τ := by
  have : NeZero g := ⟨hg.ne'⟩
  have gp : (0:ℝ) < g := Nat.cast_pos.mpr hg
  have e : 0 < min σ (1/(2*(g:ℝ))) := by have := a.slack;positivity
  filter_upwards [groups k t a.slack hd scale,colour_groups g e ht hk hv,quotas t hv hd a room]
    with n pts cols q adm R h
  obtain ⟨X,px,sx⟩ := pts R h
  obtain ⟨I,pi⟩ := cols
  have w : Schema k R p σ τ H X I :=
    ⟨hg,a,pat,px,pi.weaken (min_le_left _ _)⟩
  obtain ⟨Q,m⟩ := q adm R h _ w.margins
  exact ⟨_,_,Q,w.lists tiny m,w.grouped (sized hg sx) (sized hg (pi.weaken (min_le_right _ _)))⟩

end
end Designs.Resolvable.ArrayPlan
