module

public import ResolvableDesigns.CycleParts
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype E] [Fintype F]
  {D m : ℕ} {G : Graph V E} {f g : E → ℤ} {c : ℤ}
variable {x y : V} {p q h : E → ℤ} {z : V → ℤ} {u : E ⊕ E ⊕ V → ℤ}
variable {P Q : V → E → ℤ}

theorem Parts.size_combine (p₁ : Parts G m c p P) (q₁ : Parts G m c q Q)
    (l : G.Low m) (pos : 0 ≤ c) (b : ∀ i, |h i| ≤ 2*c) :
    ∀ a i, |combine G P Q h a i| ≤ 2*((m+1:ℕ):ℤ)*c := by
  have e : 2*((m+1:ℕ):ℤ)*c = 2*m*c + 2*c := by push_cast;ring
  have k : 0 ≤ 2*(m:ℤ)*c := by positivity
  have d (x) (i) : |outgoing G h x i| ≤ 2*c := by
    unfold outgoing
    split
    · apply b
    simp;omega
  simp only [e]
  rintro ⟨_|_,x⟩ (i|i|y)
  · exact (abs_add_le _ _).trans (add_le_add (p₁.size x i) (d x i))
  · simp only [combine,stack,Sum.elim_inr,Sum.elim_inl,zero_sub,abs_neg]
    exact (d x i).trans (by omega)
  · simp only [combine,stack,Sum.elim_inr,abs_neg]
    exact (l.local_bound (by omega) (d x) y).trans (by linarith only [pos])
  · change |(0:ℤ)| ≤ _
    rw [abs_zero];omega
  · exact (q₁.size x i).trans (by omega)
  · change |(0:ℤ)| ≤ _
    rw [abs_zero];omega

theorem Parts.sum_combine (p₁ : Parts G m c p P) (q₁ : Parts G m c q Q)
    (a : ∀ i, p i+h i = f i) (b : ∀ i, q i-h i = g i)
    (d : ∀ x, -G.div h x = z x) :
    ∀ i, ∑ x, combine G P Q h x i = stack f g z i := by
  rintro (i|i|y)
  · simp [Fintype.sum_prod_type,combine,stack,sum_add_distrib,
      p₁.sum,recover,a]
  · simp [Fintype.sum_prod_type,combine,stack,sum_neg_distrib,
      q₁.sum,recover,sub_eq_add_neg,← b]
  · simp [Fintype.sum_prod_type,combine,stack,sum_neg_distrib,
      ← Graph.sum_div,recover,d]

theorem CycleLaw.double (r : CycleLaw G m) (l : G.Low m) : CycleLaw (layers G) (m+1) := by
  intro F c z b e
  let f := fun i => F (.inl i)
  let g := fun i => F (.inr (.inl i))
  let Z := fun x => F (.inr (.inr x))
  have eq : F = stack f g Z := by funext i;rcases i with i|i|x <;> rfl
  rw [eq] at e ⊢
  obtain ⟨p,q,h,p₀,q₀,h₀,u,v,a,k,d⟩ := separate (f := f) (g := g)
    (fun i => b (.inl i)) (fun i => b (.inr (.inl i))) e
  obtain ⟨P,p₁⟩ := r p c z p₀ u
  obtain ⟨Q,q₁⟩ := r q c z q₀ v
  exact ⟨combine G P Q h,p₁.closed_combine q₁ h,p₁.support_combine q₁ h,
    p₁.size_combine q₁ l z h₀,p₁.sum_combine q₁ a k d⟩

end
end Designs.Resolvable.Routing
