module

public import ResolvableDesigns.ReserveFrequency

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Filter
variable {n k t g r : ℕ} {p σ γ δ : ℝ} {H : Fin g → Option Bool} {u : Fin g} {s : Bool}
  {U : Finset (Fin g)} {R : Family n k} {X : Fin n → Fin g} {I : Fin r → Fin g}
  {x : Fin n} {i j : Fin r} {T : Face n k}

def internal (R : Family n k) (V : Finset (Fin n)) := R.filter fun T => T.val ⊆ V

def through (R : Family n k) (x : Fin n) (V : Finset (Fin n)) :=
  R.filter fun T => x ∈ T.val ∧ T.val.erase x ⊆ V

abbrev Tests (n g : ℕ) := (Option (Fin n) ⊕ Bool) × Finset (Fin g)

def bad (R : Family n k) (γ σ : ℝ) (a : Tests n g) (X : Fin n → Fin g) :=
  let U := a.2
  let V := pre X U
  match a.1 with
  | .inl none => 2*γ*n ≤ |(V.card:ℝ)-n*ratio U|
  | .inl (some x) => σ*degree R {x} ≤
      |((through R x V).card:ℝ)-degree R {x}*(ratio U)^(k-1)|
  | .inr true => σ*R.card ≤ |((internal R V).card:ℝ)-R.card*(ratio U)^k|
  | .inr false => σ*R.card ≤ |(weight R V:ℝ)-(R.card*k:ℕ)*ratio U|

structure Suitable (t : ℕ) (R : Family n k) (γ σ : ℝ) : Prop where
  hn : 0 < n
  ht : 2 ≤ t
  hk : t ≤ k
  pack : IsPacking t R
  pos : 0 < γ
  small : γ ≤ 1
  point : 2*γ ≤ σ
  dx : 0 < delta 1 R
  total : 2*γ*n*delta 1 R ≤ σ*R.card
  link : ∀ x : Fin n, 2*γ*n*(n:ℝ)^(t-2) ≤ σ*degree R {x}

theorem Suitable.tail [NeZero g] (h : Suitable t R γ σ) (a : Tests n g) :
    (labels g n).prob (bad R γ σ a) ≤ 2*exp (-(γ^2*n)) := by
  have hn := h.hn
  rcases a with ⟨(z|z),U⟩
  · cases z with
    | none => exact pre_tail U h.pos h.small le_rfl n
    | some x =>
      have v (T : Face n k) (u : T ∈ star R x) : (Sampling.erased x T).card = k-1 := by
        rw [Sampling.erased,card_erase_of_mem (mem_filter.mp u).2,T.property]
      have e := hit_tail v U (star_frequency h.ht h.hk h.pack x) (by positivity)
        h.pos h.small (by rw [Nat.cast_pow];exact h.link x : 2*γ*n*((n^(t-2):ℕ):ℝ) ≤ σ*degree R {x})
      rw [star_size] at e
      unfold bad
      simp only [through,link_eq]
      exact e
  · cases z with
    | true =>
      have e := hit_tail (S := fun T : Face n k => T.val) (fun T _ => T.property)
        U (block_frequency R) h.dx h.pos h.small h.total
      unfold bad
      simp only [internal,incident_eq]
      exact e
    | false =>
      have e := hit_tail (S := fun z : Face n k × Fin n => {z.2})
        (fun z _ => card_singleton _) U (weight_frequency R) h.dx h.pos h.small h.total
      rw [flag_size,pow_one] at e
      unfold bad
      simp only [weight_hits]
      exact e

end
end Designs.Resolvable.ArrayPlan
