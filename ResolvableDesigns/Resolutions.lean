module

public import OrdinaryDesigns.Shared

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t h : ℕ}

/-- A partition of the point set into blocks. -/
def Parallel (C : Family n k) : Prop :=
  ∀ x : Fin n, degree C {x} = 1

/-- The classes are unlabelled. Their union is D, with no block used twice. -/
def Resolution (D : Family n k) (R : Finset (Family n k)) : Prop :=
  (∀ C ∈ R, Parallel C) ∧ (R : Set (Family n k)).Pairwise Disjoint ∧ R.biUnion id = D

def resolutionCount (D : Family n k) : ℕ :=
  (univ.filter fun R => Resolution D R).card

def ResolvableDesign (t v : ℕ) (D : Family n k) : Prop :=
  IsDesign t v D ∧ ∃ R, Resolution D R

/-- Paper II, Section 2.2. Membership requires the conclusion for every completion. -/
def forcing (t v J : ℕ) (goal : Family n k → Prop) : Set (Family n k) :=
  {Q | IsPacking t Q ∧ J * delta (t-1) Q ≤ n ∧
    ∀ D, IsDesign t v D → Q ⊆ D → goal D}

theorem forcing_success {a : Schedule h} {J : ℕ} {goal : Stage a → Family n k → Prop}
    {Φ : Rules n k a} {w : History n k}
    (s : Success t a (fun i => ContainsPacking (forcing t (step a i) J (goal i))) Φ w) :
    Success t a goal Φ w := by
  obtain ⟨r, τ, ok, pair⟩ := s
  refine ⟨r, τ, ?_, pair⟩
  intro i
  obtain ⟨des, sub, Q, hQ, contained⟩ := ok i
  exact ⟨des, sub, hQ.2.2 _ des contained⟩

/-- The only mathematical input from Paper I is the unmodified Prescribing.
For each schedule the target can prescribe any property of every completion. -/
def ApplyForcing : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    ∃ J : ℕ, J ≥ 2 ∧ ∀ K u : ℕ, K ≥ 1 → u ≥ 1 →
      ∃ n₀ : ℕ, n₀ ≥ k ∧ ∀ n ≥ n₀,
        ∀ a : Schedule h, Valid n k t a →
        ∀ F : Family n k, J * K * delta t F ≤ B n k t →
        ∀ goal : Stage a → Family n k → Prop,
        (∀ i, PackingHyp t J K (forcing t (step a i) J (goal i))) →
        ∃ Φ : Rules n k a, Except u F (Success t a goal Φ)

theorem apply_forcing (lemmaI2 : Prescribing) : ApplyForcing := by
  intro k t h hkt ht hh
  obtain ⟨J, hj, l⟩ := lemmaI2 k t h hkt ht hh
  refine ⟨J, hj, ?_⟩
  intro K u hk hu
  obtain ⟨n₀, hn₀, ok⟩ := l K u hk hu
  refine ⟨n₀, hn₀, ?_⟩
  intro n hn a va F hf goal hp
  obtain ⟨Φ, Z, sub, bnd, good⟩ :=
    ok n hn a va F hf (fun i => forcing t (step a i) J (goal i)) hp
  exact ⟨Φ, Z, sub, bnd, fun w hw hz => forcing_success (good w hw hz)⟩

end
end Designs.Resolvable
