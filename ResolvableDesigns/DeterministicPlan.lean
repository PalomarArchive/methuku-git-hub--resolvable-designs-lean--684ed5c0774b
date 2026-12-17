module

public import ResolvableDesigns.SampleCentres

@[expose] public section
namespace Designs.Resolvable.Centres
open Finset
open scoped Classical
noncomputable section

open Greedy Batches Filter
variable {ι : Type} {n k t v m r j h : ℕ}
  {x y : Fin n} {z : Fin r} {S U : Finset ι} {i l : ι} {K : Board n r} {F G P C : Family n k}
  {δ γ ε η : ℝ} {T : Face n k} {f : ι → Face n k}
variable {J : Pattern ι n r}
open ArrayPlan Requests
variable {X Y : Board n r} {p : ℝ} {H d g : ℕ}

/-- Finite combinatorial problem left after removing all sampling.
J specifies the central blocks by their roots and sets of at most h
colours. A realization supplies the other points of these blocks.
The same requests must then work for every target rearrangement. -/
def PlanExists (X Y : Board n r) (k t h H d : ℕ) (δ γ : ℝ) :=
  ∃ (ι : Type) (J : Pattern ι n r) (K : Board n r) (S : Finset ι),
    Light J K S t h δ ∧
    ∀ (C : Family n k) (f : ι → Face n k), Realization J K S C f →
      Arrangement C X Y t H d γ

def Plans (g n k t v h H d : ℕ) (p δ γ : ℝ) :=
  k ∣ n → Admissible n k t v →
    ∀ X Y : Board n (classes n k t v), Grouped g p X → (∀ i, Y i ⊆ X i) →
      PlanExists X Y k t h H d δ γ

def Deterministic : Prop :=
  ∀ k t v : ℕ, k > t → 2 ≤ t → 1 ≤ v → ∀ γ : ℝ, 0 < γ →
    ∃ h : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ (g H d : ℕ) (p : ℝ), 0 < p ∧ 2*p < 1 ∧ 4*p ≤ γ ∧ Grid k g p ∧
      ∀ᶠ n : ℕ in atTop, Plans g n k t v h H d p δ γ

theorem Plans.central (a : Plans g n k t v h H d p δ γ)
    (b : CentreLaw n k t h δ γ) : CentralLaw g n k t v H d p δ γ := by
  intro dvd adm F P pack _ low host X Y grp sub
  obtain ⟨ι,J,K,S,light,ok⟩ := a dvd adm X Y grp sub
  obtain ⟨u,c,z⟩ := b J K S light F P pack low host
  refine ⟨u,c,?_⟩
  intro i
  obtain ⟨f,s⟩ := (z i).placed
  exact ⟨(z i).pack,(z i).prev,(z i).safe,(z i).degree,ok _ f s⟩

theorem Deterministic.central (step : Deterministic) : CentralConstruction := by
  intro k t v hk ht hv γ e
  obtain ⟨h,a⟩ := step k t v hk ht hv γ e
  obtain ⟨δ,z,b⟩ := centre_law hk ht h e
  obtain ⟨g,H,d,p,l,w,u,c,g₁⟩ := a δ z
  refine ⟨g,H,d,p,δ,l,w,u,c,z,?_⟩
  filter_upwards [g₁,b] with n s v
  exact s.central v

theorem proposition_of_deterministic (step : Deterministic) : PropositionTwo :=
  proposition_of_central step.central

end
end Designs.Resolvable.Centres
