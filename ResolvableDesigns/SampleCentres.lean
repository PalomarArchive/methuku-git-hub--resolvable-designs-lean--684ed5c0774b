module

public import ResolvableDesigns.CentralDraw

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

def CentreLaw (n k t h : ℕ) (δ ε : ℝ) :=
  ∀ {ι : Type} {r : ℕ} (J : Pattern ι n r) (K : Board n r) (S : Finset ι),
    Light J K S t h δ →
    ∀ F P : Family n k, IsPacking t P →
    (delta 1 P:ℝ) ≤ δ*(n:ℝ)^(t-1) → (delta 1 F:ℝ) ≤ δ*(n:ℝ)^(k-1) →
    ∃ b : Draw (Family n k), b.Spread (ε/(n:ℝ)^(k-t)) ∧
      ∀ i, Chosen J K S t ε F P (b.value i)

/-- The order of central blocks, their roots and possible colours can
all be fixed before the first random choice. -/
theorem centre_law (hk : t < k) (ht : 2 ≤ t) (h : ℕ) (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, CentreLaw n k t h δ ε := by
  have fk : (0:ℝ) < factor k := Nat.cast_pos.mpr (factor_pos _)
  have kp : 0 < k := by omega
  obtain ⟨δ,u,a,b,c,l⟩ := ((smaller ε he).and
    ((shrink (x := (factor k:ℝ)*(1+2*(auxCap k+2:ℝ)*2^k)) (by positivity) zero_lt_one).and
    ((shrink (x := (factor k:ℝ)*h*(1+k)+1) (by positivity) zero_lt_one).and
    ((shrink (x := (k:ℝ)*factor k) (by positivity) he).and
    (shrink (x := (auxCap k:ℝ)+1) (by positivity) he))))).exists
  refine ⟨δ,u.1,?_⟩
  filter_upwards [eventually_ge_atTop (2*k),Batches.enough ht u.1] with n big m ι r J K S g F P p z w
  have s : Setup t h (visits t n δ) δ F P :=
    ⟨u.1,hk,ht,big,m.2,rfl,z,w,by linarith only [a],by linarith only [b,u.1]⟩
  exact s.draw g p c l

end
end Designs.Resolvable.Centres
