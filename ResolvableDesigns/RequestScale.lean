module

public import ResolvableDesigns.PrimaryLoad

@[expose] public section
namespace Designs.Resolvable.Requests
open Finset
open scoped Classical
noncomputable section

open Batches Greedy Exchange
variable {ι : Type} {n k t q m r h H d : ℕ} {x : Fin n} {y : Fin r}
  {s S : Finset ι} {u v : ι} {K : Board n r} {F G D : Family n k}
  {a κ δ ε γ : ℝ}
variable {R : ι → Request n r} {c : Key r} {b : Bin r} {f : ι → ℕ} {j : ℕ}
variable {hr : q ≤ r} {J : Bin r → Task n r q}
open ArrayPlan Filter Real
open scoped Topology
variable {τ : ℝ} {v : ℕ}

/-- H and d bound the number of partners and the multiplicity of a
point-colour pair. Their values can be fixed after choosing γ. -/
structure Sparse (S : Finset ι) (R : ι → Request n r) (K : Board n r)
    (t H d : ℕ) (γ : ℝ) : Prop where
  mult : multiplicity S R d
  partners : ∀ y, (neighbours S R y).card ≤ H
  colours : ∀ y, ((colour S R y).card:ℝ) ≤ γ*n
  points : ∀ x, ((point S R x).card:ℝ) ≤ γ*(n:ℝ)^(t-1)
  locked : ∀ y, ((K y).card:ℝ) ≤ γ*n

structure Allowance (v q : ℕ) (κ ε δ τ γ : ℝ) : Prop where
  pos : 0 < τ
  cost : v*τ ≤ δ
  use : 12*q*(q+1:ℝ)*τ ≤ 1
  cols : (q+1:ℝ)*τ ≤ ε
  tiny : 0 < γ
  init : γ ≤ δ
  locks : 12*q*γ ≤ 1
  load : 8*γ ≤ τ*κ

theorem allowance (hv : 1 ≤ v) (hq : 2 ≤ q) (u : 0 < κ) (e : 0 < ε) (z : 0 < δ) :
    ∃ τ γ, Allowance v q κ ε δ τ γ := by
  obtain ⟨τ,b,l,c⟩ := ((smaller _ (div_pos z (show (0:ℝ) < v by positivity))).and
    ((shrink (x := 12*q*(q+1:ℝ)) (by positivity) zero_lt_one).and
      (shrink (x := (q:ℝ)+1) (by positivity) e))).exists
  have hp := b.1
  obtain ⟨γ,a,g,w⟩ := ((smaller _ z).and ((shrink (x := 12*(q:ℝ)) (by positivity)
    zero_lt_one).and (shrink (x := 8) (by norm_num) (mul_pos hp u)))).exists
  exact ⟨τ,γ,hp,(le_div_iff₀' (by positivity : (0:ℝ)<v)).mp b.2,l,c,a.1,a.2,g,w⟩

def loadCap (κ a : ℝ) (n : ℕ) := ⌊κ*(⌊a*n⌋₊:ℝ)⌋₊

theorem cap_lower (u : 0 < κ) (l : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 0 < loadCap κ a n ∧ κ*a*n/4 ≤ loadCap κ a n := by
  filter_upwards [Omissions.eventually_constant 2 l,
    Omissions.eventually_constant 4 (mul_pos u l)] with n g z
  have b := mul_le_mul_of_nonneg_left (round_half g).2.1 u.le
  obtain ⟨f,w,_⟩ := round_half (by linarith only [z,b] : 2 ≤ κ*⌊a*n⌋₊)
  exact ⟨f,by unfold loadCap;linarith only [b,w]⟩

theorem choose_size (H d : ℕ) (h : 0 < τ) :
    ∃ a : ℝ, 0 < a ∧ 8*a ≤ 1 ∧ (H:ℝ)*(2*d+1)*a ≤ τ/2 := by
  obtain ⟨a,l,w⟩ := ((smaller _ (by norm_num : (0:ℝ)<1/8)).and
    (shrink (x := H*(2*d+1:ℝ)+1) (by positivity) (half_pos h))).exists
  exact ⟨a,l.1,by linarith only [l.2],by linarith only [l.1,w]⟩

end
end Designs.Resolvable.Requests
