module

public import ResolvableDesigns.GroupedBoard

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

def tolerance (k : ℕ) (p : ℝ) : ℝ := p^k/8192

def mesh (k : ℕ) (p : ℝ) := tolerance k p*(p^k)^2/(64*(k+4))

def radius (k : ℕ) (p : ℝ) := mesh k p/(2*k)

theorem tol_bounds (hp : 0 < p) (small : 2*p < 1) (k : ℕ) :
    0 < tolerance k p ∧ tolerance k p ≤ 1/2 := by
  unfold tolerance
  exact ⟨by positivity,by linarith only [(pow_le_one₀ hp.le (by linarith : p ≤ 1) : p^k ≤ 1)]⟩

theorem precision (hk : 2 ≤ k) (hp : 0 < p) (small : 2*p < 1) :
    Accurate k p (mesh k p) (tolerance k p) := by
  obtain ⟨a,b⟩ := tol_bounds hp small k
  have z : (p^k)^2 ≤ p := by
    rw [← pow_mul]
    exact (pow_le_pow_of_le_one hp.le (by linarith)
      (show 1 ≤ k*2 by omega)).trans_eq (pow_one _)
  refine ⟨hk,hp,small,a,b,by unfold mesh;positivity,?_,?_⟩
  · unfold mesh
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left z a.le,mul_pos a hp,
      (by positivity : 0 ≤ tolerance k p*p*k)]
  · unfold mesh
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [show 0 ≤ ((k:ℝ)+4)*(tolerance k p*(p^k)^2) by positivity]

theorem radius_bounds (hk : 2 ≤ k) (hp : 0 < p) (small : 2*p < 1) :
    0 < radius k p ∧ radius k p ≤ 1 ∧ 2*radius k p*k ≤ mesh k p := by
  have a := precision hk hp small
  have b := a.slack
  have e : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold radius
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith [a.slack_le]),?_⟩
  exact le_of_eq (by field_simp)

structure Grid (k g : ℕ) (p : ℝ) : Prop where
  pos : 0 < g
  scale : 4*(k:ℝ)^2 ≤ mesh k p*g
  cut : 8*((k:ℝ)+1)*g^k ≤ exp ((radius k p)^2*g)

theorem grids (hk : 2 ≤ k) (hp : 0 < p) (small : 2*p < 1) :
    ∀ᶠ g : ℕ in atTop, Grid k g p := by
  have z := (precision hk hp small).slack
  have l := (radius_bounds hk hp small).1
  filter_upwards [eventually_ge_atTop 1,eventually_constant (4*(k:ℝ)^2) z,
    large_cut (8*((k:ℝ)+1)) k (sq_pos_of_pos l)] with g a b c
  exact ⟨a,b,c⟩

/-- The two sets of spare cells. The group sizes lie between half and
twice the average. The errors are uniform over the choice of reserve. -/
theorem spare_arrays (hk : t ≤ k) (ht : 2 ≤ t) (hv : 1 ≤ v) (hp : 0 < p)
    (small : 2*p < 1) (z : Grid k g p) (hd : 0 < δ)
    (room : rowFactor k*δ ≤ p/2*classFactor k t) :
    ∀ᶠ n : ℕ in atTop, ArrayLaw g n k t v δ p (tolerance k p) := by
  obtain ⟨a,b,c⟩ := radius_bounds (ht.trans hk) hp small
  obtain ⟨H,e⟩ := pattern (by omega : 1 ≤ k) hp small z.pos a b c z.cut
  exact arrays hk ht hv (precision (ht.trans hk) hp small) le_rfl z.pos z.scale e hd room

end
end Designs.Resolvable.ArrayPlan
