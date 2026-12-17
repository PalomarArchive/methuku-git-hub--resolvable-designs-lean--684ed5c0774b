module

public import ResolvableDesigns.MatrixSplitting
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing.Graph
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E]
variable {G : Graph V E} {s : Finset V} {x y v : V} {i : E} {f g l u : E → ℤ} {b : V → ℤ}
variable [Fintype V]
variable {a c : ℤ} {m : ℕ}

def crossing (G : Graph V E) (s : Finset V) :=
  univ.filter fun i => ¬(G.start i ∈ s ↔ G.stop i ∈ s)

def Expands (G : Graph V E) :=
  ∀ s : Finset V, min s.card (univ \ s).card ≤ (G.crossing s).card

omit [Fintype V] in
theorem cut_eq (G : Graph V E) (s : Finset V) (a : ℤ) :
    G.cut (fun _ => -a) (fun _ => a) s = (G.crossing s).card*a := by
  rw [cut,crossing,← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases u : G.start i ∈ s <;> by_cases v : G.stop i ∈ s <;> simp [u,v]

theorem Expands.route (g : G.Expands) (p : 0 ≤ c)
    (z : ∑ x, b x = 0) (bound : ∀ x, -c ≤ b x ∧ b x ≤ c) :
    ∃ f, (∀ i, -c ≤ f i ∧ f i ≤ c) ∧ G.div f = b := by
  apply integral (l := fun _ => -c) (u := fun _ => c) _ z (fun _ => by omega)
  intro s
  rw [cut_eq]
  have l : ∑ x ∈ s, b x ≤ (s.card:ℤ)*c :=
    (sum_le_sum fun x _ => (bound x).2).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have v : ((univ \ s).card:ℤ)*(-c) ≤ ∑ x ∈ univ \ s, b x := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x _ => (bound x).1
  have w := sum_sdiff (f := b) (subset_univ s)
  rw [z] at w
  rcases min_le_iff.mp (g s) with d|d
  · exact l.trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr d) p)
  · linarith only [v,w,mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr d) p]

omit [Fintype V] in
theorem sum_div {I : Type} [Fintype I] (G : Graph V E) (f : I → E → ℤ) (v : V) :
    G.div (fun j => ∑ i, f i j) v = ∑ i, G.div (f i) v := by
  simp only [div,sum_mul]
  rw [sum_comm]

end
end Designs.Resolvable.Routing.Graph
