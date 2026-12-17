module

public import ResolvableDesigns.LayerGraph
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype E] [Fintype F]
  {D m : ℕ} {G : Graph V E} {f g : E → ℤ} {c : ℤ}
variable {A B : I → V} {w u : I → ℤ} {d : ℤ}
variable {a b : I → Bool × V}

def turn (z : Bool × V) (p q : ℤ) (x : V) :=
  (if z.1 then -p else q) * unit z.2 x

def vertical (z u : Bool × V) (p q : ℤ) (x : V) := turn z p q x - turn u p q x

omit [Fintype V] in
theorem turn_lower (z : Bool × V) (p q : ℤ) (x : V) :
    p*unit z.2 x + turn z p q x = (p+q)*unit z (false,x) := by
  rcases z with ⟨_|_,z⟩ <;> simp [turn,unit] <;> split_ifs <;> omega

omit [Fintype V] in
theorem turn_upper (z : Bool × V) (p q : ℤ) (x : V) :
    q*unit z.2 x - turn z p q x = (p+q)*unit z (true,x) := by
  rcases z with ⟨_|_,z⟩ <;> simp [turn,unit]
  split_ifs <;> omega

omit [Fintype V] in
theorem turn_le (z : Bool × V) {p q : ℤ} (l : 0 ≤ p) (r : 0 ≤ q) (x : V) :
    |turn z p q x| ≤ (p+q)*unit z.2 x := by
  unfold turn unit
  split_ifs <;> simp [abs_of_nonneg l,abs_of_nonneg r] <;> omega

omit [Fintype V] in
theorem vertical_bound (z u : Bool × V) {p q : ℤ} (l : 0 ≤ p) (r : 0 ≤ q) (x : V) :
    |vertical z u p q x| ≤ (p+q)*unit z.2 x + (p+q)*unit u.2 x :=
  (abs_sub _ _).trans (add_le_add (turn_le z l r _) (turn_le u l r _))

theorem vertical_size (z u : Bool × V) {p q : ℤ} (l : 0 ≤ p) (r : 0 ≤ q) :
    ∑ x, |vertical z u p q x| ≤ 2*(p+q) := by
  apply (sum_le_sum fun x _ => vertical_bound z u l r x).trans
  simp [unit,sum_add_distrib,mul_ite,sum_ite_eq',two_mul]

omit [Fintype V] in
theorem vertical_load (t : Traffic a b w d) {v : I → ℤ}
    (e : ∀ i, u i + v i = w i) (l : ∀ i, 0 ≤ u i) (r : ∀ i, 0 ≤ v i) (x : V) :
    ∑ i, |vertical (a i) (b i) (u i) (v i) x| ≤ 4*d := by
  apply (sum_le_sum fun i _ => vertical_bound (a i) (b i) (l i) (r i) x).trans
  simp only [e,sum_add_distrib]
  rw [show 4*d = 2*d+2*d by omega]
  exact add_le_add (t.project.2.1 x) (t.project.2.2 x)

end
end Designs.Resolvable.Routing
