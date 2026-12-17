module

public import ResolvableDesigns.PlaceAllPaths

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network
variable {n r h l : ℕ} {Ω V U : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K X Y : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r}
variable {m g : ℕ} {p : Fin n → Fin m} {D : Frame (Fin n) (Fin r)} {E : Labels U n r}
  {α β δ ε η : ℝ}
variable {R : U → Finset (Fin r)} {s : Finset U} {W Z : Board n r}
open Inputs ArrayPlan
variable {t v k : ℕ} {u : ℝ}

/-- Assemble every index on the board, using the original frame only
through its two incidence bounds and the universal representation. -/
theorem from_list (w : Scales n r t g δ ε α β η)
    (s : ∀ i, Y i ⊆ X i) {c : ℤ}
    (p₀ : Classes g p) (q₀ : Classes g q)
    (v : Listed D (mark X) p q c g) (z : 526855*(c:ℝ) ≤ δ*g) :
    Select.Ready X Y 1028 (limit g) t η := by
  let θ : Target X Y := ⟨Y,s,fun _ => rfl,fun _ => rfl⟩
  let : Nonempty (Target X Y) := ⟨θ⟩
  obtain ⟨V,t,S,b⟩ := all_inputs s (near_self D q) (near_rect q) v (by decide : 6 ≤ 1028)
  obtain ⟨R⟩ := scheme θ b
  have l := local_width (R := R) b.bound p₀ q₀ v z
  obtain ⟨P,W,d⟩ := position l w
  exact d.endgame w (partner_bound q₀ v.near)
    (Scheme.all_choices (near_self D q) d.fit b)

theorem finite_plan {j : ℕ} (s : Admissible n k t v → Scales n (classes n k t v) t (2^j) δ ε α β η)
    (b : 526855*(price j u:ℝ) ≤ δ*(2^j:ℕ)) :
    Form (2^j) n k t v 1028 (limit (2^j)) u η := by
  intro _ adm X Y w a
  obtain ⟨l,m,p,q,D,e,f,z⟩ := rectangle_list w
  exact from_list (s adm) a e f z b

end
end Designs.Resolvable.Layout
