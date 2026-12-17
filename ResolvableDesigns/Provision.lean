module

public import ResolvableDesigns.HoleSizes

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u v a d s l : ℕ} {z : Face n k × Fin r}
  {B W X F : Board n r} {D P : Family n k} {f : Colouring n k r}
  {z w m : ℕ} {p : ℝ}

/-- Bounds to establish on the spare cells and reserve before the design
is given. The allowed numbers of holes are z per row and w per column. -/
structure Provision (Y F : Board n r) (R : Family n k) (z w l : ℕ) : Prop where
  support : ∃ (b c u v a s d : ℕ) (A : Family n k) (p : ℝ),
    0 < b ∧ 0 < c ∧ 0 < l ∧ b + (z+z) ≤ u ∧ c+w ≤ v ∧
    (r*w+n*z)*k ≤ a*b ∧ r*w+n*z ≤ s*c ∧
    (∀ x y, x ≠ y → (both R x y).card ≤ d) ∧
    (∀ i x, l + (u + (v*k+a)*d) ≤ (link R Y x i).card) ∧
    (∀ T : Face n k, l + (s + k*u) ≤ (palette Y T).card) ∧
    (∀ i, v*k ≤ (F i).card) ∧
    Robust Y F R A p (r*w+n*z) u (v*k)

theorem Stable.weaken (stable : Stable R Y F m u v) {j : ℕ} (le : j ≤ m) :
    Stable R Y F j u v :=
  fun R' sub cut => stable R' sub (cut.trans le)

theorem Provision.supports (p : Provision Y F R z w l)
    (h : Initial D P R E B H f) (layout : Layout W X Y B F)
    (reg : ∀ x : Fin n, degree D {x} = r) (pd : P ⊆ D)
    (bal : ∀ x, row B x + degree P {x} + degree R {x} = r)
    (rows : ∀ x, row H x ≤ z) (cols : ∀ i, (H i).card ≤ w) :
    ∃ b c u v a s d, Supply H Y R E b c u v a s d l ∧
      (∀ i, v*k ≤ (F i).card) ∧ Stable R Y F (demands H E).card u (v*k) := by
  obtain ⟨b,c,u,v,a,s,d,A,t,hb,hc,hl,br,bc,rt,ct,pair,link,list,cap,rob⟩ := p.support
  have eq := h.holes_degree reg pd bal
  have le := demands_bound rob.block rows cols eq
  refine ⟨b,c,u,v,a,s,d,⟨h.dis,?_,?_,?_,hb,hc,hl,(Nat.mul_le_mul_right k le).trans rt,
    le.trans ct,pair,fun i x _ => link i x,fun T _ => list T⟩,cap,rob.stable.weaken le⟩
  · intro i
    rw [h.holes]
    exact (layout.spare i).mono_left sdiff_subset
  · intro x
    rw [task_row,eq]
    exact (Nat.add_le_add_left (Nat.add_le_add (rows x) (rows x)) b).trans br
  · intro i
    rw [task_col]
    exact (Nat.add_le_add_left (cols i) c).trans bc

end
end Designs.Resolvable.Patch
