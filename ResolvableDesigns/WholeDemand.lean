module

public import ResolvableDesigns.AllCells

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network Inputs
variable {n r h l : ℕ} {Ω V U : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K X Y : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r} {S : Source V Ω n r}
variable [Fintype V]
namespace Scheme
variable {R : Scheme S}
variable {P : R.Index → Wire n r}

def fee (P : R.Index → Wire n r) (c : Cell n r) :=
  (R.D c).cost c.2 (paths P c) (extra P c)

theorem fee_bound (P : R.Index → Wire n r) (y : Fin r) :
    (∑ c, fee P c) y ≤ 1027 * R.labels.demand P y := by
  rw [Labels.demand,Fintype.sum_sigma,Finset.sum_apply,Finset.sum_apply,mul_sum]
  refine sum_le_sum fun c _ => ?_
  have a := Diagram.bill (R.ok c) c.2 (paths P c) (extra P c) y
  rw [Fintype.sum_sum_type]
  exact a

theorem sender_bound (P : R.Index → Wire n r) :
    S.charge (initial P) ≤ R.labels.demand P := by
  let f := R.labels.bundle P
  have p : ∀ i, 0 ≤ f i := fun j =>
    add_nonneg (Diagram.tick_nonneg _) (Diagram.tick_nonneg _)
  have u := sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image R.incoming)) (fun j _ _ => p j)
  rw [sum_image R.inc_inj.injOn] at u
  exact u

theorem overall (P : R.Index → Wire n r) :
    S.charge (initial P) + (∑ c, fee P c) ≤ fun y => 1028 * R.labels.demand P y := by
  intro y
  change _ + _ ≤ 1028 * R.labels.demand P y
  apply (add_le_add (show S.charge (initial P) y ≤ R.labels.demand P y from sender_bound P y)
    (fee_bound P y)).trans
  omega

theorem all_choices [Nonempty Ω] (t : ∀ i, Near L q i i)
    (z : R.labels.Placed P q K)
    {N : Sheet n r} (s : S.Feeds q L 1028 a (fun _ => M) N) :
    Fresh K L 1028 (fun ω => a ω + R.labels.total P)
      (fun y => 1028 * R.labels.demand P y) := by
  have u := s.send _ _ (from_source z)
  have v (c : Cell n r) : Fresh K L 1028 (fun ω => receiver P c ω) (fee P c) :=
    Diagram.connect (R.ok c) (from_cell z t c) le_rfl
  have w := Fresh.sum (S := univ) (fun i _ => v i)
  exact (u.add w).trans (fun ω => by rw [add_assoc,all_cells z.good]) (overall P)

end Scheme

end
end Designs.Resolvable.Layout
