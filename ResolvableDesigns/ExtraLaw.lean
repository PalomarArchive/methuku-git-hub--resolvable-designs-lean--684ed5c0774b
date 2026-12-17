module

public import ResolvableDesigns.JointCost
public import ResolvableDesigns.CoreLaw
public import ResolvableDesigns.TileSwitch

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q l d : ℕ} {V : Finset (Fin n)} {R : Roots n l}
  {x : Fin n} {u : Fin l} {T : Face n k} {A : Face n (2*k)}
  {B D : Family n k} {G : Family n (2*k)} {ε η β ρ : ℝ}
  {a : Plan m} {L : Fin l → Finset (Fin m)} {H : Finset (Fin l × Fin m)}
  {f : Fin 3 → Fin q} {U : Face n k} {C : Board n q}
  {Y : Tiles k m V} {hk : 1 ≤ k} {i j : Fin m}

/-- All choices are made on the very same blocks and the same internal board. -/
structure Switches (R : Roots n l) (V : Finset (Fin n)) (B : Family n k) (f : Fin 3 → Fin q)
    (D : Family n k) : Prop where
  linear : IsPacking 2 D
  safe : Disjoint D B
  kind : ∀ T ∈ D, T.val ⊆ V ∨ ∃ u, rooted V R T u
  play : ∃ C, (∀ j, C j ⊆ V) ∧ R.switches f D C

def charge (R : Roots n l) (V : Finset (Fin n)) (m : ℕ) (G : Family n (2*k))
    (E : Family n k) :=
  if realised R V E G then (48/(m:ℝ))^(requested R E).card else 0

theorem sample_extra (out : R.inside V) (k2 : 2 ≤ k) (hm : 48 ≤ m)
    (hl : 48*l ≤ m) (v : GoodGround m R B V G) (s : Y.Selected hk G B)
    (linear : IsPacking 2 D) (dis : Disjoint D B) (core : Y.Core f D C) :
    ∃ e : Draw (Family n k), (∀ E, e.prob (E ⊆ ·) ≤ charge R V m G E) ∧
      ∀ z, Switches R V B f (D ∪ e.value z) := by
  obtain ⟨a,d,t,p⟩ := core.switches_small R out k2 _ hm hl (s.bound v)
  choose g b using p
  let e : Draw (Family n k) := {
    Ω := d.Ω
    w := d.w
    pos := d.pos
    mass := d.mass
    value := fun z => ((g z).batch R a Y out).extra hk }
  refine ⟨e,?_,?_⟩
  · intro E
    unfold charge
    split
    · exact placement_cost out k2 d t g a Y hk E
    · next ne =>
        rw [Draw.prob,filter_false_of_mem (fun z _ u => ne
          ((g z).realise R a Y out s u)),sum_empty]
  · intro z
    refine ⟨core.linear ((g z).batch R a Y out) rfl ((g z).outside R a out) linear hk,
      disjoint_union_left.mpr ⟨dis,(g z).safe R a Y out s ?_⟩,?_,
      ⟨C \ ((g z).batch R a Y out).fixed f,fun j => sdiff_subset.trans (core.cells j),b z⟩⟩
    · exact fun u => sdiff_subset_sdiff (subset_univ _) Subset.rfl
    · intro T h
      exact (mem_union.mp h).elim (fun x => Or.inl (core.internal T x))
        ((g z).kind R a Y out)

end
end Designs.Resolvable.Exchange
