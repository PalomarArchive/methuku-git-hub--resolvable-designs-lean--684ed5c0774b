module

public import ResolvableDesigns.GroupRealisation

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

theorem Placement.forced {L' : Fin l → Finset (Fin m)} {H' : Finset (Fin l × Fin m)}
    {a' : Plan m} (g : Placement L H ∅) (h : Placement L' H' ∅)
    (out : R.inside V) (k2 : 2 ≤ k)
    (t : D ⊆ (g.batch R a Y out).extra hk) (v : D ⊆ (h.batch R a' Y out).extra hk)
    (b : u ∈ requested R D) : g.loc u = h.loc u := by
  obtain ⟨T,m,e⟩ := mem_image.mp (mem_filter.mp b).2
  have z := (g.test_proper R a Y out t).point_count out hk m
  have d : 0 < (T.val ∩ V).card := by omega
  obtain ⟨x,xmem⟩ := card_pos.mp d
  by_contra ne
  exact disjoint_left.mp (Y.sep _ _ ne)
    (g.assignment_forced R a Y out (t m) e xmem)
    (h.assignment_forced R a' Y out (v m) e xmem)

theorem placement_cost (out : R.inside V) (k2 : 2 ≤ k)
    (d : Draw (Finset (Fin l × Fin m))) (s : d.Spread (48/(m:ℝ)))
    (g : ∀ z, Placement L (d.value z) ∅) (a : Plan m) (Y : Tiles k m V) (hk : 1 ≤ k)
    (D : Family n k) :
    (∑ z with D ⊆ ((g z).batch R a Y out).extra hk, d.w z) ≤
      (48/(m:ℝ))^(requested R D).card := by
  by_cases e : ∃ z, D ⊆ ((g z).batch R a Y out).extra hk
  · obtain ⟨i,t⟩ := e
    let f := fun u => (u,(g i).loc u)
    have inj : Function.Injective f := fun _ _ e => congrArg Prod.fst e
    have v := s ((requested R D).image f)
    rw [card_image_of_injective _ inj] at v
    apply le_trans _ v
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => (d.pos z).le)
    intro z h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro b hb
    obtain ⟨u,m,rfl⟩ := mem_image.mp hb
    exact (g z).loc_iff.mp ((g z).forced (g i) out k2 (mem_filter.mp h).2 t m)
  · rw [filter_false_of_mem (fun z _ v => e ⟨z,v⟩),sum_empty];positivity

end
end Designs.Resolvable.Exchange
