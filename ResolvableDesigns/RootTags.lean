module

public import ResolvableDesigns.SwitchLinear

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

abbrev Tag (n k l : ℕ) := Face n k ⊕ Fin l

def meets (R : Roots n l) (T : Face n k) (u : Fin l) := ∃ x ∈ R.ends u, x ∈ T.val

def tag (R : Roots n l) (T : Face n k) : Tag n k l :=
  if h : ∃ u, meets R T u then Sum.inr h.choose else Sum.inl T

theorem tag_pure (out : R.inside V) (v : T.val ⊆ V) : tag R T = Sum.inl T := by
  have n : ¬ ∃ u, meets R T u := by
    rintro ⟨u,x,a,b⟩
    exact disjoint_left.mp (out u) (v b) a
  rw [tag,dite_eq_right n]

theorem tag_left {R : Roots n l} (e : tag R T = Sum.inl U) : T = U := by
  unfold tag at e
  split at e
  · contradiction
  · exact Sum.inl.inj e

def rooted (V : Finset (Fin n)) (R : Roots n l) (T : Face n k) (u : Fin l) :=
  ∃ x ∈ R.ends u, x ∈ T.val ∧ T.val.erase x ⊆ V

theorem tag_root (out : R.inside V) (r : rooted V R T u) :
    tag R T = Sum.inr u := by
  obtain ⟨x,e,h,b⟩ := r
  have a : ∃ j, meets R T j := ⟨u,x,e,h⟩
  rw [tag,dite_eq_left a]
  obtain ⟨y,f,t⟩ := a.choose_spec
  have g : y = x := by
    by_contra ne
    exact disjoint_left.mp (out a.choose) (b (mem_erase.mpr ⟨ne,t⟩)) f
  subst y
  congr 1
  by_contra ne
  exact disjoint_left.mp (R.apart _ _ ne) f e

theorem inside_root (out : R.inside V) (r : rooted V R T u) :
    (T.val ∩ V).card + 1 = k := by
  obtain ⟨x,e,h,b⟩ := r
  have t : T.val ∩ V = T.val.erase x := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨s,v⟩ := mem_inter.mp hy
      exact mem_erase.mpr ⟨by rintro rfl;exact disjoint_left.mp (out u) v e,s⟩
    exact subset_inter (erase_subset _ _) b
  rw [t,card_erase_add_one h,T.property]

end
end Designs.Resolvable.Exchange
