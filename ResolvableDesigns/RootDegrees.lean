module

public import ResolvableDesigns.ExtraLaw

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

theorem Roots.at_end {b : Fin l → Bool} {j : Fin q} (h : x ∈ R.ends u) :
    x ∈ R.choice f b j ↔ x ∈ (Job.attach (R.x u) (R.y u)).onRoots f (b u) j := by
  constructor
  · intro t
    obtain ⟨v,_,z⟩ := mem_biUnion.mp t
    have e : u = v := by
      by_contra ne
      exact disjoint_left.mp (R.apart u v ne) h ((Job.attach (R.x v) (R.y v)).roots_sub _ _ _ z)
    subst v
    exact z
  · exact fun t => mem_biUnion.mpr ⟨u,mem_univ _,t⟩

theorem Roots.at_choice {b : Fin l → Bool} {j : Fin q} (h : x ∈ R.ends u) :
    x ∈ R.choice f b j ↔ j = (if x = R.x u then f (leftTone (b u)) else f (rightTone (b u))) := by
  rw [Roots.at_end h,Job.onRoots]
  rcases (show x = R.x u ∨ x = R.y u from by simpa [Roots.ends] using h) with rfl|rfl
  · simp [R.ne u]
  · simp [(R.ne u).symm]

theorem Switches.root_degree (s : Switches R V B f D)
    (out : R.inside V) (h : x ∈ R.ends u) : Designs.degree D {x} = 1 := by
  obtain ⟨C,sub,go⟩ := s.play
  obtain ⟨c,a,e⟩ := go (fun _ => false)
  rw [← a.row_count x,e]
  let i := if x = R.x u then f (leftTone false) else f (rightTone false)
  suffices (univ.filter fun j => x ∈ (C ⊔ R.choice f (fun _ => false)) j) = {i} by
    rw [this,card_singleton]
  ext j
  have b : x ∉ C j := fun v => disjoint_left.mp (out u) (sub j v) h
  simp [b,Roots.at_choice h,i]

theorem Switches.degree (s : Switches R V B f D) (x : Fin n) :
    Designs.degree D {x} ≤ q := by
  obtain ⟨C,_,go⟩ := s.play
  obtain ⟨c,a,_⟩ := go (fun _ => false)
  rw [← a.row_count x]
  exact (card_filter_le _ _).trans_eq (by simp)

end
end Designs.Resolvable.Exchange
