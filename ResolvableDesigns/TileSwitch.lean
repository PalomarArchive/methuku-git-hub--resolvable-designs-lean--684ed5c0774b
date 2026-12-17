module

public import ResolvableDesigns.TileCore
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

variable {n k r m : ℕ}
  {l : ℕ} {V : Finset (Fin n)}
  {L : Fin l → Finset (Fin m)} {G : Finset (Fin l × Fin m)}
  {D : Family n k} {C : Board n r} {f : Fin 3 → Fin r}
  {T : Tiles k m V} {a : Plan m} {z : ℕ}
open Greedy

/-- A prescribed pair can exclude some tiles. The exclusions must be
small before we know which tiles are active. -/
theorem Tiles.Core.switches (h : T.Core f D C) (R : Roots n l) (out : R.inside V)
    (hk : 2 ≤ k) (blocked : Fin l → Finset (Fin m)) (hz : 0 < z)
    (supply : ∀ u, 12*(z+l+(blocked u).card) ≤ m) :
    ∃ (a : Plan m) (d : Draw (Finset (Fin l × Fin m))),
      d.Spread (z : ℝ)⁻¹ ∧ ∀ i,
      ∃ g : Placement (fun u => active a \ blocked u) (d.value i) ∅,
        let A := g.batch R a T out
        R.switches f (D ∪ A.extra (by omega)) (C \ A.fixed f) := by
  obtain ⟨a,ok,enough⟩ := many_active (T.possible f D C) h.many
  let L := fun u => active a \ blocked u
  have many (u : Fin l) : z+l ≤ (L u).card := by
    have p := supply u
    have q : (active a).card ≤ (L u).card + (blocked u).card := card_le_card_sdiff_add_card
    omega
  obtain ⟨d,b,s⟩ := placement L hz many
  exact ⟨a,d,b,fun i => ⟨s i,h.resolve R out (by omega) hk (s i)
    (fun _ => sdiff_subset) ok⟩⟩

theorem Tiles.Core.switches_small (h : T.Core f D C) (R : Roots n l) (out : R.inside V)
    (hk : 2 ≤ k) (blocked : Fin l → Finset (Fin m)) (hm : 48 ≤ m)
    (hl : 48*l ≤ m) (small : ∀ u, 48*(blocked u).card ≤ m) :
    ∃ (a : Plan m) (d : Draw (Finset (Fin l × Fin m))),
      d.Spread (48/(m : ℝ)) ∧ ∀ i,
      ∃ g : Placement (fun u => active a \ blocked u) (d.value i) ∅,
        let A := g.batch R a T out
        R.switches f (D ∪ A.extra (by omega)) (C \ A.fixed f) := by
  let w := m/24
  have hp : 0 < w := by unfold w;omega
  obtain ⟨a,d,b,ok⟩ := h.switches R out hk blocked hp fun u => by
    have := small u
    unfold w
    omega
  have le : (w : ℝ)⁻¹ ≤ 48/(m : ℝ) := by
    have mp : 0 < m := by omega
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (by unfold w;omega : m ≤ 48*w)
  exact ⟨a,d,fun X => (b X).trans (pow_le_pow_left₀ (by positivity) le _),ok⟩

end
end Designs.Resolvable.Exchange
