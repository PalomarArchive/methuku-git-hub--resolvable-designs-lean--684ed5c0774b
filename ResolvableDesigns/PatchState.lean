module

public import ResolvableDesigns.PatchLoads

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u : Task n k r} {z : Face n k × Fin r}

/-- Limit the load after reserving capacity for all unfinished requests. -/
def room (b : ℕ) (U S : Tasks n k r) (G : Record n k r) (x : Fin n) :=
  uses G x + (S.filter (atRow x)).card ≤ b + (U.filter (atRow x)).card

def space (c : ℕ) (U S : Tasks n k r) (G : Record n k r) (i : Fin r) :=
  per G i + (S.filter (atCol i)).card ≤ c + (U.filter (atCol i)).card

structure State (H Y : Board n r) (R E : Family n k) (b c : ℕ)
    (S : Tasks n k r) (G : Record n k r) : Prop where
  size : G.card + S.card ≤ (demands H E).card
  legal : G ⊆ ((demands H E) \ S).biUnion (menu R Y)
  done_ : ∀ u ∈ demands H E, u ∉ S → ∃ z ∈ G, z ∈ menu R Y u
  proper : ∀ z ∈ G, ∀ w ∈ G, z ≠ w →
    z.1 ≠ w.1 ∧ (z.2 = w.2 → Disjoint z.1.val w.1.val)
  rows : ∀ x, room b (demands H E) S G x
  cols : ∀ i, space c (demands H E) S G i

structure Safe (G : Record n k r) (b c : ℕ) (u : Task n k r) (z : Face n k × Fin r) : Prop where
  free : ∀ w ∈ G, z.1 ≠ w.1 ∧ (z.2 = w.2 → Disjoint z.1.val w.1.val)
  rows : ∀ x ∈ z.1.val, ¬ atRow x u → uses G x < b
  cols : ¬ atCol z.2 u → per G z.2 < c

theorem start (H Y : Board n r) (R E : Family n k) (b c : ℕ) :
    State H Y R E b c (demands H E) ∅ := by
  constructor <;> simp [room,space,uses,per]

theorem step_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → Prop) (g : β → Prop) [DecidablePred f] [DecidablePred g] {U S : Finset α} {G : Finset β}
    {u : α} {z : β} (hu : u ∈ S) (hz : z ∉ G) (sub : S ⊆ U)
    (old : (G.filter g).card + (S.filter f).card ≤ b + (U.filter f).card)
    (fresh : g z → ¬ f u → (G.filter g).card < b) :
    ((insert z G).filter g).card + ((S.erase u).filter f).card ≤ b + (U.filter f).card := by
  have e := card_le_card (filter_subset_filter f sub)
  have a : ((insert z G).filter g).card =
      (if g z then 1 else 0) + (G.filter g).card := by rw [card_filter,sum_insert hz,← card_filter]
  have d : (S.filter f).card =
      (if f u then 1 else 0) + ((S.erase u).filter f).card := by
    rw [card_filter,← add_sum_erase _ _ hu,← card_filter]
  split_ifs at a d <;> first | omega | have := fresh (by assumption) (by assumption);omega

end
end Designs.Resolvable.Patch
