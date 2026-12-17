module

public import ResolvableDesigns.InitialBalance

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network Inputs
variable {n r h l : ℕ} {Ω V U : Type}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K X Y : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r} {S : Source V Ω n r}

abbrev Cell (n r : ℕ) := Fin n × Fin r

/-- The point and colour at the original index of each symbol.
Some symbols also need a private point on a path. -/
structure Labels (U : Type) (n r : ℕ) where
  cell : U → Cell n r
  path : U → Prop
  other : U → Finset U
  symm : ∀ u v, u ∈ other v → v ∈ other u
  small : ∀ u, (other u).card ≤ 4

namespace Labels
variable (E : Labels U n r) (P : U → Wire n r)

def x (u : U) := (E.cell u).1
def y (u : U) := (E.cell u).2
def bundle (u : U) : Bill r := tick (E.y u) + tick (P u).a
def pair (u : U) : Finset (Fin r) := if E.path u then {E.y u,(P u).a} else ∅
def fixed (u : U) : Sheet n r :=
  dot (E.x u) (P u).a + spreadRow (P u).b (E.pair P u)

structure Private (q : Fin r → Fin l) (A : U → Fin r) : Prop where
  num : ∀ u, q (A u) = q (E.y u)
  outside : ∀ u v, E.x u = E.x v → A u ≠ E.y v
  inj : ∀ u v, E.x u = E.x v → u ≠ v → A u ≠ A v
  clear : ∀ u v, u ∈ E.other v → u ≠ v → A u ≠ A v

structure Placed (q : Fin r → Fin l) (K : Board n r) : Prop where
  good : E.Private q (colours P)
  main : ∀ u, E.x u ∈ K (P u).a
  first : ∀ u, E.path u → (P u).b ∈ K (E.y u)
  second : ∀ u, E.path u → (P u).b ∈ K (P u).a

variable [Fintype U]

def demand := ∑ u, E.bundle P u
def total := ∑ u, E.fixed P u
def load (c : Cell n r) := (fibre E.cell c).card

end Labels

variable [Fintype V]

abbrev Ends (S : Source V Ω n r) (c : Cell n r) := ↥(S.atCell c.1 c.2)

/-- A separate copy of the bounded-degree diagram at each index,
including an empty diagram for an index with no demand. -/
structure Scheme (S : Source V Ω n r) where
  B : Cell n r → Type
  T : Cell n r → Type
  [left : ∀ c, Fintype (B c)]
  [right : ∀ c, Fintype (T c)]
  D : ∀ c, Diagram (Ends S c) (B c) (T c)
  ok : ∀ c, Supports (D c) (S.localBits c.1 c.2)

attribute [instance] Scheme.left Scheme.right

theorem scheme {N : Sheet n r} (θ : Ω) (t : S.Feeds q L h a (fun _ => M) N) :
    Nonempty (Scheme S) := by
  choose B T u v D h using fun c : Cell n r => diagram (Source.fixed t c.1 c.2) θ
  exact ⟨{B := B, T := T, left := u, right := v, D := D, ok := h}⟩

end
end Designs.Resolvable.Layout
