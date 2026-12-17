module

public import ResolvableDesigns.ConnectionCosts

@[expose] public section
namespace Designs.Resolvable.Inputs
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network
variable {n r h l : ℕ} {Ω V A B : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r}

def Near (L : Fin r → Finset (Fin r)) (q : Fin r → Fin l) (i j : Fin r) :=
  ∀ u v, q u = q i → q v = q j → LocalPair L u v

structure Source (V Ω : Type) (n r : ℕ) where
  x : V → Fin n
  i : V → Fin r
  bit : Ω → V → Bool
  group : V → Finset V
  symm : ∀ u v, u ∈ group v → v ∈ group u
  small : ∀ v, (group v).card ≤ 4

namespace Source

variable {S : Source V Ω n r} {P : V → Wire n r}

structure Placed (S : Source V Ω n r) (q : Fin r → Fin l) (K : Board n r)
    (P : V → Wire n r) : Prop where
  num : ∀ v, q (P v).a = q (S.i v)
  free : ∀ u v, S.x u = S.x v → (P u).a ≠ S.i v
  inj : ∀ u v, u ∈ S.group v → u ≠ v → (P u).a ≠ (P v).a
  high : ∀ v, S.x v ∈ K (P v).a
  low : ∀ v, (P v).b ∈ K (S.i v)
  mid : ∀ v, (P v).b ∈ K (P v).a

variable [Fintype V] (S : Source V Ω n r)

def density : Sheet n r := ∑ v, dot (S.x v) (S.i v)

def active (ω : Ω) : Sheet n r :=
  ∑ v, if S.bit ω v then dot (S.x v) (S.i v) else 0

def paint (P : V → Wire n r) (ω : Ω) :=
  ∑ v, state (S.x v) (S.i v) (P v) (S.bit ω v)

def charge (P : V → Wire n r) :=
  ∑ v, (tick (S.i v) + tick (P v).a)

structure Feeds (q : Fin r → Fin l) (L : Fin r → Finset (Fin r)) (h : ℕ)
    (a b : Ω → Sheet n r) (M : Sheet n r) : Prop where
  bound : S.density ≤ M
  change : ∀ ω θ, S.active ω - S.active θ = b ω - b θ
  send : ∀ K P, S.Placed q K P →
    Fresh K L h (fun ω => a ω + S.paint P ω) (S.charge P)

end Source

/-- Contributions to actual cells, changes in the input states,
and an upper bound on the number of paths at each index. -/
def Supply (q : Fin r → Fin l) (L : Fin r → Finset (Fin r)) (h : ℕ)
    (a b : Ω → Sheet n r) (M : Sheet n r) :=
  ∃ (V : Type) (_ : Fintype V) (S : Source V Ω n r), S.Feeds q L h a b M

theorem Supply.eq {f g : Ω → Sheet n r} {N : Sheet n r} (p : Supply q L h a b M)
    (u : ∀ ω, a ω = f ω) (v : ∀ ω, b ω = g ω) (z : M ≤ N) :
    Supply q L h f g N := by
  obtain ⟨V,t,S,r⟩ := p
  exact ⟨V,t,S,r.bound.trans z,fun ω θ => by rw [r.change,v,v],
    fun _ _ e => (r.send _ _ e).eq fun ω => by rw [u]⟩

theorem Supply.empty : Supply q L h (fun _ : Ω => (0 : Sheet n r)) (fun _ => 0) 0 := by
  let S : Source Empty Ω n r :=
    ⟨Empty.elim,Empty.elim,fun _ => Empty.elim,Empty.elim,fun i => Empty.elim i,fun i => Empty.elim i⟩
  refine ⟨Empty,inferInstance,S,by simp [Source.density],by simp [Source.active],?_⟩
  intro K P _
  simpa [Source.paint,Source.charge] using ((Offers.zero (n := n) (Ω := Ω) L).makes h).fresh (K := K)

end
end Designs.Resolvable.Inputs
