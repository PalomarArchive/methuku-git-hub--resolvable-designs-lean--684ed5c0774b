module

public import ResolvableDesigns.FromRequests

@[expose] public section
namespace Designs.Resolvable.Centres
open Finset
open scoped Classical
noncomputable section

open Greedy Batches Filter
variable {ι : Type} {n k t v m r j h : ℕ}
  {x y : Fin n} {z : Fin r} {S U : Finset ι} {i l : ι} {K : Board n r} {F G P C : Family n k}
  {δ γ ε η : ℝ} {T : Face n k} {f : ι → Face n k}

/-- A predetermined root for every central block. Additional points
must avoid the cells already reserved in the indicated columns. -/
structure Pattern (ι : Type) (n r : ℕ) where
  root : ι → Fin n
  lock : ι → Finset (Fin r)

variable {J : Pattern ι n r}

def due (J : Pattern ι n r) (S : Finset ι) (x : Fin n) :=
  (S.filter fun i => J.root i = x).card

def atCol (J : Pattern ι n r) (S : Finset ι) (z : Fin r) :=
  S.filter fun i => z ∈ J.lock i

def rest (J : Pattern ι n r) (f : ι → Face n k) (i : ι) := (f i).val.erase (J.root i)

def used (J : Pattern ι n r) (K : Board n r) (U : Finset ι) (f : ι → Face n k)
    (z : Fin r) := K z ∪ (atCol J U z).biUnion (rest J f)

def banned (J : Pattern ι n r) (K : Board n r) (U : Finset ι) (f : ι → Face n k)
    (i : ι) := (J.lock i).biUnion (used J K U f)

structure Realization (J : Pattern ι n r) (K : Board n r) (U : Finset ι)
    (C : Family n k) (f : ι → Face n k) : Prop where
  image : U.image f = C
  inj : Set.InjOn f U
  root : ∀ i ∈ U, J.root i ∈ (f i).val
  clear : ∀ i ∈ U, ∀ z ∈ J.lock i, Disjoint (rest J f i) (K z)
  apart : ∀ i ∈ U, ∀ l ∈ U, i ≠ l → ∀ z ∈ J.lock i, z ∈ J.lock l →
    Disjoint (rest J f i) (rest J f l)

structure Light (J : Pattern ι n r) (K : Board n r) (S : Finset ι)
    (t h : ℕ) (δ : ℝ) : Prop where
  roots : ∀ x, (due J S x:ℝ) ≤ δ*(n:ℝ)^(t-1)
  locks : ∀ i ∈ S, (J.lock i).card ≤ h
  columns : ∀ z, ((atCol J S z).card:ℝ) ≤ δ*n
  reserved : ∀ z, ((K z).card:ℝ) ≤ δ*n

theorem ticks (J : Pattern ι n r) (S : Finset ι) : ∑ x, due J S x = S.card := by
  simp only [due,card_filter]
  rw [sum_comm]
  simp

theorem Light.size (a : Light J K S t h δ) (l : ⌊δ*(n:ℝ)^(t-1)⌋₊ ≤ m) :
    S.card ≤ n*m := by
  rw [← ticks J S]
  apply (sum_le_sum fun x _ => (Nat.le_floor (a.roots x)).trans l).trans_eq
  simp

end
end Designs.Resolvable.Centres
