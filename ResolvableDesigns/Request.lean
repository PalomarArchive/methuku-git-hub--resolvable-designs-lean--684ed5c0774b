module

public import ResolvableDesigns.BatchColours
public import ResolvableDesigns.FromExtension

@[expose] public section
namespace Designs.Resolvable.Requests
open Finset
open scoped Classical
noncomputable section

open Batches Greedy Exchange
variable {ι : Type} {n k t q m r h H d : ℕ} {x : Fin n} {y : Fin r}
  {s S : Finset ι} {u v : ι} {K : Board n r} {F G D : Family n k}
  {a κ δ ε γ : ℝ}

/-- A single exchange of two specified colours at two different points. -/
structure Request (n r : ℕ) where
  x : Fin n
  z : Fin n
  ne : x ≠ z
  i : Fin r
  j : Fin r
  diff : i ≠ j

abbrev Key (r : ℕ) := Fin r × Fin r
abbrev Bin (r : ℕ) := Key r × ℕ

def Request.key (R : Request n r) : Key r := (R.i,R.j)
def Request.ends (R : Request n r) : Finset (Fin n) := {R.x,R.z}
def paintPair (b : Key r) : Fin 3 → Fin r := fun i => if i = 0 then b.1 else b.2

def Request.cells (R : Request n r) (b : Bool) : Board n r :=
  (Job.attach R.x R.z).onRoots (paintPair R.key) b

theorem Request.plain (R : Request n r) :
    R.cells false = onlyAt {R.x} R.i ⊔ onlyAt {R.z} R.j := rfl

theorem Request.flip (R : Request n r) :
    R.cells true = onlyAt {R.x} R.j ⊔ onlyAt {R.z} R.i := rfl

def has (c : Key r) (y : Fin r) := y = c.1 ∨ y = c.2

variable {R : ι → Request n r} {c : Key r} {b : Bin r} {f : ι → ℕ}

def colour (S : Finset ι) (R : ι → Request n r) (y : Fin r) :=
  S.filter fun i => has (R i).key y

def point (S : Finset ι) (R : ι → Request n r) (x : Fin n) :=
  S.filter fun i => x ∈ (R i).ends

def atKey (S : Finset ι) (R : ι → Request n r) (c : Key r) :=
  S.filter fun i => (R i).key = c

def neighbours (S : Finset ι) (R : ι → Request n r) (y : Fin r) :=
  (colour S R y).image fun i => (R i).key

def multiplicity (S : Finset ι) (R : ι → Request n r) (d : ℕ) :=
  ∀ x y, (point (colour S R y) R x).card ≤ d

def index (R : ι → Request n r) (f : ι → ℕ) (i : ι) : Bin r := ((R i).key,f i)

def group (S : Finset ι) (R : ι → Request n r) (f : ι → ℕ) (b : Bin r) :=
  S.filter fun i => index R f i = b

def slots (S : Finset ι) (R : ι → Request n r) (h d : ℕ) (c : Key r) :=
  2*d+1+(atKey S R c).card/h

structure Split (s S : Finset ι) (R : ι → Request n r) (h d : ℕ) (f : ι → ℕ) : Prop where
  bounded : ∀ i ∈ s, f i < slots S R h d (R i).key
  short : ∀ b, (group s R f b).card ≤ h
  free : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → index R f i = index R f j →
    Disjoint (R i).ends (R j).ends

end
end Designs.Resolvable.Requests
