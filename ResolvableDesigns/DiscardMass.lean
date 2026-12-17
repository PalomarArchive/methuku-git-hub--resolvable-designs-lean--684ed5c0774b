module

public import ResolvableDesigns.DiscardCount

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} {n k q : ℕ} {V F : Finset (Fin n)}
  {U : Fin n → Finset (Fin q)} {c : Colouring n k q} {D : Family n k}
  {Z A : Board n q} {W : Finset X} {Y : X → Board n q} {ω C : ℝ}
  {a t : ℝ} {w : X}
open Greedy
variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}
  {word : Ω → X} {paint : Ω → Colouring n k q} {record : Ω → Board n q}

def blocks (c : Colouring n k q) := univ.biUnion c

def Recorded (W : Finset X) (Y : X → Board n q) (V : Finset (Fin n))
    (w : X) (c : Colouring n k q) (Z : Board n q) :=
  w ∈ legal W Y V Z ∧ Fills (blocks c) (available V Z (Y w)) c

def Joint (word : Ω → X) (paint : Ω → Colouring n k q) (record : Ω → Board n q)
    (w : X) (c : Colouring n k q) (Z : Board n q) (i : Ω) :=
  word i = w ∧ paint i = c ∧ record i = Z

def failure (W : Finset X) (Y : X → Board n q) (V : Finset (Fin n)) (Z : Board n q)
    (a : ℝ) (paint : Ω → Colouring n k q) (record : Ω → Board n q) (i : Ω) :=
  record i = Z ∧ Few (blocks (paint i)) W Y V Z a

theorem cover_bad (hp : ∀ i, 0 ≤ p i)
    (ok : ∀ i, Recorded W Y V (word i) (paint i) (record i)) :
    (∑ i with failure W Y V Z a paint record i, p i) ≤
      ∑ D ∈ bad k W Y V Z a, ∑ w ∈ legal W Y V Z,
        ∑ c ∈ ways D (available V Z (Y w)), ∑ i with Joint word paint record w c Z i, p i := by
  let E (D : Family n k) (i : Ω) :=
    record i = Z ∧ word i ∈ legal W Y V Z ∧ paint i ∈ ways D (available V Z (Y (word i)))
  have e (i : Ω) (_ : i ∈ univ) (h : failure W Y V Z a paint record i) :
      ∃ D ∈ bad k W Y V Z a, E D i := by
    obtain ⟨u,v⟩ := h
    have l := ok i
    rw [u] at l
    exact ⟨blocks (paint i),mem_filter.mpr ⟨mem_univ _,v,word i,l.1,l.2.family⟩,
      u,l.1,ways_mem.mpr l.2⟩
  have le := Batches.cover univ p (fun i _ => hp i) (bad k W Y V Z a)
    (failure W Y V Z a paint record) E e
  refine le.trans (sum_le_sum ?_)
  intro D _
  let H (w : X) (i : Ω) := word i = w ∧ record i = Z ∧ paint i ∈ ways D (available V Z (Y w))
  have y := Batches.cover univ p (fun i _ => hp i) (legal W Y V Z)
    (E D) H (fun i _ t => ⟨word i,t.2.1,rfl,t.1,t.2.2⟩)
  refine y.trans (sum_le_sum ?_)
  intro w _
  exact Batches.cover univ p (fun i _ => hp i) (ways D (available V Z (Y w))) (H w)
    (fun c => Joint word paint record w c Z) (fun i _ t => ⟨paint i,t.2.2,t.1,rfl,t.2.1⟩)

end
end Designs.Resolvable.Omissions
