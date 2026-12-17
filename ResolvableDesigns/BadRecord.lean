module

public import ResolvableDesigns.DiscardMass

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

/-- Atom bound needed for W, one choice of leftovers Z, and the full
coloured outcome. This allows distinct histories with the same outcome. -/
def AtomBound (p : Ω → ℝ) (word : Ω → X) (paint : Ω → Colouring n k q)
    (record : Ω → Board n q) (W : Finset X) (Z : Board n q) (t : ℝ) :=
  ∀ w c, (∑ i with Joint word paint record w c Z i, p i) ≤ exp t / W.card

theorem RecordOK.probability (g : RecordOK k W Y V F Z C) (hp : ∀ i, 0 ≤ p i)
    (ok : ∀ i, Recorded W Y V (word i) (paint i) (record i))
    (bound : AtomBound p word paint record W Z t) :
    (∑ i with failure W Y V Z a paint record i, p i) ≤
      exp (t+(logCount k V F Z C-a)/2) := by
  have e := cover_bad (a := a) (Z := Z) hp ok
  let N (D : Family n k) (w : X) := ((ways D (available V Z (Y w))).card:ℝ)
  let b (D : Family n k) (w : X) :=
    ∑ c ∈ ways D (available V Z (Y w)), ∑ i with Joint word paint record w c Z i, p i
  have u (D : Family n k) (w : X) : b D w ≤ exp t / W.card * N D w := by
    unfold b N
    refine (sum_le_sum (fun c _ => bound w c)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
  exact e.trans (discard (n := N) (w := b)
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    (Nat.cast_pos.mpr (card_pos.mpr g.words))
    (fun _ h => few_support h) (fun _ h => g.count h) (fun D _ w _ => u D w))

end
end Designs.Resolvable.Omissions
