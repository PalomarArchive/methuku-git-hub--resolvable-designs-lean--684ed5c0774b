module

public import ResolvableDesigns.QuotaMargins

@[expose] public section
namespace Designs.Resolvable.Quota
open Finset
open scoped Classical
noncomputable section

variable {β ι : Type} [Fintype β] [Fintype ι] [DecidableEq β] [DecidableEq ι]
  {L : β → Finset ι} {N : β → Finset β} {q : ι → ℕ} {c : ι → Finset β}

/-- Sufficient list estimates for the final colouring of the reserve.
A can discard all exceptionally large lists, provided the column and
pair lower bounds still hold. -/
structure Regular (L A : β → Finset ι) (N : β → Finset β) (q : ι → ℕ) (p : ℝ) : Prop where
  pos : 0 < p
  small : p ≤ 1
  large : 8 ≤ p * Fintype.card ι
  degree : ∀ x, ((N x).card : ℝ) ≤ p^2*Fintype.card ι/1024
  lower : ∀ x, p * Fintype.card ι / 2 ≤ ((L x).card : ℝ)
  sub : ∀ x, A x ⊆ L x
  size : ∀ x, ((A x).card : ℝ) ≤ (1+p/1024)*p*Fintype.card ι
  cap : ∀ i, (q i : ℝ)*Fintype.card ι ≤ (1+p/1024)*Fintype.card β
  col : ∀ i, (1-p/1024)*p*Fintype.card β ≤
    ((univ.filter fun x => i ∈ A x).card : ℝ)
  pair : ∀ i j, i ≠ j → p^2*Fintype.card β/2 ≤
    ((univ.filter fun x => i ∈ A x ∧ j ∈ A x).card : ℝ)

theorem Regular.colour {A : β → Finset ι} {p : ℝ} (h : Regular L A N q p)
    (sym : ∀ x y, y ∈ N x → x ∈ N y) (total : ∑ i, q i = Fintype.card β)
    (pm : 0 < Fintype.card β) :
    ∃ c, Valid L N q c ∧ occupied c = univ ∧ ∀ i, (c i).card = q i := by
  let r : ℝ := Fintype.card ι
  let m : ℝ := Fintype.card β
  have hp := h.pos
  have large : 8 ≤ p*r := h.large
  have hr : 0 < r := pos_of_mul_pos_right (by linarith : 0 < p*r) hp.le
  have hm : 0 < m := Nat.cast_pos.mpr pm
  let d := ⌊p^2*r/1024⌋₊
  let a := ⌊p*r/4⌋₊
  let l := ⌊(1+p/1024)*p*r⌋₊
  let z := ⌈(1-p/1024)*p*m⌉₊
  let w := ⌈p^2*m/2⌉₊
  let M := ⌊(1+p/1024)*m/r⌋₊
  let E := l*M-z
  have degree : (d : ℝ) ≤ p^2*r/1024 := Nat.floor_le (by positivity)
  have small : (a : ℝ) ≤ p*r/4 := Nat.floor_le (by positivity)
  have big : p*r/8 ≤ (a : ℝ) := by
    have a' : p*r/4 < (a : ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have size : (l : ℝ) ≤ (1+p/1024)*p*r := Nat.floor_le (by positivity)
  have cap : (M : ℝ)*r ≤ (1+p/1024)*m := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity))
  have col : (1-p/1024)*p*m ≤ (z : ℝ) := Nat.le_ceil _
  have pair : p^2*m/2 ≤ (w : ℝ) := Nat.le_ceil _
  have err : (E : ℝ) ≤ p^2*m/256 := by
    by_cases e : z ≤ l*M
    · unfold E
      rw [Nat.cast_sub e,Nat.cast_mul]
      exact cost_shortfall hp h.small hm (by positivity) size cap col
    · have eq : E = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge e)
      rw [eq,Nat.cast_zero]
      positivity
  obtain ⟨avail,ample,margin⟩ := margins hp h.small hr hm (by positivity)
    (by positivity) (by positivity) (by positivity) degree small big size cap col pair err
  have upper (i : ι) : q i ≤ M := Nat.le_floor ((le_div_iff₀ hr).mpr (h.cap i))
  refine quota_colour (L := L) (A := A) (d := d) (a := a) (z := z) (w := w) (l := l)
    (E := E) sym total (fun x => Nat.le_floor (h.degree x)) ?_ h.sub
    (fun x => Nat.le_floor (h.size x)) (fun i => Nat.ceil_le.mpr (h.col i))
    (fun i j ne => Nat.ceil_le.mpr (h.pair i j ne)) upper ?_ ?_ ?_
  · intro x
    exact_mod_cast avail.trans (h.lower x)
  · exact_mod_cast ample
  · intro i
    exact (Nat.mul_le_mul_left _ (upper i)).trans (by unfold E; omega)
  · unfold r m at margin
    exact_mod_cast margin

end
end Designs.Resolvable.Quota
