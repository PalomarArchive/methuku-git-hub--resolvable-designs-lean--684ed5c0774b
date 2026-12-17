module

public import ResolvableDesigns.ColumnMean

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Filter
variable {n k t g r : ℕ} {p σ γ δ : ℝ} {H : Fin g → Option Bool} {u : Fin g} {s : Bool}
  {U : Finset (Fin g)} {R : Family n k} {X : Fin n → Fin g} {I : Fin r → Fin g}
  {x : Fin n} {i j : Fin r} {T : Face n k}
variable {F : Family n k} {ν : ℝ} {v : ℕ}
open Omissions
variable {Z Y W : Board n r} {m : ℕ} {S : Finset (Fin r)} {τ : ℝ}
variable {M L w : ℝ}

theorem quota_error (hp : 0 < p) (hs : 0 ≤ σ) (ht : 0 < τ) (st : τ ≤ 1)
    (tiny : 32*σ ≤ τ*p) (pos : 0 ≤ L)
    (e : |w-L*p| ≤ 2*σ*L) (a : M*(p-2*σ) ≤ w) (b : w ≤ M*(p+2*σ)) :
    |M-L| ≤ τ/2*L := by
  have z := mul_le_mul_of_nonneg_right st hp.le
  have v := mul_le_mul_of_nonneg_left st hs
  have y : 0 < p-2*σ := by linarith
  have g := abs_le.mp e
  have f := mul_le_mul_of_nonneg_right tiny pos
  have l := mul_le_mul_of_nonneg_right v pos
  have u := mul_nonneg hs pos
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < p+2*σ)
    linarith only [b,f,g.1,u,mul_nonneg ht.le u]
  · apply le_of_mul_le_mul_right _ y
    linarith only [a,f,l,g.2,u]

def target (R : Family n k) : ℝ := (R.card:ℝ)*k

structure Margins (R : Family n k) (Z : Board n r) (p σ : ℝ) : Prop where
  row : ∀ x, |((across Z x).card:ℝ)-r*p| ≤ 2*σ*r
  col : ∀ i, |(weight R (Z i):ℝ)-target R*p| ≤ 2*σ*target R

structure Quota (R : Family n k) (Z W : Board n r) (τ : ℝ) : Prop where
  sub : ∀ i, W i ⊆ Z i
  row : ∀ x, (across W x).card = degree R {x}
  col : ∀ i, |((W i).card:ℝ)*r - target R| ≤ τ*target R

theorem close_mean (h : Room R Z) (m : Margins R Z p σ)
    (hp : 0 < p) (hs : 0 ≤ σ) (ht : 0 < τ) (st : τ ≤ 1)
    (tiny : 32*σ ≤ τ*p) (i : Fin r) :
    |h.expected i * r - target R| ≤ τ/2 * target R := by
  obtain ⟨a,b⟩ := h.expected_bounds m.row i
  rw [mul_right_comm] at a
  rw [mul_right_comm] at b
  exact quota_error hp hs ht st tiny (by unfold target;positivity) (m.col i) a b

theorem choose_quota (h : Room R Z) (m : Margins R Z p σ)
    (hp : 0 < p) (hs : 0 ≤ σ) (ht : 0 < τ) (st : τ ≤ 1)
    (tiny : 32*σ ≤ τ*p) (hγ : 0 < γ) (small : γ ≤ 1)
    (cut : 4*r ≤ exp (γ^2*n)) (ex : 2*γ*n*r ≤ τ/2*target R) :
    ∃ W, Quota R Z W τ := by
  let d := product h.sample
  let bad (i : Fin r) (f : Fin n → Finset (Fin r)) :=
    2*γ*n ≤ |((Room.columns f i).card:ℝ) - h.expected i|
  have a (i : Fin r) : d.prob (bad i) ≤ 2*exp (-(γ^2*n)) :=
    scaled_tails h.sample (on_univ _) (Room.column_change i) (by simp : (univ : Finset (Fin n)).card ≤ n)
      zero_lt_one hγ small (mul_one _).le
  have u : 1/2 ≤ d.prob (fun f => ∀ i, ¬bad i f) := by
    refine simult _ univ _ bad ?_ (fun i _ => a i) (by simpa using cut)
    intro f v
    by_contra ne
    exact v fun i z => ne ⟨i,mem_univ _,z⟩
  obtain ⟨j,b⟩ := outcome _ _ u
  obtain ⟨sub,rows⟩ := h.correct j
  refine ⟨_,sub,rows,?_⟩
  intro i
  have l := abs_le.mp (close_mean h m hp hs ht st tiny i)
  have v := abs_le.mp (le_of_not_ge (b i))
  have z := mul_le_mul_of_nonneg_right v.1 (Nat.cast_nonneg (α := ℝ) r)
  have g := mul_le_mul_of_nonneg_right v.2 (Nat.cast_nonneg (α := ℝ) r)
  change |((Room.columns (d.value j) i).card:ℝ)*r - target R| ≤ τ*target R
  exact abs_le.mpr ⟨by linarith only [l.1,z,ex],by linarith only [l.2,g,ex]⟩

end
end Designs.Resolvable.ArrayPlan
