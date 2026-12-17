module

public import ResolvableDesigns.RootAdvance
public import ResolvableDesigns.GreedyRun

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {n k t m L j : ℕ} {F G : Family n k}
  {r : Fin n → ℕ} {x : Fin n} {T : Face n k}

def unitCost (n k : ℕ) : ℝ := (factor k : ℝ) / (n : ℝ)^(k-1)

/-- A block can be requested only at a point it contains. -/
def price (r : Fin n → ℕ) (T : Face n k) : ℝ :=
  (∑ y ∈ T.val, r y : ℕ) * unitCost n k

theorem price_nonneg (r : Fin n → ℕ) (T : Face n k) : 0 ≤ price r T := by
  unfold price unitCost
  positivity

theorem price_use (hx : 0 < r x) (T : Face n k) :
    (if x ∈ T.val then unitCost n k else 0) + price (useOne r x) T = price r T := by
  unfold price
  rw [← sum_use_eq hx T.val,Nat.cast_add,add_mul,add_comm]
  split <;> simp

theorem price_start (m : ℕ) (T : Face n k) :
    price (fun _ => m) T = (k : ℝ) * m * unitCost n k := by
  simp [price,T.property]

theorem Plan.n_pos (p : Plan t m L F) : 0 < n := by
  have a := p.order
  have b := p.strength
  have c := p.block
  omega


theorem Plan.picks (p : Plan t m L F) (s : State t m L F (j+1) r G) :
    ∃ r' : Fin n → ℕ, ∃ A : Family n k, A.Nonempty ∧ (∀ b ∈ A, State t m L F j r' (insert b G)) ∧
      ∃ c : Face n k → ℝ, (∀ b, 0 ≤ c b) ∧ (∀ b ∈ A, (A.card : ℝ)⁻¹ ≤ c b) ∧
        ∀ b, c b + price r' b ≤ price r b := by
  obtain ⟨x,hx⟩ := s.pick
  let A := candidates t m L G F x
  have size := s.size
  have room := s.room x
  have c : n^(k-1) ≤ factor k * A.card := p.choices x (by omega) (by omega)
  have pn := p.n_pos
  have ac : 0 < A.card := Nat.pos_of_mul_pos_left ((pow_pos pn _).trans_le c)
  refine ⟨useOne r x,A,card_pos.mp ac,
    fun b hb => s.advance p.block.le hx (candidate_good x hb),
    fun b => if x ∈ b.val then unitCost n k else 0,?_,?_,fun b => (price_use hx b).le⟩
  · intro b
    dsimp only [unitCost]
    split <;> positivity
  · intro b hb
    dsimp only
    rw [ite_eq_left (candidate_good x hb).root,unitCost,← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast c

end
end Designs.Resolvable.Greedy
