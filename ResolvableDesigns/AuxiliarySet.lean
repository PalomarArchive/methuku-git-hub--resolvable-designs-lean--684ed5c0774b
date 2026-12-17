module

public import ResolvableDesigns.PoolEvents

@[expose] public section
namespace Designs.Resolvable.Sampling
open Finset
open scoped Classical
noncomputable section

open Real Greedy Omissions Exchange
variable {n k m : ℕ} {p b u a γ η : ℝ} {A V : Finset (Fin n)}
    {B : Family n k} {x y : Fin n} {X : Fin n → Bool}
    {hp : 0 < p} {lt : p < 1}

theorem admissiblePool.shrink (h : admissiblePool A B m η V) :
    ∃ U : Finset (Fin n), U ⊆ V ∧ U ⊆ A ∧ U.card = m ∧ Host B U η := by
  obtain ⟨U,u,v⟩ := exists_subset_card_eq h.2.1
  refine ⟨U,u,u.trans h.1,v,?_⟩
  intro x
  rw [v]
  apply le_trans _ (h.2.2 x)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro T m
  obtain ⟨z,t,s⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨z,t,s.trans u⟩

theorem auxiliary (A : Finset (Fin n)) (B : Family n k) (hp : 0 < p) (lt : p < 1)
    (hn : 0 < n) (hγ : 0 < γ) (small : γ ≤ 1)
    (cut : 4*((n:ℝ)+1) ≤ exp (γ^2*n)) (many : m + 2*γ*n ≤ A.card*p)
    (host : (delta 1 B:ℝ)*p^(k-1) + 2*γ*n*(n:ℝ)^(k-2) ≤ η*(m:ℝ)^(k-1)) :
    ∃ d : Draw (Finset (Fin n)), d.Spread (2*p) ∧
      ∀ i, d.value i ⊆ A ∧ (d.value i).card = m ∧ Host B (d.value i) η := by
  obtain ⟨d,s,g⟩ := Nibble.retain _ _ hp.le (pool_spread A hp lt)
    (pool_success A B hp lt hn hγ small cut many host)
  choose U h using fun i => (g i).shrink
  let e : Draw (Finset (Fin n)) :=
    { Ω := d.Ω, w := d.w, pos := d.pos, mass := d.mass, value := U }
  refine ⟨e,?_,fun i => (h i).2⟩
  intro T
  refine le_trans ?_ (s T)
  unfold Draw.prob
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (d.pos i).le)
  intro i t
  exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp t).2.trans (h i).1)⟩

def auxiliaryTolerance (k : ℕ) (η : ℝ) := η/(2*8^(k-1))

theorem host_scale (hk : 2 ≤ k) (ha : 0 < a) (he : 0 < η)
    (hm : a/2*n ≤ m) (g : γ ≤ η*(a/2)^(k-1)/4)
    (h : (delta 1 B:ℝ) ≤ auxiliaryTolerance k η * (n:ℝ)^(k-1)) :
    (delta 1 B:ℝ)*(4*a)^(k-1) + 2*γ*n*(n:ℝ)^(k-2) ≤ η*(m:ℝ)^(k-1) := by
  have t := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (4*a)^(k-1))
  have v := mul_le_mul_of_nonneg_right g (show 0 ≤ (n:ℝ)^(k-1) by positivity)
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm (k-1)) he.le
  rw [mul_pow] at l
  have e : auxiliaryTolerance k η * (n:ℝ)^(k-1) * (4*a)^(k-1) =
      η*(a/2)^(k-1)*(n:ℝ)^(k-1)/2 := by
    rw [show 4*a = 8*(a/2) by ring,mul_pow]
    unfold auxiliaryTolerance
    field_simp
  rw [e] at t
  rw [mul_assoc (2*γ),← pow_succ',show k-2+1 = k-1 by omega]
  linarith only [t,v,l]

end
end Designs.Resolvable.Sampling
