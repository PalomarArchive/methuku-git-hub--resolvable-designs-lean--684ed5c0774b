module

public import ResolvableDesigns.ColourSize

@[expose] public section
namespace Designs.Resolvable.Colour
open Finset Designs.Resolvable.Patch Designs.Resolvable.Greedy
open Designs.Resolvable.Fractional Designs.Resolvable.Nibble
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k} {P R : Family n k}
  {p : Weights n k r} {G : Record n k r} {j : Fin r}
  {ξ δ C : ℝ}

theorem from_matching
    (sub : R ∪ P ⊆ D) (dis : Disjoint R P)
    (d : Draw (Record n k r)) (spread : d.Spread (C/r))
    (ok : ∀ h, (graph (D \ (R ∪ P)) B p).Matching (d.value h) ∧
      ∀ u ∈ (univ : Finset (Line n r)),
        ((line k B u ∩ (graph (D \ (R ∪ P)) B p).rest (d.value h)).card : ℝ) ≤ ξ * width u) :
    Near D P R B ⌊ξ*r⌋₊ ⌊ξ*n⌋₊ C := by
  refine ⟨d,spread,?_⟩
  intro h
  obtain ⟨m,l⟩ := ok h
  obtain ⟨init,eq⟩ := initial m sub dis
  refine ⟨_,_,_,init,?_,?_,eq⟩
  · intro x
    have u := l (.inl x) (mem_univ _)
    rw [remain,card_row] at u
    exact Nat.le_floor u
  · intro i
    have u := l (.inr i) (mem_univ _)
    rw [remain,card_col] at u
    exact Nat.le_floor u

/-- Section 11. The order cutoff is uniform in the board, the prepared
families and the completion. Only the spread coefficient depends on
the prescribed accuracy and the block size. -/
theorem almost_colour (k t v : ℕ) (hk : t ≤ k) (ht : 2 ≤ t) (ξ : ℝ)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (P R : Family n k)
      (B : Board n (classes n k t v)) (δ : ℝ), LargeBoard P R B δ →
      ∀ D, IsDesign t v D → R ∪ P ⊆ D →
        Near D P R B ⌊ξ*classes n k t v⌋₊ ⌊ξ*n⌋₊ C := by
  let s := Graph.tune (show 1 ≤ k+1 by omega) hξ hξ'
  have kp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨n₀,ok⟩ := s.sparse (show 0 < 4*(k : ℝ) by positivity) (8+8*v) k
  have lt := s.time
  have lo := s.low
  refine ⟨2*s.L/s.D*2,by positivity,n₀,?_⟩
  intro n hn P R B δ prep D hd sub
  have big := prep.big
  have np : 0 < n := by omega
  obtain ⟨p,w,_⟩ := prep.weights hk ht D hd sub
  obtain ⟨scale,rle,nle⟩ := sizes prep hd hk ht
  have a := graph_unit w sdiff_subset (fun _ _ ne => design_pair hd hk ht ne)
    (pair_pos prep hd hk ht) scale
  let r := classes n k t v
  obtain ⟨d,c,law⟩ := ok n hn (Vertex n k r) (Edge n k r) (Line n r) _ a (2/r)
    (by positivity) (fun e he => (w.range e.1 (edge.mp he).1 e.2 (edge.mp he).2).2)
    _ _ _ (controls prep.pos (Nat.cast_pos.mpr np) rle nle)
    (size_bound hk ht np _ _ _)
  rw [← mul_div_assoc] at c
  exact from_matching sub prep.dis d c law

theorem weaken {z w : ℕ} (h : Near D P R B z w C) {C' : ℝ} (low : 0 ≤ C) (le : C ≤ C') :
    Near D P R B z w C' := by
  obtain ⟨d,b,u⟩ := h
  exact ⟨d,fun T => (b T).trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right le (Nat.cast_nonneg _)) _),u⟩

end
end Designs.Resolvable.Colour
