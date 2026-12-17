module

public import ResolvableDesigns.CentralState

@[expose] public section
namespace Designs.Resolvable.Centres
open Finset
open scoped Classical
noncomputable section

open Greedy Batches Filter
variable {ι : Type} {n k t v m r j h : ℕ}
  {x y : Fin n} {z : Fin r} {S U : Finset ι} {i l : ι} {K : Board n r} {F G P C : Family n k}
  {δ γ ε η : ℝ} {T : Face n k} {f : ι → Face n k}
variable {J : Pattern ι n r}

theorem Partial.picks (g : Light J K S t h δ) (a : Setup t h m δ F P)
    (b : Partial J K S t m F P (j+1) U C) :
    ∃ U' : Finset ι, ∃ A : Family n k, A.Nonempty ∧
      (∀ T ∈ A, Partial J K S t m F P j U' (insert T C)) ∧
      ∃ c : Face n k → ℝ, (∀ T, 0 ≤ c T) ∧ (∀ T ∈ A, (A.card:ℝ)⁻¹ ≤ c T) ∧
        ∀ T, c T + price (remaining J S U') T ≤ price (remaining J S U) T := by
  obtain ⟨f,v⟩ := b.done
  obtain ⟨i,s⟩ := card_pos.mp (b.left.symm ▸ (Nat.succ_pos j) : 0 < (S \ U).card)
  obtain ⟨w,d⟩ := mem_sdiff.mp s
  let V := banned J K U f i
  let A := options t m F P C (J.root i) V
  have bound : n^(k-1) ≤ factor k * A.card :=
    a.room g b.sub w b.degree (b.size.trans (g.size a.size.ge)) f
  have pn : 0 < n := by have := a.block;have := a.big;omega
  have pos : 0 < A.card := Nat.pos_of_mul_pos_left ((pow_pos pn _).trans_le bound)
  refine ⟨insert i U,A,card_pos.mp pos,fun T u =>
    b.advance a.block.le g a.size v w d (permitted u),
    fun T => if J.root i ∈ T.val then unitCost n k else 0,?_,?_,?_⟩
  · intro T
    dsimp only [unitCost]
    split <;> positivity
  · intro T u
    dsimp only
    rw [ite_eq_left (permitted u).root,unitCost,← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast bound
  · intro T
    rw [advance_count w d]
    exact (price_use (pending w d J) T).le

theorem Setup.start (g : Light J K S t h δ) (a : Setup t h m δ F P)
    (pack : IsPacking t P) :
    Partial J K S t m F P S.card ∅ ∅ := by
  obtain ⟨T,_,w⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (show k ≤ _ by simp;have := a.big;omega)
  refine ⟨empty_subset _,by simp,⟨fun _ => ⟨T,w⟩,by constructor <;> simp⟩,by simpa,
    disjoint_empty_right _,disjoint_empty_left _,?_⟩
  intro x
  have p : due J S x ≤ m := a.size.symm ▸ Nat.le_floor (g.roots x)
  simp only [remaining,sdiff_empty,degree,filter_empty,card_empty,add_zero]
  exact p.trans (Nat.le_mul_of_pos_left _ (by omega))

end
end Designs.Resolvable.Centres
