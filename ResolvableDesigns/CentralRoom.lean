module

public import ResolvableDesigns.CentralOptions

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

theorem Setup.room (a : Setup t h m δ F P)
    (g : Light J K S t h δ) (sub : U ⊆ S) (w : i ∈ S)
    (b : delta 1 C ≤ (auxCap k+1)*m) (s : C.card ≤ n*m) (f : ι → Face n k) :
    n^(k-1) ≤ factor k * (options t m F P C (J.root i) (banned J K U f i)).card := by
  have hk : 2 ≤ k := a.strength.trans a.block.le
  apply four_losses
  · unfold factor;rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (star_size _ (by omega) a.big)
  · exact (Nat.mul_le_mul_left _ (forbidden_budget _ _)).trans (a.small b)
  · exact aux_budget C _ hk s a.many
  · apply (Nat.mul_le_mul_left _ (clash_count hk _)).trans
    have e := g.banned a.pos.le sub f w
    have x : factor k * (banned J K U f i).card ≤ n := by
      apply (Nat.cast_le (α := ℝ)).mp
      rw [Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) (factor k)),
        mul_le_mul_of_nonneg_right a.cells (Nat.cast_nonneg (α := ℝ) n)]
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ x).trans_eq (by rw [← pow_succ',show k-2+1=k-1 by omega])
  · simp

def remaining (J : Pattern ι n r) (S U : Finset ι) := due J (S \ U)

theorem pending (w : i ∈ S) (a : i ∉ U) (J : Pattern ι n r) :
    0 < remaining J S U (J.root i) :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_sdiff.mpr ⟨w,a⟩,rfl⟩⟩

theorem advance_count (w : i ∈ S) (a : i ∉ U) (J : Pattern ι n r) :
    remaining J S (insert i U) = useOne (remaining J S U) (J.root i) := by
  funext x
  have e : S \ insert i U = (S \ U).erase i := by ext;simp;tauto
  have v := mem_sdiff.mpr ⟨w,a⟩
  unfold useOne remaining due
  rw [e,filter_erase]
  by_cases l : J.root i = x
  · rw [ite_eq_left l,card_erase_of_mem (mem_filter.mpr ⟨v,l⟩)]
  · rw [ite_eq_right l,erase_eq_of_notMem (show i ∉ (S \ U).filter (fun u => J.root u = x) by
      simp [l])]

end
end Designs.Resolvable.Centres
