module

public import ResolvableDesigns.WordSample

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
variable {B : Family n k} {η ε : ℝ}

namespace Input

theorem spread (g : Input k W Y V F) (B : Family n k) (D : Family n k) :
    (∑ i with D ⊆ g.result B i, g.trial.w i) ≤ (q * rate k V.card)^D.card := by
  refine g.trial_le (fun z => D ⊆ blocks (keep V B z.2)) ?_
  intro w
  refine le_trans ?_ ((g.ready w).erased_spread D)
  apply Draw.prob_le
  intro c h T t
  obtain ⟨i,_,m⟩ := mem_biUnion.mp (h t)
  exact mem_biUnion.mpr ⟨i,mem_univ _,keep_sub _ _ _ _ m⟩

theorem record_large (g : Input k W Y V F)
    (b : (B.card:ℝ) ≤ η*(V.card:ℝ)^k) (pe : 0 < ε)
    (l : 4*expectedLoss k q V.card η ≤ ε*V.card) :
    (∑ i with ε*V.card < (area (g.record B i):ℝ), g.trial.w i) ≤ 1/4 := by
  refine g.trial_le (fun z => ε*V.card < (area (leftover V (Y z.1) (keep V B z.2)):ℝ)) ?_
  exact fun w => (g.ready w).record_large g.order g.sub (g.rows _ w.property) b pe l

theorem atom_bound (g : Input k W Y V F) (B : Family n k) (Z : Board n q) :
    AtomBound g.trial.w g.word (g.paint B) (g.record B) W Z (logAtom k V F Z) := by
  intro w d
  let P (z : X × Colouring n k q) :=
    z.1 = w ∧ keep V B z.2 = d ∧ leftover V (Y z.1) (keep V B z.2) = Z
  have eq : (∑ i with Joint g.word (g.paint B) (g.record B) w d Z i, g.trial.w i) =
      g.trial.prob P := by
    unfold Draw.prob
    exact sum_congr (filter_congr (fun i _ => Iff.rfl)) (fun _ _ => rfl)
  rw [eq]
  rw [trial,prob_branch,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have z (j : W) (e : j.val ≠ w) :
      (g.ready j).sample.prob (fun c => P (j.val,c)) = 0 := by
    simp [Draw.prob,P,e]
  by_cases h : w ∈ W
  · let j : W := ⟨w,h⟩
    rw [sum_eq_single j]
    · refine le_trans ?_ ((g.ready j).retained g.order g.sub (g.rows _ j.property) B d Z)
      exact Draw.prob_le _ _ _ (fun _ t => t.2)
    · exact fun u _ e => z u (fun a => e (Subtype.ext a))
    · simp
  · rw [sum_eq_zero (fun j _ => z j (fun e => h (e ▸ j.property)))]
    exact (exp_pos _).le

end Input

end
end Designs.Resolvable.Omissions
