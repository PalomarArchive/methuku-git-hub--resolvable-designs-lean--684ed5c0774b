module

public import ResolvableDesigns.Units

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t h v u J : ℕ} {a : Schedule h}

theorem prefix_mono (w : History n k) {i j : ℕ} (h : i ≤ j) : H w i ⊆ H w j := by
  intro T hT
  exact List.mem_toFinset.mpr ((List.take_sublist_take_left (l := w) h).subset
    (List.mem_toFinset.mp hT))

theorem tau_mono {w : History n k} {i j : ℕ} (a : Tau t u w i) (b : Tau t v w j)
    (le : u ≤ v) : i ≤ j :=
  le_of_not_gt fun lt => a.2.2 j lt fun e => le.trans (b.2.1 e)

/-- Group the successive perfect matchings. The input word for each matching
is recovered by stopping the supplied prefix at the appropriate earlier rank. -/
def grouped (hh : 1 ≤ h) (Φ : Rules n k (units h hh)) (a : Schedule h) : Rules n k a :=
  fun i w => univ.biUnion fun j : Fin (step a i) =>
    Φ (slot i j) (w.take (stop ((slot i j).val+1) w))

theorem unit_success {hh : 1 ≤ h} {Φ : Rules n k (units h hh)} {w : History n k}
    {p : Stage (units h hh) → Family n k → Prop}
    (success : Success 1 (units h hh) p Φ w) (a : Schedule h) :
    Success 1 a (fun i => ResolvableDesign 1 (step a i)) (grouped hh Φ a) w := by
  obtain ⟨r,time,ok,dj⟩ := success
  let D (j : Fin h) := Φ j (w.take (r j))
  have tau (j : Fin h) : Tau 1 (j.val+1) w (r j) := by
    rw [← unit_level hh]
    exact time j
  let last (i : Stage a) : Fin h :=
    ⟨level a i - 1,by
      have := level_bounds i
      have := positive a i
      omega⟩
  have endtime (i : Stage a) : Tau 1 (level a i) w (r (last i)) := by
    have eq : (last i).val+1 = level a i :=
      Nat.sub_add_cancel ((positive a i).trans (level_bounds i).1)
    exact eq ▸ tau (last i)
  have before (i : Stage a) (j : Fin (step a i)) : r (slot i j) ≤ r (last i) :=
    tau_mono (tau _) (endtime _) (slot_le i j)
  have eq (i : Stage a) : grouped hh Φ a i (w.take (r (last i))) =
      univ.biUnion (fun j : Fin (step a i) => D (slot i j)) := by
    apply biUnion_congr rfl
    intro j _
    rw [stopped (tau (slot i j)) (before i j)]
  refine ⟨fun i => r (last i),endtime,?_,?_⟩
  · intro i
    simp only [eq]
    have pairs : Pairwise fun x y : Fin (step a i) => Disjoint (D (slot i x)) (D (slot i y)) := by
      intro x y ne
      apply dj
      intro e
      have g : slot i x = slot i y := e
      exact ne (Fin.ext (Nat.add_left_cancel (congrArg Fin.val g)))
    have des := group _ (positive a i) (fun j => (ok (slot i j)).1) pairs
    exact ⟨des.1,biUnion_subset.mpr (fun j _ => (ok (slot i j)).2.1.trans
      (prefix_mono w (before i j))),des⟩
  intro i l ne
  simp only [eq]
  refine (disjoint_biUnion_left _ _ _).mpr fun x _ =>
    (disjoint_biUnion_right _ _ _).mpr fun y _ => ?_
  exact dj (slot_ne ne x y)

theorem empty_hyp : PackingHyp 1 J 1 ({∅} : Set (Family n k)) := by
  refine ⟨?_,fun _ => rfl,fun h => by omega⟩
  rintro P (rfl : P = ∅)
  have zero (j : ℕ) : delta j (∅ : Family n k) = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Finset.sup_le fun e _ => by simp [degree]
  simp [IsPacking,zero]

end
end Designs.Resolvable
