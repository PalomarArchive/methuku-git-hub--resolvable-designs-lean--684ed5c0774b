module

public import ResolvableDesigns.PathCycle

@[expose] public section
namespace Designs.Resolvable.Inputs
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network
variable {n r h l : ℕ} {Ω V A B : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r}
variable {X Y : Board n r} {D : Frame (Fin n) (Fin r)} {C : Rect (Fin n) (Fin r)}
variable {P : (Bool × Bool) → Wire n r} {s : Ω → Bool}
variable {w : Ω → ℤ} {m : ℤ}

theorem Supply.shift {g : Ω → Sheet n r} {N : Sheet n r} (p : Supply q L h a b M)
    (v : ∀ ω θ, b ω - b θ = g ω - g θ) (z : M ≤ N) : Supply q L h a g N := by
  obtain ⟨V,t,S,r⟩ := p
  exact ⟨V,t,S,r.bound.trans z,fun ω θ => (r.change ω θ).trans (v ω θ),r.send⟩

theorem copies (p : 0 ≤ m) (a : ∀ ω, |w ω| ≤ m) :
    ∃ R : Ω → Finset ℕ, (∀ ω, R ω ⊆ range (2*m).toNat) ∧
      ∀ ω, ((R ω).card:ℤ) = m+w ω := by
  refine ⟨fun ω => range (m+w ω).toNat,?_,?_⟩
  · intro ω
    have := abs_le.mp (a ω)
    exact range_mono (by omega)
  · intro ω
    have := abs_le.mp (a ω)
    rw [card_range];omega

theorem copy_sum (C : Rect (Fin n) (Fin r)) {S T : Finset ℕ} (e : T ⊆ S) :
    (∑ i ∈ S, diagonal C (decide (i ∈ T))) =
      (∑ _i ∈ S, diagonal C false) + (T.card:ℤ) • C.sign := by
  have s (i) : diagonal C (decide (i ∈ T)) =
      diagonal C false + if i ∈ T then C.sign else 0 := by
    by_cases u : i ∈ T
    · rw [← diagonal_diff]
      simp [u]
    · simp [u]
  rw [sum_congr rfl (fun i _ => s i),sum_add_distrib,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr e,sum_const (s := T),natCast_zsmul]

theorem repeat_rect (p : Proper C) (t : Near L q C.i C.j)
    (u : ∀ i, Near L q i i) (w' : 6 ≤ h)
    (z : 0 ≤ m) (bound : ∀ ω, |w ω| ≤ m) :
    Supply q L h (fun _ => 0) (fun ω => w ω • C.sign)
      (fun x y => if C.uses x y then 2*m else 0) := by
  obtain ⟨R,v,a⟩ := copies z bound
  let S := range (2*m).toNat
  have r := Supply.sum (S := S) fun i _ =>
    rect_supply p (fun ω => decide (i ∈ R ω)) t u w'
  have b := r.shift (g := fun ω => w ω • C.sign) (by
    intro ω θ
    rw [copy_sum C (v ω),copy_sum C (v θ),a,a,add_sub_add_left_eq_sub,
      ← sub_smul,← sub_smul,add_sub_add_left_eq_sub]) (le_refl _)
  refine b.eq (fun _ => by simp) (fun _ => rfl) ?_
  intro x y
  simp only [Finset.sum_apply,sum_const,nsmul_eq_mul,S,card_range]
  split <;> simp;omega

theorem use_rect (u : ∀ i, Near L q i i)
    (t : 0 < m → Near L q C.i C.j) (w' : 6 ≤ h)
    (z : 0 ≤ m) (bound : ∀ ω, |w ω| ≤ m) :
    Supply q L h (fun _ => 0) (fun ω => w ω • C.sign)
      (fun x y => if C.uses x y then 2*m else 0) := by
  by_cases e : 0 < m ∧ Proper C
  · exact repeat_rect e.2 (t e.1) u w' z bound
  have s (ω) : w ω • C.sign = 0 := by
    rcases not_and_or.mp e with b|b
    · have := abs_le.mp (bound ω)
      rw [show w ω = 0 by omega,zero_smul]
    · have c : C.sign = 0 := by
        funext x y
        unfold Proper at b
        push Not at b
        by_cases g : C.a = C.b
        · simp [Rect.sign,g]
        · simp [Rect.sign,b g]
      rw [c,smul_zero]
  apply Supply.empty.eq (fun _ => rfl) (fun ω => (s ω).symm)
  intro x y
  change (0:ℤ) ≤ if C.uses x y then 2*m else 0
  split <;> omega

end
end Designs.Resolvable.Inputs
