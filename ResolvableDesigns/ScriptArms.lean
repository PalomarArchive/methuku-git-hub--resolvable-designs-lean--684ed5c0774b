module

public import ResolvableDesigns.CentralScript

@[expose] public section
namespace Designs.Resolvable.Select
open Finset
open scoped Classical
noncomputable section

open Requests Exchange Rectangles
variable {n k r t H : ℕ} {Ω I : Type} {x z : Fin n} {i j : Fin r}
  {L : Fin r → Finset (Fin r)} {K X Y W : Board n r}
variable {f g : Ω → Sheet n r} {S : Finset I}
variable {A : I → Fin r} {b v : I → Fin n} {u : Ω → I} {c : Fin r}
variable [Fintype I] {P : I → Wire n r} {h : ℕ}

def arms (x : Fin n) (c : Fin r) (A : I → Fin r) (v : I → Fin n) (u : Ω → I) :
    Script (Option I) Ω n r where
  root
    | none => x
    | some i => v i
  pal
    | none => insert c (univ.image A)
    | some i => {c,A i}
  paint
    | none => fun ω => A (u ω)
    | some i => fun ω => mate c A i (u ω)

theorem arms_main (x : Fin n) (c : Fin r) (P : I → Wire n r) (v : I → Fin n)
    (u : Ω → I) (ω : Ω) :
    (arms x c (colours P) v u).main ω = first x c P v univ (u ω) := by
  rw [Script.main,Fintype.sum_option];rfl

theorem arms_valid (x : Fin n) (c : Fin r) (A : I → Fin r) (v : I → Fin n)
    (u : Ω → I) (i) (ω : Ω) :
    (arms x c A v u).paint i ω ∈ (arms x c A v u).pal i := by
  cases i
  · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  · simp [arms,mate];tauto

theorem arms_range (x : Fin n) (c : Fin r) (A : I → Fin r) (v : I → Fin n)
    (u : Ω → I) (ω : Ω) (j : Option I) (y) (m : y ∈ (arms x c A v u).pal j) :
    ∃ i, (arms x c A v u).paint i ω = y := by
  have b : y = c ∨ ∃ i, A i = y := by
    cases j with
    | none => simpa [arms] using m
    | some i =>
      rcases (show y = c ∨ y = A i by simpa [arms] using m) with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨i,rfl⟩
  rcases b with rfl|⟨i,rfl⟩
  · exact ⟨some (u ω),by simp [arms,mate]⟩
  · by_cases e : i = u ω
    · exact ⟨none,by rw [e]; rfl⟩
    · exact ⟨some i,by simp [arms,mate,e]⟩

theorem demand_bound {J : Script I Ω n r} (a : Fintype.card I ≤ h)
    (b : ∀ ω j y, y ∈ J.pal j → ∃ i, J.paint i ω = y) (y ω) :
    (∑ i, if y ∈ J.pal i then (1:ℤ) else 0) ≤
      (h:ℤ)*(∑ i, if J.paint i ω = y then (1:ℤ) else 0) := by
  by_cases z : ∃ i, y ∈ J.pal i
  · obtain ⟨j,m⟩ := z
    obtain ⟨i,e⟩ := b ω j y m
    apply le_trans (b := (h:ℤ))
    · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (card_filter_le _ _).trans (card_univ.le.trans a)
    · apply le_mul_of_one_le_right (by positivity)
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  · simp only [not_exists] at z
    simp only [z,ite_false,sum_const_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by split <;> decide)

end
end Designs.Resolvable.Select
