module

public import ResolvableDesigns.Application

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t h v J K : ℕ} {γ : ℝ}

/-- Paper II, Proposition 2. The weights run over the positive support.
The last clause is required of every design containing each outcome. -/
def PropositionTwo : Prop :=
  ∀ k t v : ℕ, k > t → 2 ≤ t → 1 ≤ v →
    ∀ ν ε γ : ℝ, 0 < ν → 0 < ε → 0 < γ → γ < 1 →
      ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, k ∣ n → Admissible n k t v →
      ∀ F : Family n k, (delta 1 F : ℝ) ≤ η * (n : ℝ)^(k-1) →
        ∃ S : Finset (Family n k), ∃ w : S → ℝ,
          (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
          (∀ T : Family n k, (∑ i : S with T ⊆ i.val, w i) ≤
            (ε / (n : ℝ)^d k t)^T.card) ∧
          (∀ i : S, IsPacking t i.val ∧ Disjoint i.val F ∧
            (delta (t-1) i.val : ℝ) ≤ ν * n ∧
            ∀ D, IsDesign t v D → i.val ⊆ D →
              (classes n k t v : ℝ) ^ ((1-γ) * blocks n k t v : ℝ) ≤ (resolutionCount D : ℝ))

theorem many_of_count {D : Family n k} (hk : t ≤ k) (hn : k ≤ n) (design : IsDesign t v D)
    (count : (classes n k t v : ℝ) ^ ((1-γ) * blocks n k t v : ℝ) ≤ (resolutionCount D : ℝ)) :
    Many t v γ D := by
  have le : 1 ≤ classes n k t v := (Nat.one_le_div_iff
    (Nat.choose_pos (Nat.sub_le_sub_right hk 1))).mpr
      ((Nat.choose_le_choose _ (Nat.sub_le_sub_right hn 1)).trans (Nat.le_mul_of_pos_left _ design.1))
  have pos : (0 : ℝ) < classes n k t v := Nat.cast_pos.mpr le
  have nonempty := Nat.cast_pos.mp ((Real.rpow_pos_of_pos pos _).trans_le count)
  obtain ⟨R,hR⟩ := card_pos.mp nonempty
  exact ⟨⟨design,R,(mem_filter.mp hR).2⟩,count⟩

def Obtain (k t v J K n₀ : ℕ) (γ : ℝ) :=
  ∀ n ≥ n₀, k ∣ n → Admissible n k t v →
    ForcingLaws t v J K (Many (n := n) (k := k) t v γ)

theorem Obtain.weaken {m m' K' : ℕ} (o : Obtain k t v J K m γ)
    (kk : K ≤ K') (mm : m ≤ m') : Obtain k t v J K' m' γ := by
  intro n hn kn adm F hf
  exact o n (mm.trans hn) kn adm F ((Nat.mul_le_mul_right _ kk).trans hf)

theorem specialize (prop : PropositionTwo) (hk : k > t) (ht : 2 ≤ t)
    (hv : 1 ≤ v) (hj : 2 ≤ J) (hg : 0 < γ) (hg' : γ < 1) :
    ∃ K m : ℕ, 1 ≤ K ∧ Obtain k t v J K m γ := by
  have j : (0:ℝ) < J := Nat.cast_pos.mpr (by omega)
  obtain ⟨η,pos,m,get⟩ := prop k t v hk ht hv (J:ℝ)⁻¹ (2*(J:ℝ))⁻¹ γ
    (inv_pos.mpr j) (inv_pos.mpr (mul_pos (by norm_num) j)) hg hg'
  obtain ⟨r,hr⟩ := exists_nat_one_div_lt pos
  refine ⟨r+1,m+k,Nat.succ_pos _,?_⟩
  intro n hn kn adm F hf
  have realF : (delta 1 F : ℝ) ≤ η * (n:ℝ)^(k-1) := by
    rw [← Nat.cast_le (α := ℝ),Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at hf
    rw [one_div] at hr
    exact ((le_inv_mul_iff₀ (by positivity : (0:ℝ) < r+1)).mpr hf).trans
      (mul_le_mul_of_nonneg_right hr.le (by positivity))
  obtain ⟨S,w,hp,total,spread,supp⟩ := get n (by omega) kn adm F realF
  refine ⟨S,w,hp,total,?_,?_⟩
  · intro i
    obtain ⟨p,dj,s,all⟩ := supp i
    refine ⟨⟨p,?_,fun D des sub => many_of_count hk.le (by omega) des (all D des sub)⟩,dj⟩
    rw [← Nat.cast_le (α := ℝ),Nat.cast_mul]
    exact (le_inv_mul_iff₀ j).mp s
  intro T
  have zn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have le := spread T
  rw [div_eq_mul_inv,← mul_inv, inv_pow] at le
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow,← mul_assoc 2]
  apply (mul_le_mul_of_nonneg_left le (by positivity)).trans
  exact (mul_inv_cancel₀ (by positivity)).le

theorem all_indices (prop : PropositionTwo) (hk : k > t) (ht : 2 ≤ t)
    (hj : 2 ≤ J) (hg : 0 < γ) (hg' : γ < 1) (h : ℕ) :
    ∃ K m : ℕ, 1 ≤ K ∧ ∀ v, 1 ≤ v → v ≤ h → Obtain k t v J K m γ := by
  induction h with
  | zero => exact ⟨1,0,le_rfl,fun _ a b => by omega⟩
  | succ h ih =>
    obtain ⟨K,m,b,prev⟩ := ih
    obtain ⟨L,r,_,last⟩ := specialize prop hk ht (show 1 ≤ h+1 by omega) hj hg hg'
    refine ⟨K+L,m+r,by omega,?_⟩
    intro v hv vh
    by_cases eq : v = h+1
    · subst v
      exact last.weaken (by omega) (by omega)
    exact (prev v hv (by omega)).weaken (by omega) (by omega)

end
end Designs.Resolvable
