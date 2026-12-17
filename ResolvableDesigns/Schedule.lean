module

public import ResolvableDesigns.Proposition
public import ResolvableDesigns.Grouping

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t h v u : ℕ} {a : Schedule h} {γ : ℝ}

/-- The resolution count is only required at strength at least two. -/
def Target (t v : ℕ) (γ : ℝ) (D : Family n k) : Prop :=
  ResolvableDesign t v D ∧ (2 ≤ t → Many t v γ D)

def HasResolution (t v : ℕ) (G : Family n k) := ∃ D ⊆ G, ResolvableDesign t v D

def Hits (t h : ℕ) (w : History n k) : Prop :=
  ∀ v : ℕ, 1 ≤ v → v ≤ h → Admissible n k t v →
    ∃ j, First w (HasResolution t v) j ∧ Tau t v w j

def Goal (t : ℕ) (γ : ℝ) (a : Schedule h) (Φ : Rules n k a) (w : History n k) :=
  Success t a (fun i => Target t (step a i) γ) Φ w

/-- Paper II, Theorem 1. The same rules work for all requested error bounds. -/
def ResolvableMain : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ η : ℝ, 0 < η ∧
    ∃ Φ : (n : ℕ) → Family n k → (a : Schedule h) → Rules n k a,
      ∀ u : ℕ, 1 ≤ u → ∃ n₀ : ℕ, n₀ ≥ k ∧ ∀ n ≥ n₀, k ∣ n →
        ∀ F : Family n k, (delta t F : ℝ) ≤ η * B n k t →
          Except u F fun w =>
            Hits t h w ∧ ∀ a : Schedule h, Valid n k t a → Goal t γ a (Φ n F a) w

theorem to_goal {Φ : Rules n k a} {w : History n k}
    {p : Stage a → Family n k → Prop} (s : Success t a p Φ w)
    (ok : ∀ i D, p i D → Target t (step a i) γ D) : Goal t γ a Φ w := by
  obtain ⟨r,time,good,dj⟩ := s
  exact ⟨r,time,fun i => ⟨(good i).1,(good i).2.1,ok i _ (good i).2.2⟩,dj⟩

/-- Select J using Lemma I.2 first. Only then specialize Proposition 2
and take a common K over the finitely many indices. -/
theorem scheduled (lemmaI2 : Prescribing) (prop : PropositionTwo)
    (hk : k > t) (ht : 1 ≤ t) (hh : 1 ≤ h) (hg : 0 < γ) (hg' : γ < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ u : ℕ, 1 ≤ u → ∃ n₀ : ℕ, n₀ ≥ k ∧ ∀ n ≥ n₀, k ∣ n →
      ∀ F : Family n k, (delta t F : ℝ) ≤ η * B n k t →
      ∀ a : Schedule h, Valid n k t a → ∃ Φ, Except u F (Goal t γ a Φ) := by
  by_cases e : t = 1
  · subst t
    obtain ⟨J,hj,get⟩ := lemmaI2 k 1 h hk ht hh
    have jp : (0:ℝ) < J := Nat.cast_pos.mpr (by omega)
    refine ⟨min (1/4) (J:ℝ)⁻¹,lt_min (by norm_num) (inv_pos.mpr jp),?_⟩
    intro u hu
    obtain ⟨m,b,go⟩ := get 1 u le_rfl hu
    refine ⟨m,b,?_⟩
    intro n hn kn F hf a _
    have small : J*1*delta 1 F ≤ B n k 1 := by
      rw [Nat.mul_one,← Nat.cast_le (α := ℝ),Nat.cast_mul]
      exact (le_inv_mul_iff₀ jp).mp (hf.trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
    obtain ⟨Φ,Z,sub,err,ok⟩ := go n hn (units h hh) (valid_units hh kn) F small
      (fun _ => {∅}) (fun _ => empty_hyp)
    refine ⟨grouped hh Φ a,Z,sub,err,fun w hw hz => ?_⟩
    exact to_goal (unit_success (ok w hw hz) a) (fun _ _ des => ⟨des,fun bad => by omega⟩)
  have h2 : 2 ≤ t := by omega
  obtain ⟨J,hj,get⟩ := scheduled_of_prescribing lemmaI2 k t h hk h2 hh γ hg hg'
  obtain ⟨K,m,hK,laws⟩ := all_indices prop hk h2 hj hg hg' h
  have jp : (0:ℝ) < (J*K : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hK)
  refine ⟨min (1/4) ((J*K : ℕ):ℝ)⁻¹,lt_min (by norm_num) (inv_pos.mpr jp),?_⟩
  intro u hu
  obtain ⟨r,b,go⟩ := get K u hK hu
  refine ⟨r+m,by omega,?_⟩
  intro n hn kn F hf a va
  have small : J*K*delta t F ≤ B n k t := by
    rw [← Nat.cast_le (α := ℝ),Nat.cast_mul (J*K)]
    exact (le_inv_mul_iff₀ jp).mp (hf.trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  obtain ⟨Φ,Z,sub,err,ok⟩ := go n (by omega) kn a va F small
    (fun i => laws _ (positive a i) ((level_bounds i).1.trans (level_bounds i).2)
      n (by omega) kn (va i))
  exact ⟨Φ,Z,sub,err,fun w hw hz =>
    to_goal (ok w hw hz) (fun _ _ many => ⟨many.1,fun _ => many⟩)⟩

theorem hits {w : History n k} {Φ : (a : Schedule h) → Rules n k a}
    (success : ∀ a, Valid n k t a → Goal t γ a (Φ a) w) : Hits t h w := by
  intro v hv vh adm
  let a : Schedule h :=
    ⟨⟨⟨1,Nat.lt_succ_of_le (hv.trans vh)⟩,fun _ => ⟨v,Nat.lt_succ_of_le vh⟩⟩,le_rfl,
      fun _ => hv,by change (∑ _ : Fin 1, v) ≤ h; simpa using vh⟩
  let i : Stage a := ⟨0,Nat.zero_lt_one⟩
  have eq : level a i = v := by
    have hs : ∀ j : Stage a, j ≤ i := fun j => Nat.le_of_lt_succ j.isLt
    simp only [level,hs,ite_true]
    change (∑ _ : Fin 1, v) = v
    simp
  obtain ⟨r,time,ok,_⟩ := success a (fun _ => adm)
  have tau := time i
  rw [eq] at tau
  refine ⟨r i,⟨tau.1,⟨_,(ok i).2.1,(ok i).2.2.1⟩,?_⟩,tau⟩
  rintro j hj ⟨D,sub,design,_⟩
  apply tau.2.2 j hj
  intro e
  exact (design.2 e).symm.le.trans (card_le_card (filter_subset_filter _ sub))

end
end Designs.Resolvable
