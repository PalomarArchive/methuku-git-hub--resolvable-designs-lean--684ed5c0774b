module

public import ResolvableDesigns.CentralPositions

@[expose] public section
namespace Designs.Resolvable.Select
open Finset
open scoped Classical
noncomputable section

open Requests Exchange Rectangles
variable {n k r t H : ℕ} {Ω I : Type} {x z : Fin n} {i j : Fin r}
  {L : Fin r → Finset (Fin r)} {K X Y W : Board n r}
variable {f g : Ω → Sheet n r} {S : Finset I}
variable {h : ℕ}
open Centres ArrayPlan Filter Greedy
variable {C F P : Family n k} {δ η γ θ p : ℝ} {v g : ℕ}

/-- Only the first point of each central block needs to be named.
K reserves every cell of X and the fixed cells W. -/
def Ready (X Y : Board n r) (h H t : ℕ) (η : ℝ) :=
  ∃ (L : Fin r → Finset (Fin r)) (W K : Board n r),
    (∀ i, (L i).card ≤ H) ∧ Thin K t η ∧ (∀ i, X i ⊆ K i) ∧ (∀ i, W i ⊆ K i) ∧
    (∀ i, Disjoint (W i) (X i)) ∧
      Makes L h (fun J : Target X Y => mark W + mark J.board)

structure Room (k h : ℕ) (θ δ η γ : ℝ) : Prop where
  light : η ≤ θ
  palette : (h:ℝ)*η ≤ θ
  total : δ ≤ γ
  row : η + (h:ℝ)*δ ≤ γ
  column : η + h*η*k ≤ γ

theorem Ready.draw (a : Ready X Y h H t η) (sub : ∀ i, Y i ⊆ X i)
    (c : CentreLaw n k t h θ δ) (z : Room k h θ δ η γ) (l : 0 < δ)
    (pk : IsPacking t P) (d : (delta 1 P:ℝ) ≤ θ*(n:ℝ)^(t-1))
    (e : (delta 1 F:ℝ) ≤ θ*(n:ℝ)^(k-1)) :
    ∃ b : Draw (Family n k), b.Spread (γ/(n:ℝ)^(k-t)) ∧
      ∀ i, Central X Y F P (b.value i) t (H*H) H γ := by
  obtain ⟨L,W,K,y,s,x,w,q,I,inst,J,m,o⟩ := a
  let ω : Target X Y := ⟨Y,sub,fun _ => rfl,fun _ => rfl⟩
  have u : J.main ω ≤ mark K := by
    apply (Script.main_le o ω).trans
    change mark W + mark Y ≤ _
    rw [← mark_join (fun i => (q i).mono_right (sub i))]
    intro a b
    have t : (W ⊔ Y) b ⊆ K b := union_subset (w b) ((sub b).trans (x b))
    by_cases f : a ∈ (W ⊔ Y) b
    · rw [unit_occupied f,unit_occupied (t f)]
    · simpa only [mark,ite_eq_right f] using (bit K a b).1
  obtain ⟨b,f,r⟩ := c J.pattern K univ (m.light ω u s z.light z.palette) F P pk d e
  refine ⟨b,fun T => (f T).trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right z.total (by positivity)) _),?_⟩
  intro i
  have a := r i
  obtain ⟨M,R⟩ := a.placed
  refine ⟨a.pack,a.prev,a.safe,a.degree.trans
    (mul_le_mul_of_nonneg_right z.total (by positivity)),?_⟩
  have t := m.thin R ω u s z.row z.column a.degree
  rw [← R.image]
  apply plan_of_offers (W := W ⊔ J.stock M) R.inj
    (fun y => (x y).trans subset_union_left)
    (fun y => union_subset_union (w y) Subset.rfl)
    (fun y => disjoint_union_left.mpr
      ⟨q y,(Script.stock_clear R y).mono_right (x y)⟩)
    t y sub (fun ω j => J.paint j ω)
  apply (m.install R o).eq
  intro j
  rw [mark_join (fun y => (Script.stock_clear R y).symm.mono_left (w y))]
  abel

def Form (g n k t v h H : ℕ) (p η : ℝ) :=
  k ∣ n → Admissible n k t v →
    ∀ X Y : Board n (classes n k t v), Grouped g p X → (∀ i, Y i ⊆ X i) →
      Ready X Y h H t η

def Symbolic : Prop :=
  ∀ k t v : ℕ, k > t → 2 ≤ t → 1 ≤ v →
    ∃ h : ℕ, ∀ η : ℝ, 0 < η →
    ∃ (g H : ℕ) (p : ℝ), 0 < p ∧ 2*p < 1 ∧ 4*p ≤ η ∧ Grid k g p ∧
      ∀ᶠ n : ℕ in atTop, Form g n k t v h H p η

theorem Symbolic.central (b : Symbolic) : CentralConstruction := by
  intro k t v hk ht hv γ a
  obtain ⟨h,s⟩ := b k t v hk ht hv
  obtain ⟨δ,u,w⟩ := ((smaller _ a).and (shrink (x := (h:ℝ)+1)
    (by positivity) (half_pos a))).exists
  obtain ⟨θ,z,c⟩ := centre_law hk ht h u.1
  obtain ⟨η,l,j,f⟩ := ((smaller _ z).and ((shrink (x := (h:ℝ)+1) (by positivity) z).and
    (shrink (x := (h:ℝ)*k+1) (by positivity) (half_pos a)))).exists
  have hp := l.1
  have extra : 0 ≤ (h:ℝ)*η*k := by positivity
  have e : Room k h θ δ η γ :=
    ⟨l.2,by linarith only [j,l.1],u.2,by linarith only [f,w,u.1,extra],by linarith only [a,f]⟩
  obtain ⟨g,H,p,r,t,b,d,v⟩ := s η l.1
  refine ⟨g,H*H,H,p,θ,r,t,b.trans (by linarith only [f,a,extra]),d,z,?_⟩
  filter_upwards [v,c] with n y q dvd adm F P pk _ low host X Y grp sub
  exact (y dvd adm X Y grp sub).draw sub q e u.1 pk low host

theorem proposition_of_symbolic (s : Symbolic) : PropositionTwo :=
  proposition_of_central s.central

end
end Designs.Resolvable.Select
