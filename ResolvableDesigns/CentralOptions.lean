module

public import ResolvableDesigns.CentralLoss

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

def options (t m : ℕ) (F P C : Family n k) (x : Fin n) (V : Finset (Fin n)) :=
  star k x \ (star k x ∩ forbidden t F (P ∪ C) ∪
    loss k x (full_points (auxCap k*m) x C) ∪ clashes k x V ∪ ∅)

structure Permitted (t m : ℕ) (F P C : Family n k) (x : Fin n) (V : Finset (Fin n))
    (T : Face n k) : Prop where
  root : x ∈ T.val
  away : Disjoint {T} (forbidden t F (P ∪ C))
  extra : ∀ y ∈ T.val, y ≠ x → degree C {y} < auxCap k*m
  free : Disjoint (T.val.erase x) V

theorem permitted {V : Finset (Fin n)} (l : T ∈ options t m F P C x V) :
    Permitted t m F P C x V T := by
  obtain ⟨s,a⟩ := mem_sdiff.mp l
  simp only [mem_union,not_or] at a
  have p := singleton_subset_iff.mp (mem_filter.mp s).2
  refine ⟨p,disjoint_singleton_left.mpr (fun z => a.1.1.1 (mem_inter.mpr ⟨s,z⟩)),
    ?_,no_clash p a.1.2⟩
  intro y b ne
  have v := no_loss p a.1.1.2 (⟨{y},card_singleton _⟩ : Face n 1)
    (singleton_subset_iff.mpr b)
  exact lt_of_not_ge fun h =>
    v (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,fun e => ne (mem_singleton.mp e).symm⟩)

structure Setup (t h m : ℕ) (δ : ℝ) (F P : Family n k) : Prop where
  pos : 0 < δ
  block : t < k
  strength : 2 ≤ t
  big : 2*k ≤ n
  many : 0 < m
  size : m = ⌊δ*(n:ℝ)^(t-1)⌋₊
  initial : (delta 1 P:ℝ) ≤ δ*(n:ℝ)^(t-1)
  host : (delta 1 F:ℝ) ≤ δ*(n:ℝ)^(k-1)
  loss : (factor k:ℝ)*(δ+2*((auxCap k+2:ℝ)*δ)*2^k) ≤ 1
  cells : (factor k:ℝ)*h*(1+k)*δ ≤ 1

theorem Setup.small (a : Setup t h m δ F P) (b : delta 1 C ≤ (auxCap k+1)*m) :
    factor k * delta 1 (forbidden t F (P ∪ C)) ≤ n^(k-1) := by
  have := a.pos
  have l : (m:ℝ) ≤ δ*(n:ℝ)^(t-1) := a.size ▸ Nat.floor_le (by positivity)
  have c := Nat.cast_le (α := ℝ) |>.mpr b
  push_cast at c
  have d : (delta 1 C:ℝ) ≤ ((auxCap k:ℝ)+1)*δ*(n:ℝ)^(t-1) := by
    linarith only [c,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (auxCap k:ℝ)+1)]
  have w := Requests.union_cap a.initial d
    (show δ+((auxCap k:ℝ)+1)*δ ≤ (auxCap k+2:ℝ)*δ by linarith)
  have z := forbidden_small (by have := a.strength;omega : 1 ≤ t) a.block a.host w
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) (factor k)),
    mul_le_mul_of_nonneg_right a.loss (by positivity : 0 ≤ (n:ℝ)^(k-1))]

end
end Designs.Resolvable.Centres
