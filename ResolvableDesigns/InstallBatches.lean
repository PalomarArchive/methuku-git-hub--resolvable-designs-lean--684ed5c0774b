module

public import ResolvableDesigns.BatchProgress

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Exchange
variable {ι : Type} [DecidableEq ι] {n k t m q r w L b c : ℕ} {a p η κ C ε : ℝ}
  {S A : Finset ι} {i j : ι} {x : Fin n} {y : Fin r} {V : Finset (Fin n)}
  {D G F : Family n k} {h : Journal ι n k} {K : Board n r} {e : Entry n k}
variable {J : ι → Task n r q}

structure Fits (A : Finset ι) (J : ι → Task n r q) (K : Board n r)
    (G F : Family n k) (t m w b c : ℕ) (κ η : ℝ) : Prop where
  cap : Capacity A J K m w b c
  roots : ∀ i ∈ A, ((J i).l:ℝ) ≤ κ*m
  pack : IsPacking t G
  slack : ∃ δ ε : ℝ, (delta 1 F:ℝ) ≤ δ*(n:ℝ)^(k-1) ∧
    (delta 1 G:ℝ)+c+q*w ≤ ε*(n:ℝ)^(t-1) ∧ δ + 2*ε*2^k ≤ auxiliaryTolerance k η

omit [DecidableEq ι] in
theorem Fits.forbidden_bound (g : Fits A J K G F t m w b c κ η)
    (ht : 2 ≤ t) (hk : t < k) (sub : S ⊆ A) (v : Progress J K G F t m w S h) :
    (delta 1 (forbidden t F (G ∪ h.total)):ℝ) ≤ auxiliaryTolerance k η * (n:ℝ)^(k-1) := by
  obtain ⟨δ,ε,hf,u,z⟩ := g.slack
  have d := (delta_union 1 G h.total).trans (Nat.add_le_add_left
    (v.used.deg g.cap sub) (delta 1 G))
  have e : (delta 1 (G ∪ h.total):ℝ) ≤ ε*(n:ℝ)^(t-1) := by
    have l := Nat.cast_le (α := ℝ) |>.mpr d
    push_cast at l
    linarith only [u,l]
  exact (forbidden_small (by omega) hk hf e).trans (mul_le_mul_of_nonneg_right z (by positivity))

theorem Fits.advances (g : Fits A J K G F t m w b c κ η)
    (ht : 2 ≤ t) (hk : t < k) (base : AuxiliaryLaw k n m a η)
    (switch : SwitchLaw k q m κ η C) (pos : 0 ≤ C) :
    Advances A (rootsOf J) (8*a) (C/(m:ℝ)^(k-1)) (Progress J K G F t m w) := by
  intro S sub i u hi h _ v
  let X := available J K h S w i
  have out : (J i).roots.inside X := away_roots J K h S w i
  obtain ⟨e,law,t⟩ := local_entry base switch (g.cap.room sub v.size u) out (g.roots i u)
    (g.forbidden_bound ht hk sub v) pos (J i).tones i (B := rootsOf J) rfl
  refine ⟨e,law,?_,fun j => v.extend hk ht hi (t j).1 (t j).2.1 (t j).2.2⟩
  exact fun j _ z => position (t j).2.2 (fun y => (out y).mono_left (t j).1) z

def visitSize (n k b c : ℕ) (a : ℝ) :=
  4*((n:ℝ)+1)*((k:ℝ)+1)*n^k ≤ exp ((8*a)^k * min (4*(b:ℝ)) (4*(c:ℝ))/4)

def rate (k b c m : ℕ) (a C : ℝ) :=
  batchRate k (C/(m:ℝ)^(k-1)) (8*a) (4*b) (4*c)

/-- All requests are fixed before sampling. The bound is for unlabelled
blocks, summed over all possible assignments of the test to batches. -/
theorem install (ht : 2 ≤ t) (hk : t < k) (hn : 0 < n) (ha : 0 < a) (sa : 8*a ≤ 1)
    (pos : 0 ≤ C) (base : AuxiliaryLaw k n m a η) (switch : SwitchLaw k q m κ η C)
    (g : Fits A J K G F t m w b c κ η) (cut : visitSize n k b c a) :
    ∃ d : Draw (Family n k), d.Spread (rate k b c m a C) ∧
      ∀ j, Installed J K A G F t m w c (d.value j) := by
  refine run_batches hn (by positivity) sa (by positivity) ?_ ?_ cut
    (start g.pack) (g.advances ht hk base switch pos) _
    (fun _ v => v.done g.cap)
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr g.cap.total) (by norm_num)
  · exact fun x => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (g.cap.per x)) (by norm_num)

end
end Designs.Resolvable.Batches
