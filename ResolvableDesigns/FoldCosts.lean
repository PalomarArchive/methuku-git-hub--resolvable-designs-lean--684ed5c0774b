module

public import ResolvableDesigns.ClassSizes

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing
variable {V U W A B : Type}
  {X : A → V} {Y : B → V} {F : Numbering X U} {H : Numbering Y W}
  {D : Frame (V × Slot U) (V × Slot W)} {w : V × V → ℤ} {c : ℤ}
variable [Fintype V] [Fintype U] [Fintype W] [Fintype A] [Fintype B]

omit [Fintype A] [Fintype B] in
theorem folded_fee (F : Numbering X U) (H : Numbering Y W)
    (D : Frame (V × Slot U) (V × Slot W)) (p : ∀ i, 0 ≤ w i) (a : A) (b : B) :
    (D.map F.get H.get).fee a b + w (X a,Y b) ≤
      push F.get H.get (fun x y => D.fee x y + w (x.1,y.1)) a b := by
  simp only [push,sum_add_distrib]
  refine add_le_add (map_budget _ _ _ _ _) ?_
  have h (x : V × Slot U) (y : V × Slot W) := p (x.1,y.1)
  have g (x : V × Slot U) : 0 ≤ ∑ y ∈ fibre H.get b, w (x.1,y.1) :=
    sum_nonneg fun y _ => h x y
  apply le_trans _ (single_le_sum (fun x _ => g x) (in_fibre.mpr (F.back a)))
  apply le_trans _ (single_le_sum (fun y _ => h (F.put a) y) (in_fibre.mpr (H.back b)))
  rw [(F.slot a).1,(H.slot b).1]

omit [Fintype A] in
theorem fold_sum (F : Numbering X U) (H : Numbering Y W)
    (M : V × Slot U → V × Slot W → ℤ)
    (s : ∀ x j, ∑ y, M x (y,j) ≤ c) (p : 0 ≤ c) (a : A) (i : W) :
    ∑ b ∈ fibre H.num i, push F.get H.get M a b ≤ 16*c := by
  unfold push
  rw [sum_comm]
  have h (x) : (∑ b ∈ fibre H.num i, ∑ y ∈ fibre H.get b, M x y) ≤ 4*c := by
    rw [H.sum_class]
    exact (sum_le_sum fun j _ => s x (j,i)).trans_eq (by simp)
  apply (sum_le_sum fun x _ => h x).trans
  rw [sum_const,nsmul_eq_mul]
  have z : ((fibre F.get a).card:ℤ) ≤ 4 := by exact_mod_cast F.four a
  apply (mul_le_mul_of_nonneg_right z (mul_nonneg (by decide) p)).trans
  omega

structure Listed (D : Frame A B) (Z : A → B → ℤ) (i : A → U) (j : B → W)
    (c : ℤ) (m : ℕ) : Prop where
  row : ∀ a v, ∑ b ∈ fibre j v, (D.fee a b + Z a b) ≤ c
  col : ∀ b u, ∑ a ∈ fibre i u, (D.fee a b + Z a b) ≤ c
  near : ∀ b, (partners D b).card ≤ 4100*m
  universal : ∀ K, Balanced K → Bounded 1 K → (∀ a b, Z a b ≠ 1 → K a b = 0) → Renders D K

theorem Padded.fold (h : Padded w D c) (F : Numbering X U) (H : Numbering Y W)
    (p : ∀ i, 0 ≤ w i) (z : 0 ≤ c) :
    Listed (D.map F.get H.get) (fun a b => w (X a,Y b)) F.num H.num
      (16*c) (Fintype.card V) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a v
    apply (sum_le_sum fun b _ => folded_fee F H D p a b).trans
    exact fold_sum F H _ h.row z a v
  · intro b u
    apply (sum_le_sum fun a _ => folded_fee F H D p a b).trans
    apply le_trans _ (fold_sum H F (fun y x => D.fee x y + w (x.1,y.1)) h.col z b u)
    exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)
  · intro b
    refine (map_few D F.get H.get b h.near).trans ?_
    apply (Nat.mul_le_mul_right _ (H.four b)).trans
    omega
  · intro K s l e
    have f : Function.LeftInverse F.get F.put := F.back
    have g : Function.LeftInverse H.get H.put := H.back
    have v : OnGroups (push F.put H.put K) w := by
      intro x y r i j
      by_contra t
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := push_support t
      rw [← ha,← hb,push_apply f.injective g.injective] at t
      apply t
      apply e
      rw [← (F.slot a).1,← (H.slot b).1,ha,hb]
      exact r
    have q := h.universal _ (push_balanced _ _ s) (push_bound f.injective g.injective l) v
    simpa only [push_back f g] using q.map F.get H.get

end
end Designs.Resolvable.Rectangles
