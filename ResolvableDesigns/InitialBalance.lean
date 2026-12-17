module

public import ResolvableDesigns.Copies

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
variable {G : Fin r → Finset (Fin r)} {l' g : ℕ} {p : Fin n → Fin l'} {c : ℤ}

theorem assemble_change (s : ∀ i, Y i ⊆ X i) (u : ∀ i, Near L q i i)
    (z : ∀ i j, D.joint i j → Near L q i j)
    (v : Listed D (mark X) p q c g) (t : 6 ≤ h) :
    Supply q L h (fun _ : Target X Y => 0) (fun J => mark J.board - mark Y)
      (fun x y => 2 * D.fee x y) := by
  have e (J : Target X Y) : Renders D (mark J.board - mark Y) := by
    obtain ⟨a,b,w⟩ := target_matrix s J
    exact v.universal _ a b w
  unfold Renders at e
  choose w a b using e
  have f (i : D.Id) := use_rect u (C := D.rect i)
    (fun l => z _ _ ⟨i,Or.inl rfl,Or.inr rfl,l⟩) t (D.ok i) (fun J => a J i)
  apply (Supply.sum (S := univ) (fun i _ => f i)).eq
  · intro _;simp
  · intro J
    funext x y
    simp only [Finset.sum_apply,zsmul_eq_mul]
    exact b J x y
  · intro x y
    change _ ≤ 2 * D.fee x y
    simp only [Frame.fee,Finset.sum_apply,mul_sum,mul_ite,mul_zero,le_refl]

theorem all_inputs (s : ∀ i, Y i ⊆ X i) (u : ∀ i, Near L q i i)
    (z : ∀ i j, D.joint i j → Near L q i j)
    (v : Listed D (mark X) p q c g) (t : 6 ≤ h) :
    Supply q L h (fun J : Target X Y => mark J.board) (fun _ => -mark Y)
      (fun x y => 2 * (D.fee x y + mark X x y)) := by
  have d := (marked_supply X Y u (by omega : 2 ≤ h)).add (assemble_change s u z v t)
  refine d.eq (fun _ => add_zero _) (fun _ => by abel) ?_
  intro x y
  change mark X x y + 2 * D.fee x y ≤ 2 * (D.fee x y + mark X x y)
  have := (Select.bit X x y).1
  omega

namespace Source
variable [Fintype V] {S : Source V Ω n r}

def atCell (S : Source V Ω n r) (x : Fin n) (i : Fin r) :=
  univ.filter fun v => S.x v = x ∧ S.i v = i

def localBits (S : Source V Ω n r) (x i) (ω : Ω) (v : ↥(S.atCell x i)) := S.bit ω v

theorem positions (S : Source V Ω n r) (x i) :
    S.density x i = ((S.atCell x i).card:ℤ) := by
  simp only [density,Finset.sum_apply,dot,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem off_total (S : Source V Ω n r) (x i ω) :
    ∑ j, need (S.localBits x i ω j) = S.density x i - S.active ω x i := by
  have e := sum_attach (S.atCell x i) (fun v => need (S.bit ω v))
  apply e.trans
  unfold atCell
  rw [sum_filter]
  simp only [density,active,Finset.sum_apply,← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  cases S.bit ω v <;> simp [need,dot]

theorem fixed {b : Sheet n r} (h : S.Feeds q L h a (fun _ => b) M) (x i) :
    Fixed (S.localBits x i) := by
  intro ω θ
  have v := h.change ω θ
  rw [sub_self] at v
  rw [off_total,off_total,sub_eq_zero.mp v]

end Source

end
end Designs.Resolvable.Inputs
