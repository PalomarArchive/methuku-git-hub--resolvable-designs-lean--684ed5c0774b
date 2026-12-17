module

public import ResolvableDesigns.FrameMaps

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing
variable {X Y A B U V I : Type} {x : X} {y z : Y} {D E : Frame X Y}
  {M N : X → Y → ℤ} {r : Rect X Y} {c : ℤ}
variable {f : X → A} {g : Y → B} {a : A} {b : B}
variable [Fintype I] {F : I → Frame X Y}

abbrev assemble (F : I → Frame X Y) : Frame X Y :=
  ⟨Σ i, (F i).Id,fun z => (F z.1).rect z.2,fun z => (F z.1).cost z.2,
    fun z => (F z.1).ok z.2⟩

theorem render_sum {M : I → X → Y → ℤ} (h : ∀ i, Renders (F i) (M i)) :
    Renders (assemble F) (fun x y => ∑ i, M i x y) := by
  unfold Renders at h
  choose w b v using h
  refine ⟨fun i => w i.1 i.2,fun i => b _ _,?_⟩
  intro x y
  dsimp only [assemble]
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => v i x y

theorem sum_fee (F : I → Frame X Y) (x y) :
    (assemble F).fee x y = ∑ i, (F i).fee x y := by
  simp only [Frame.fee,assemble,Fintype.sum_sigma]

theorem sum_joint (h : (assemble F).joint y z) : ∃ i, (F i).joint y z := by
  obtain ⟨i,v⟩ := h
  exact ⟨i.1,i.2,v⟩

theorem Renders.eq (h : Renders D M) (p : ∀ x y, M x y = N x y) : Renders D N :=
  (funext fun x => funext (p x)) ▸ h

abbrev transpose (D : Frame X Y) : Frame Y X :=
  ⟨D.Id,fun i => ⟨(D.rect i).i,(D.rect i).j,(D.rect i).a,(D.rect i).b⟩,D.cost,D.ok⟩

theorem Renders.transpose (h : Renders D M) :
    Renders (Rectangles.transpose D) (fun y x => M x y) := by
  obtain ⟨w,z,g⟩ := h
  refine ⟨w,z,?_⟩
  intro y x
  refine Eq.trans ?_ (g x y)
  exact sum_congr rfl fun i _ => congrArg (w i * ·) (mul_comm _ _)

theorem transpose_fee (D : Frame X Y) (x y) : (transpose D).fee y x = D.fee x y := by
  apply sum_congr rfl
  intro i _
  have t : ((transpose D).rect i).uses y x ↔ (D.rect i).uses x y := and_comm
  by_cases h : (D.rect i).uses x y
  · rw [ite_eq_left (t.mpr h),ite_eq_left h]
  · rw [ite_eq_right (mt t.mp h),ite_eq_right h]

end
end Designs.Resolvable.Rectangles
