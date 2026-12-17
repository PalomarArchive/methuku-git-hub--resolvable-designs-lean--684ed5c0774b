module

public import ResolvableDesigns.FamilyBound
public import ResolvableDesigns.ExactBoard

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {n k q : ℕ} {U : Fin n → Finset (Fin q)} {V : Finset (Fin n)} {C : ℝ}
  {D : Family n k} {T R : Face n k} {x : Fin n} {i j : Fin q}
  {c d : Colouring n k q}

def board (U : Fin n → Finset (Fin q)) : Board n q :=
  fun i => univ.filter (fun x => i ∈ U x)

@[simp] theorem board_mem : x ∈ board U i ↔ i ∈ U x := by simp [board]

structure Fills (D : Family n k) (U : Fin n → Finset (Fin q))
    (c : Colouring n k q) : Prop where
  paint : Paint D (board U) c
  all : cells c = board U

def ways (D : Family n k) (U : Fin n → Finset (Fin q)) :=
  univ.filter (Fills D U)

@[simp] theorem ways_mem : c ∈ ways D U ↔ Fills D U c := by simp [ways]

theorem exact_iff : Exchange.Exact D (board U) ↔ (ways D U).Nonempty := by
  constructor
  · rintro ⟨c,p,v⟩
    exact ⟨c,ways_mem.mpr ⟨p,v⟩⟩
  · rintro ⟨c,h⟩
    exact ⟨c,(ways_mem.mp h).paint,(ways_mem.mp h).all⟩

namespace Fills

theorem family (h : Fills D U c) : D ∈ families k U := by
  apply mem_families.mpr
  intro x
  have e := (h.paint.row_count x).symm
  rw [h.all] at e
  simpa [through,degree] using e

theorem labels_exist (h : Fills D U c) (x : Fin n) :
    ∃ a : (U x) ≃ (through D x), ∀ i, (a i).val ∈ c i.val := by
  have e (i : U x) : ∃ T : through D x, T.val ∈ c i.val := by
    have z : x ∈ cells c i.val := by rw [h.all,board_mem];exact i.property
    obtain ⟨T,t,u⟩ := cell_mem.mp z
    exact ⟨⟨T,mem_through.mpr ⟨h.paint.sub _ t,u⟩⟩,t⟩
  choose a ha using e
  have inj : Function.Injective a := by
    intro i j v
    exact Subtype.ext (h.paint.unique _ _ _ (ha i) (v.symm ▸ ha j))
  have eq : Fintype.card (U x) = Fintype.card (through D x) := by
    rw [Fintype.card_coe,Fintype.card_coe,mem_families.mp h.family]
  exact ⟨Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).mpr ⟨inj,eq⟩),ha⟩

def labels (h : Fills D U c) : Labels D U := fun x => (h.labels_exist x).choose

theorem assigned (h : Fills D U c) (x : Fin n) (i : U x) :
    (h.labels x i).val ∈ c i.val := (h.labels_exist x).choose_spec i

theorem same (h : Fills D U c) (m : T ∈ c i) (t : x ∈ T.val) (u : i ∈ U x) :
    (h.labels x ⟨i,u⟩).val = T := by
  by_contra ne
  exact disjoint_left.mp (h.paint.proper i _ (h.assigned x ⟨i,u⟩) T m ne)
    (mem_through.mp (h.labels x ⟨i,u⟩).property).2 t

end Fills

end
end Designs.Resolvable.Omissions
