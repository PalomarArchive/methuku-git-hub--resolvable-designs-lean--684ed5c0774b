module

public import ResolvableDesigns.Boards
public import ResolvableDesigns.RequestDraw

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}

/-- A hole in the main board, or an uncoloured ordinary block. -/
abbrev Task (n k r : ℕ) := (Fin n × Fin r) ⊕ Face n k
abbrev Tasks (n k r : ℕ) := Finset (Task n k r)

def demands (H : Board n r) (E : Family n k) : Tasks n k r :=
  univ.filter fun u => match u with
    | .inl (x,i) => x ∈ H i
    | .inr T => T ∈ E

def link (R : Family n k) (Y : Board n r) (x : Fin n) (i : Fin r) :=
  R.filter fun T => x ∈ T.val ∧ T.val.erase x ⊆ Y i

def menu (R : Family n k) (Y : Board n r) : Task n k r → Record n k r
  | .inl (x,i) => (link R Y x i).image (fun T => (T,i))
  | .inr T => (palette Y T).image (fun i => (T,i))

def atRow (x : Fin n) : Task n k r → Prop
  | .inl (y,_) => x = y
  | .inr T => x ∈ T.val

def atCol (i : Fin r) : Task n k r → Prop
  | .inl (_,j) => i = j
  | .inr _ => False

@[simp] theorem hole : (Sum.inl (x,i) : Task n k r) ∈ demands H E ↔ x ∈ H i := by
  simp [demands]

@[simp] theorem block : (Sum.inr T : Task n k r) ∈ demands H E ↔ T ∈ E := by
  simp [demands]

@[simp] theorem menu_hole {y : Fin n} {j : Fin r} :
    (T,i) ∈ menu R Y (.inl (y,j)) ↔ T ∈ link R Y y j ∧ j = i := by
  rw [menu,mem_image]
  constructor
  · rintro ⟨B,h,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨T,h,rfl⟩

@[simp] theorem menu_block {U : Face n k} :
    (T,i) ∈ menu R Y (.inr U) ↔ i ∈ palette Y U ∧ U = T := by
  simp [menu,and_comm]

theorem unique (away : ∀ i, Disjoint (H i) (Y i)) (dis : Disjoint R E) :
    ∀ a ∈ demands H E, ∀ b ∈ demands H E,
      ∀ z ∈ menu R Y a, z ∈ menu R Y b → a = b := by
  rintro (⟨x,i⟩|T) ha (⟨y,j⟩|U) hb ⟨B,l⟩ h g
  · obtain ⟨a,rfl⟩ := menu_hole.mp h
    obtain ⟨b,e⟩ := menu_hole.mp g
    subst j
    by_cases xy : x = y
    · rw [xy]
    · exact (disjoint_left.mp (away i) (hole.mp ha) ((mem_filter.mp b).2.2
        (mem_erase.mpr ⟨xy,(mem_filter.mp a).2.1⟩))).elim
  · exact (disjoint_left.mp dis (mem_filter.mp (menu_hole.mp h).1).1
      ((menu_block.mp g).2 ▸ block.mp hb)).elim
  · exact (disjoint_left.mp dis (mem_filter.mp (menu_hole.mp g).1).1
      ((menu_block.mp h).2 ▸ block.mp ha)).elim
  · exact congrArg Sum.inr ((menu_block.mp h).2.trans (menu_block.mp g).2.symm)

end
end Designs.Resolvable.Patch
