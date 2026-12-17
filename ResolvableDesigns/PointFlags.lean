module

public import ResolvableDesigns.RepeatedGroup

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Filter
variable {n k t g r : ℕ} {p σ γ δ : ℝ} {H : Fin g → Option Bool} {u : Fin g} {s : Bool}
  {U : Finset (Fin g)} {R : Family n k} {X : Fin n → Fin g} {I : Fin r → Fin g}
  {x : Fin n} {i j : Fin r} {T : Face n k}

def flagsOf (R : Family n k) :=
  R.biUnion fun T => T.val.image (Prod.mk T)

theorem flag_mem : (T,x) ∈ flagsOf R ↔ T ∈ R ∧ x ∈ T.val := by
  constructor
  · intro v
    obtain ⟨U,m,g⟩ := mem_biUnion.mp v
    obtain ⟨y,t,e⟩ := mem_image.mp g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨m,t⟩
  · rintro ⟨a,b⟩
    exact mem_biUnion.mpr ⟨T,a,mem_image.mpr ⟨x,b,rfl⟩⟩

theorem flag_size (R : Family n k) : (flagsOf R).card = R.card*k := by
  rw [flagsOf,card_biUnion]
  · have e (T : Face n k) : (T.val.image (Prod.mk T)).card = k := by
      rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),T.property]
    simp [e]
  · intro T _ U _ ne
    apply disjoint_left.mpr
    intro z h t
    obtain ⟨_,_,rfl⟩ := mem_image.mp h
    obtain ⟨_,_,e⟩ := mem_image.mp t
    exact ne (congrArg Prod.fst e.symm)

def star (R : Family n k) (x : Fin n) := R.filter fun T => x ∈ T.val

theorem star_size (R : Family n k) (x : Fin n) : (star R x).card = degree R {x} := by
  simp [star,degree]

theorem flag_freq (R : Family n k) (x : Fin n) :
    ((flagsOf R).filter fun z => x ∈ ({z.2} : Finset (Fin n))).card = degree R {x} := by
  rw [← star_size]
  have e : (flagsOf R).filter (fun z => x ∈ ({z.2} : Finset (Fin n))) =
      (star R x).image (fun T => (T,x)) := by
    ext ⟨T,y⟩
    rw [mem_filter,flag_mem,mem_singleton]
    constructor
    · rintro ⟨⟨v,t⟩,rfl⟩
      exact mem_image.mpr ⟨T,mem_filter.mpr ⟨v,t⟩,rfl⟩
    · intro h
      obtain ⟨U,u,e⟩ := mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨mem_filter.mp u,rfl⟩
  rw [e,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

def weight (R : Family n k) (V : Finset (Fin n)) := ∑ x ∈ V, degree R {x}

attribute [-instance] Nat.decidableForallFin in
theorem weight_hits (R : Family n k) (X : Fin n → Fin g) (U : Finset (Fin g)) :
    weight R (pre X U) = (hits (flagsOf R) (fun z => {z.2}) (belongs U) X).card := by
  unfold weight
  simp_rw [← flag_freq R,card_filter]
  rw [sum_comm,hits,card_filter]
  apply sum_congr rfl
  intro z _
  simp [belongs]

end
end Designs.Resolvable.ArrayPlan
