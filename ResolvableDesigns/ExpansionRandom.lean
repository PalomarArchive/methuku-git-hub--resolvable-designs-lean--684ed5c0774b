module

public import ResolvableDesigns.ExpansionImages
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Resolvable.Routing.Expansion
open Finset
open scoped Classical
noncomputable section

open Greedy Omissions Sampling
variable {V : Type} [Fintype V] [DecidableEq V] {S T A B : Finset V} {n s t : ℕ}
open Equiv

abbrev Trials (V : Type) := Fin 16 → Perm V

def permLaw (V : Type) [Fintype V] [DecidableEq V] : Draw (Perm V) :=
  uniformOn univ univ_nonempty

def random (V : Type) [Fintype V] [DecidableEq V] : Draw (Trials V) :=
  product fun _ => permLaw V

theorem perm_prob (S T : Finset V) :
    (permLaw V).prob (fun e => S.map e.toEmbedding ⊆ T) =
    (T.card.choose S.card:ℝ)/((Fintype.card V).choose S.card) := by
  have e := image_count S (univ : Finset V)
  simp only [subset_univ,filter_true,card_univ] at e
  have p : (0:ℝ) < (maps S S).card := by
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨Equiv.refl _,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
  rw [permLaw,uniform_prob,image_count,card_univ,e,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_right _ _ p.ne']

def confined (S T : Finset V) (f : Trials V) :=
  ∀ i ∈ univ, S.map (f i).toEmbedding ⊆ T

theorem same_prob {α : Type} {d : Draw α} {P : α → Prop} {a b : DecidablePred P} :
    @Draw.prob α d P a = @Draw.prob α d P b := by
  rw [Subsingleton.elim a b]

theorem prob (S T : Finset V) :
    (random V).prob (confined S T) =
    ((T.card.choose S.card:ℝ)/((Fintype.card V).choose S.card))^16 := by
  unfold random confined
  have h := product_test (fun _ : Fin 16 => permLaw V) univ
    (fun _ e => S.map e.toEmbedding ⊆ T)
  simp only [perm_prob,prod_const,card_univ,Fintype.card_fin] at h
  exact same_prob.trans h

end
end Designs.Resolvable.Routing.Expansion
