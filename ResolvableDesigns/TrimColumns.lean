module

public import ResolvableDesigns.CollisionBound

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k q M : ℕ} {S : Board n q} {V F : Finset (Fin n)}
  {A Z : Board n q} {c d : Colouring n k q} {D E : Family n k}
  {T R : Face n k} {i j : Fin q} {B : Family n k}

/-- Round each available column down to a multiple of k before
sampling. Fewer than k cells per column are set aside. -/
def cut (k : ℕ) (G : Finset (Fin n)) :=
  (exists_subset_card_eq (Nat.div_mul_le_self G.card k)).choose

theorem cut_sub (k : ℕ) (G : Finset (Fin n)) : cut k G ⊆ G :=
  (exists_subset_card_eq (Nat.div_mul_le_self G.card k)).choose_spec.1

theorem cut_size (k : ℕ) (G : Finset (Fin n)) : (cut k G).card = G.card/k*k :=
  (exists_subset_card_eq (Nat.div_mul_le_self G.card k)).choose_spec.2

theorem cut_lower (hk : 1 ≤ k) (G : Finset (Fin n)) : G.card ≤ (cut k G).card+k := by
  rw [cut_size,mul_comm]
  have e := Nat.mod_add_div G.card k
  have t := Nat.mod_lt G.card hk
  omega

def trim (k : ℕ) (V : Finset (Fin n)) (A : Board n q) : Board n q :=
  fun i => cut k (V \ A i)

theorem trim_sub (k : ℕ) (V : Finset (Fin n)) (A : Board n q) (i : Fin q) :
    trim k V A i ⊆ V := (cut_sub _ _).trans sdiff_subset

theorem trim_ready (hk : 1 ≤ k) (h : 2*(F.card+k) ≤ V.card) (a : Prescribes F A) :
    Ready k V.card (trim k V A) := by
  refine ⟨by omega,hk,?_,fun i => card_le_card (trim_sub _ _ _ i),fun i => ⟨_,cut_size _ _⟩⟩
  intro i
  have g := card_le_card (a.inside i)
  have u : V.card ≤ (V \ A i).card + (A i).card := card_le_card_sdiff_add_card
  have e := cut_lower hk (V \ A i)
  unfold trim
  omega

theorem trim_loss (hk : 1 ≤ k) (s : F ⊆ V) (a : Prescribes F A) :
    q*V.card ≤ area (trim k V A) + F.card + q*k := by
  have e (i : Fin q) : V.card ≤ (trim k V A i).card + (A i).card + k := by
    have u := card_sdiff_add_card_eq_card ((a.inside i).trans s)
    have l := cut_lower hk (V \ A i)
    unfold trim
    omega
  have g := sum_le_sum (s := univ) fun i _ => e i
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at g
  rw [← a.area_eq]
  exact g

end
end Designs.Resolvable.Omissions
