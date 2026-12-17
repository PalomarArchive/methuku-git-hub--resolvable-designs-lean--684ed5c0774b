module

public import ResolvableDesigns.PrescribedOmissions

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} {n k q : ℕ} {V F : Finset (Fin n)}
  {U : Fin n → Finset (Fin q)} {c : Colouring n k q} {D : Family n k}
  {Z A : Board n q} {W : Finset X} {Y : X → Board n q} {ω C : ℝ}
  {a t : ℝ} {w : X}
open Greedy
variable {B : Family n k} {η ε : ℝ}
  {β ρ : ℝ} {M : ℕ}

theorem restrict_count (hk : 1 ≤ k) (B : Family n k) (V : Finset (Fin n)) :
    (B ∩ within k V).card ≤ V.card * delta 1 B := by
  have sub : B ∩ within k V ⊆ V.biUnion (through B) := by
    intro T h
    obtain ⟨m,v⟩ := mem_inter.mp h
    obtain ⟨x,u⟩ := card_pos.mp (hk.trans_eq T.property.symm)
    exact mem_biUnion.mpr ⟨x,mem_within.mp v u,mem_through.mpr ⟨m,u⟩⟩
  have h (x : Fin n) : (through B x).card ≤ delta 1 B := by
    simpa [through,degree] using degree_le_delta B (⟨{x},card_singleton _⟩ : Face n 1)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := V) (fun x _ => h x)

theorem restricted_forbidden (hk : 1 ≤ k) (b : (delta 1 B:ℝ) ≤ η*(V.card:ℝ)^(k-1)) :
    ((B ∩ within k V).card:ℝ) ≤ η*(V.card:ℝ)^k := by
  have u : ((B ∩ within k V).card:ℝ) ≤ V.card*(delta 1 B:ℝ) := by
    exact_mod_cast restrict_count hk B V
  refine (u.trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))).trans_eq ?_
  rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel hk]

theorem Supports.full_avoid (h : Supports W Y V F (B ∩ within k V) ω ε D) :
    Supports W Y V F B ω ε D :=
  ⟨h.internal,disjoint_left.mpr (fun T ht b =>
    disjoint_left.mp h.avoids ht (mem_inter.mpr ⟨b,mem_within.mpr (h.internal T ht)⟩)),
    h.linear,h.many⟩

theorem Supports.unfolded (h : Supports W Y V F B ω ε D) :
    ∃ Z : Board n q, (∀ i, Z i ⊆ V ∧ ((Z i).card:ℝ) ≤ 2*ε*V.card) ∧
      W.card * exp (-(ω*F.card)) ≤
        ((W.filter fun w => (∀ i, Y w i ⊆ V \ Z i) ∧
          Exchange.Exact D (fun i => (V \ Z i) \ Y w i)).card:ℝ) := by
  obtain ⟨Z,u,l,g⟩ := h.many
  refine ⟨Z,fun i => ⟨u i,?_⟩,?_⟩
  · have a : ((Z i).card:ℝ) ≤ area Z :=
      Nat.cast_le.mpr (single_le_sum (f := fun j => (Z j).card) (fun _ _ => Nat.zero_le _)
        (mem_univ i))
    linarith only [a,l,Nat.cast_nonneg (Z i).card (α := ℝ)]
  · refine g.trans_eq ?_
    congr 2
    ext w
    rw [possible,legal,mem_filter,mem_filter,mem_filter,and_assoc,available,board_colours]
    rfl

end
end Designs.Resolvable.Omissions
