module

public import ResolvableDesigns.TileGround
import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q : ℕ} {V : Finset (Fin n)} {T : Tiles k m V}
  {x : Fin n} {i : Fin m} {j : Fin q} {f : Fin 3 → Fin q} {w : Word m}
  {D B : Family n k} {C Z : Board n q} {ε η β ρ : ℝ}

def wordLoss (k : ℕ) := 1/(100*(k:ℝ))

theorem wordLoss_pos (hk : 1 ≤ k) : 0 < wordLoss k := by
  have u : (0:ℝ) < k := Nat.cast_pos.mpr hk
  unfold wordLoss
  positivity

theorem Tiles.words_enough (T : Tiles k m V) (hk : 1 ≤ k) :
    (24/5:ℝ)^m ≤ (univ : Finset (Word m)).card * exp (-(wordLoss k*T.ground.card)) := by
  have l : 24/5 ≤ (5:ℝ)*exp (-wordLoss k*(2*k)) := by
    have p : (0:ℝ) < k := Nat.cast_pos.mpr hk
    have u : -wordLoss k*(2*k)=-(1:ℝ)/50 := by
      unfold wordLoss
      field_simp
      ring
    rw [u]
    linarith only [add_one_le_exp (-(1:ℝ)/50)]
  rw [T.ground_card hk,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,
    show -(wordLoss k*((m:ℝ)*(2*k))) = m*(-wordLoss k*(2*k)) by ring,
    exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) l _

end
end Designs.Resolvable.Exchange
