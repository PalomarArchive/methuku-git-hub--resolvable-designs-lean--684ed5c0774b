module

public import ResolvableDesigns.ExchangeEntry
public import ResolvableDesigns.ForbiddenDegree

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Exchange
variable {ι : Type} {n k t m q r w L b c : ℕ} {a p η κ C ε : ℝ}
  {S A : Finset ι} {i j : ι} {x : Fin n} {y : Fin r} {V : Finset (Fin n)}
  {D G F : Family n k} {h : Journal ι n k} {K : Board n r} {e : Entry n k}

structure Task (n r q : ℕ) where
  l : ℕ
  roots : Roots n l
  names : Fin q ↪ Fin r
  tones : Fin 3 → Fin q

variable {J : ι → Task n r q}

def rootsOf (J : ι → Task n r q) (i : ι) := sites (J i).roots

def namesOf (J : ι → Task n r q) (i : ι) := univ.image (J i).names

def atName (J : ι → Task n r q) (S : Finset ι) (y : Fin r) :=
  S.filter fun i => y ∈ namesOf J i

def atPoint (J : ι → Task n r q) (S : Finset ι) (x : Fin n) :=
  S.filter fun i => x ∈ rootsOf J i

def usedAt (h : Journal ι n k) (S : Finset ι) (x : Fin n) :=
  S.filter fun i => x ∈ h.points i

def locked (J : ι → Task n r q) (K : Board n r)
    (h : Journal ι n k) (S : Finset ι) (y : Fin r) :=
  K y ∪ (atName J S y).biUnion h.points

def heavy (h : Journal ι n k) (S : Finset ι) (w : ℕ) :=
  univ.filter fun x => w ≤ (usedAt h S x).card

def available (J : ι → Task n r q) (K : Board n r) (h : Journal ι n k)
    (S : Finset ι) (w : ℕ) (i : ι) :=
  univ \ (rootsOf J i ∪ (namesOf J i).biUnion (locked J K h S) ∪ heavy h S w)

/-- Finite capacity conditions on the full schedule. Here w is a bound on
the number of auxiliary sets containing any point. -/
structure Capacity (A : Finset ι) (J : ι → Task n r q) (K : Board n r)
    (m w b c : ℕ) : Prop where
  pos : 0 < w
  roots : ∀ i ∈ A, 12 * (J i).l ≤ n
  locked : ∀ y, 6*q*((K y).card + (atName J A y).card*m) ≤ n
  sum : 6*A.card*m ≤ n*w
  per : ∀ x, (atPoint J A x).card ≤ c
  total : A.card ≤ b

theorem used_sum (size : ∀ i ∈ S, (h.points i).card = m) :
    ∑ x, (usedAt h S x).card = S.card*m := by
  simp only [usedAt,card_filter]
  rw [sum_comm]
  have e (i : ι) (u : i ∈ S) :
      (∑ x, if x ∈ h.points i then 1 else 0) = m := by
    rw [← card_filter,filter_mem_eq_inter,univ_inter,size i u]
  rw [sum_congr rfl e,sum_const,smul_eq_mul]

theorem Capacity.heavy_bound (cap : Capacity A J K m w b c)
    (sub : S ⊆ A) (size : ∀ i ∈ S, (h.points i).card = m) :
    6*(heavy h S w).card ≤ n := by
  have v : (heavy h S w).card*w ≤ S.card*m := by
    rw [← used_sum size,← smul_eq_mul,← sum_const]
    exact (sum_le_sum fun x t => (mem_filter.mp t).2).trans
      (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_right _ cap.pos
  rw [mul_assoc]
  have z := v.trans (Nat.mul_le_mul_right m (card_le_card sub))
  exact (Nat.mul_le_mul_left _ z).trans (by rw [← mul_assoc];exact cap.sum)

end
end Designs.Resolvable.Batches
