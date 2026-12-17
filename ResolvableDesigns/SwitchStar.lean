module

public import ResolvableDesigns.ExactReplies

@[expose] public section
namespace Designs.Resolvable.Select
open Finset
open scoped Classical
noncomputable section

open Requests Exchange Rectangles
variable {n k r t H : ℕ} {Ω I : Type} {x z : Fin n} {i j : Fin r}
  {L : Fin r → Finset (Fin r)} {K X Y W : Board n r}
variable {f g : Ω → Sheet n r} {S : Finset I}
variable {A : I → Fin r} {b v : I → Fin n} {u : Ω → I} {c : Fin r}

/-- A path has private colour a and private point b. -/
structure Wire (n r : ℕ) where
  a : Fin r
  b : Fin n

def state (x : Fin n) (i : Fin r) (P : Wire n r) (s : Bool) : Sheet n r :=
  if s then dot x P.a + dot P.b i else dot P.b P.a

def both (x : Fin n) (i : Fin r) (P : Wire n r) :=
  dot x P.a + dot P.b i + dot P.b P.a

theorem complementary (x : Fin n) (i : Fin r) (P : Wire n r) (s : Bool) :
    state x i P s + state x i P (!s) = both x i P := by
  cases s <;> simp [state,both,add_comm]

def mate (c : Fin r) (A : I → Fin r) (i h : I) := if i = h then c else A i

def star (x : Fin n) (c : Fin r) (A : I → Fin r) (v : I → Fin n)
    (S : Finset I) (h : I) :=
  ∑ i ∈ S, diag x (v i) (A i) c (decide (i = h))

theorem star_offer (z : ∀ i ∈ S, x ≠ v i)
    (d : ∀ i ∈ S, A i ≠ c) (l : ∀ i ∈ S, LocalPair L (A i) c) (u : Ω → I) :
    Offers L (fun ω => star x c A v S (u ω)) := by
  exact Offers.sum (a := fun i ω => diag x (v i) (A i) c (decide (i = u ω)))
    fun i h => Offers.one (z i h) (d i h) (l i h) _

def strip (x : Fin n) (c : Fin r) (A : I → Fin r) (v : I → Fin n) (S : Finset I) :=
  dot x c + ∑ i ∈ S, (dot x (A i) + dot (v i) c + dot (v i) (A i))

/-- Transpose the central colour with the chosen colour. One exchange
per arm covers the same cells for every choice. -/
theorem star_sum (x : Fin n) (c : Fin r) (A : I → Fin r) (v : I → Fin n)
    {h : I} (a : h ∈ S) :
    star x c A v S h + (dot x (A h) + ∑ i ∈ S, dot (v i) (mate c A i h)) =
      strip x c A v S := by
  have m (i) : diag x (v i) (A i) c (decide (i = h)) + dot (v i) (mate c A i h) =
      (dot x (A i) + dot (v i) c + dot (v i) (A i)) +
        if i = h then dot x c - dot x (A h) else 0 := by
    by_cases e : i = h
    · subst i; simp [diag,mate];abel
    · simp [diag,mate,e]
  unfold star strip
  rw [add_left_comm,← sum_add_distrib,sum_congr rfl (fun i _ => m i),
    sum_add_distrib,sum_ite_eq',ite_eq_left a]
  abel

end
end Designs.Resolvable.Select
