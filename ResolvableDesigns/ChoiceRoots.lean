module

public import ResolvableDesigns.SwitchStar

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
variable {P : I → Wire n r}

def colours (P : I → Wire n r) (h : I) := (P h).a

def first (x : Fin n) (c : Fin r) (P : I → Wire n r) (v : I → Fin n) (S : Finset I)
    (h : I) := dot x (P h).a + ∑ i ∈ S, dot (v i) (mate c (colours P) i h)

def tips (v : I → Fin n) (c : Fin r) (P : I → Wire n r) (S : Finset I) :=
  ∑ i ∈ S, (dot (v i) c + dot (v i) (P i).a)

/-- At the distinguished points one swap per arm supplies the outer
cells of one path and the middle cell of every other path. -/
theorem choose_one (x : Fin n) (a : ∀ ω, u ω ∈ S)
    (z : ∀ i ∈ S, (P i).b ≠ v i) (d : ∀ i ∈ S, (P i).a ≠ c)
    (l : ∀ i ∈ S, LocalPair L (P i).a c) :
    Offers L (fun ω => tips v c P S +
      (∑ i ∈ S, state x c (P i) (decide (i = u ω))) - first x c P v S (u ω)) := by
  let f := fun i ω => diag (P i).b (v i) (P i).a c (decide (i = u ω))
  have b := Offers.sum (S := S) (a := f) (fun i h => Offers.one (z i h) (d i h) (l i h) _)
  apply b.eq
  intro ω
  have g (i) : f i ω + dot (v i) (mate c (colours P) i (u ω)) =
      (dot (v i) c + dot (v i) (P i).a) + state x c (P i) (decide (i = u ω)) -
        if i = u ω then dot x (P (u ω)).a else 0 := by
    by_cases e : i = u ω
    · subst i; simp [f,diag,mate,state];abel
    · simp [f,diag,mate,state,e,colours];abel
  rw [eq_sub_iff_add_eq,first,add_left_comm,← sum_add_distrib,
    sum_congr rfl (fun i _ => g i),sum_sub_distrib,sum_add_distrib,
    sum_ite_eq',ite_eq_left (a ω),tips]
  abel

def further (x z : Fin n) (i c : Fin r) (P : I → Wire n r) (v : I → Fin n)
    (S : Finset I) :=
  tips v c P S + dot x c + dot z i + ∑ h ∈ S, dot z (P h).a

/-- For the complementary choice the root of the central block is z.
One star at z and a second at x suffice. -/
theorem choose_rest (a : ∀ ω, u ω ∈ S)
    (s : ∀ h ∈ S, z ≠ (P h).b) (p : ∀ h ∈ S, x ≠ v h)
    (d : ∀ h ∈ S, (P h).a ≠ c) (e : ∀ h ∈ S, (P h).a ≠ i)
    (l : ∀ h ∈ S, LocalPair L (P h).a c) (w : ∀ h ∈ S, LocalPair L (P h).a i) :
    Offers L (fun ω => further x z i c P v S +
      (∑ h ∈ S, state x i (P h) (!(decide (h = u ω)))) - first z c P v S (u ω)) := by
  have f := star_offer (A := colours P) (v := fun h => (P h).b) s e w u
  have g := star_offer (A := colours P) p d l u
  apply (f.add g).eq
  intro ω
  have m (h) :
      diag z (P h).b (colours P h) i (decide (h = u ω)) +
      diag x (v h) (colours P h) c (decide (h = u ω)) +
      dot (v h) (mate c (colours P) h (u ω)) =
        (dot (v h) c + dot (v h) (P h).a) + dot z (P h).a +
        state x i (P h) (!(decide (h = u ω))) +
        if h = u ω then dot x c + dot z i - dot z (P (u ω)).a else 0 := by
    by_cases r : h = u ω
    · subst h; simp [diag,state,mate,colours];abel
    · simp [diag,state,mate,r,colours];abel
  rw [eq_sub_iff_add_eq,first,add_left_comm,star,star,← sum_add_distrib,
    ← sum_add_distrib,sum_congr rfl (fun h _ => m h),sum_add_distrib,
    sum_ite_eq',ite_eq_left (a ω),further,tips]
  simp only [sum_add_distrib]
  abel

end
end Designs.Resolvable.Select
