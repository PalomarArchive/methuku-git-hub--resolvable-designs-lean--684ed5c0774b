module

public import ResolvableDesigns.CombineInputs

@[expose] public section
namespace Designs.Resolvable.Inputs
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network
variable {n r h l : ℕ} {Ω V A B : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r}
variable {P : Wire n r}

theorem local_swap {u v : Fin r} (m : LocalPair L u v) : LocalPair L v u := by
  intro y h
  exact (m y h.symm).symm

theorem cell_choice (x : Fin n) (i : Fin r) (s : Ω → Bool)
    (e : P.a ≠ i) (a : LocalPair L P.a i) (d : 2 ≤ h)
    (u : x ∈ K P.a) (v : P.b ∈ K i) :
    Fresh K L h (fun ω => (if s ω then dot x i else 0) + state x i P (!(s ω)))
      (tick i + tick P.a) := by
  refine Fresh.defer (R := fun _ : Unit => {i,P.a}) ?_ ?_ ?_
  · intro _
    exact (card_insert_le _ _).trans (by simpa using d)
  · simp [tab,e.symm]
  · intro z m
    have b : x ≠ z () := fun f => m () P.a (by simp) (f ▸ u)
    have c : P.b ≠ z () := fun f => m () i (by simp) (f ▸ v)
    have g := (Offers.one b e.symm (local_swap a) (fun ω => !(s ω))).add
      (Offers.one c e a (fun ω => !(s ω)))
    apply (g.makes h).eq
    intro ω
    cases s ω <;> simp [Select.diag,state,spreadRow,e.symm] <;> abel

def single (x : Fin n) (i : Fin r) (s : Ω → Bool) : Source Unit Ω n r where
  x := fun _ => x
  i := fun _ => i
  bit := fun ω _ => !(s ω)
  group := fun _ => univ
  symm := fun _ _ _ => mem_univ _
  small := by simp

theorem cell_supply (x : Fin n) (s : Ω → Bool) (t : Near L q i i) (d : 2 ≤ h) :
    Supply q L h (fun ω => if s ω then dot x i else 0)
      (fun ω => -(if s ω then dot x i else 0)) (dot x i) := by
  refine ⟨Unit,inferInstance,single x i s,by simp [Source.density,single],?_,?_⟩
  · intro ω θ
    cases a : s ω <;> cases b : s θ <;> simp [Source.active,single,a,b]
  · intro K P v
    have e : (P ()).a ≠ i := v.free () () rfl
    have a := cell_choice x i s e (t _ _ (v.num ()) rfl) d (v.high ()) (v.low ())
    simpa [Source.paint,Source.charge,single] using a

end
end Designs.Resolvable.Inputs
