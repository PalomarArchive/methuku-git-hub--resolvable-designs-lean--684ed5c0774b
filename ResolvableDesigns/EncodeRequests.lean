module

public import ResolvableDesigns.HelperColours

@[expose] public section
namespace Designs.Resolvable.Requests
open Finset
open scoped Classical
noncomputable section

open Batches Greedy Exchange
variable {ι : Type} {n k t q m r h H d : ℕ} {x : Fin n} {y : Fin r}
  {s S : Finset ι} {u v : ι} {K : Board n r} {F G D : Family n k}
  {a κ δ ε γ : ℝ}
variable {R : ι → Request n r} {c : Key r} {b : Bin r} {f : ι → ℕ} {j : ℕ}
variable {hr : q ≤ r} {J : Bin r → Task n r q}

def active (S : Finset ι) (R : ι → Request n r) (f : ι → ℕ) := S.image (index R f)

structure Encode (S : Finset ι) (R : ι → Request n r) (f : ι → ℕ) (hr : q ≤ r)
    (J : Bin r → Task n r q) : Prop where
  size : ∀ b, (J b).l = (group S R f b).card
  names : ∀ b y, y ∈ namesOf J b → ∃ z ∈ origins hr y, has b.1 z
  root : ∀ b x, x ∈ rootsOf J b → ∃ i ∈ group S R f b, x ∈ (R i).ends
  realize : ∀ d : ι → Bool, ∃ e : ∀ b, Fin (J b).l → Bool, ∀ b x y,
    x ∈ response J e b y ↔ ∃ i ∈ group S R f b, x ∈ (R i).cells (d i) y

theorem Split.encode (s : Split S S R h d f) (hq : 2 ≤ q) (hr : q ≤ r) :
    ∃ J, Encode S R f hr J := by
  have : NeZero r := ⟨by omega⟩
  choose names tones good cost using helpers hq hr
  let U := group S R f
  let e := fun b => (Fintype.equivFinOfCardEq
    (show Fintype.card ↥(U b) = (U b).card from Fintype.card_coe _)).symm
  let a := fun b i => (e b i).val
  have mem (b) (i) : a b i ∈ U b := (e b i).property
  have eq (b) (i) : index R f (a b i) = b := (mem_filter.mp (mem b i)).2
  let roots : ∀ b, Roots n (U b).card := fun b =>
    ⟨fun i => (R (a b i)).x,fun i => (R (a b i)).z,fun i => (R (a b i)).ne,
      fun i j ne => s.free _ (mem_filter.mp (mem b i)).1 _ (mem_filter.mp (mem b j)).1
        (fun h => ne ((e b).injective (Subtype.ext h))) ((eq b i).trans (eq b j).symm)⟩
  let J := fun b : Bin r => Task.mk _ (roots b) (names b.1) (tones b.1)
  refine ⟨J,fun _ => rfl,fun b y => cost b.1 y,?_,?_⟩
  · intro b x p
    obtain ⟨i,_,z⟩ := mem_biUnion.mp p
    exact ⟨a b i,mem b i,z⟩
  · intro d
    let L := fun b i => d (a b i)
    refine ⟨L,?_⟩
    intro b x y
    have l (i) : (Job.attach (R (a b i)).x (R (a b i)).z).onRoots
        (names b.1 ∘ tones b.1) (L b i) = (R (a b i)).cells (d (a b i)) := by
      have g : (R (a b i)).key = b.1 := congrArg Prod.fst (eq b i)
      rw [Request.cells,good,g]
    constructor
    · intro z
      obtain ⟨i,_,z⟩ := mem_biUnion.mp z
      exact ⟨a b i,mem b i,(l i) ▸ z⟩
    · rintro ⟨i,m,w⟩
      obtain ⟨j,v⟩ := (e b).surjective ⟨i,m⟩
      have z : a b j = i := congrArg Subtype.val v
      apply mem_biUnion.mpr
      refine ⟨j,mem_univ _,?_⟩
      rw [← z,← l] at w
      exact w

end
end Designs.Resolvable.Requests
