module

public import ResolvableDesigns.EncodeRequests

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

def result (S : Finset ι) (R : ι → Request n r) (e : ι → Bool) :=
  unionBoard S fun i => (R i).cells (e i)

def Valid (S : Finset ι) (R : ι → Request n r) (K : Board n r) (e : ι → Bool) :=
  (∀ i ∈ S, ∀ y, (R i).cells (e i) y ⊆ K y) ∧
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ y, Disjoint ((R i).cells (e i) y) ((R j).cells (e j) y)

theorem Encode.response_eq (g : Encode S R f hr J) {e : ι → Bool} (v : Valid S R K e) :
    ∃ u : ∀ b, Fin (J b).l → Bool, LegalReply J K (active S R f) u ∧
      unionBoard (active S R f) (response J u) = result S R e := by
  obtain ⟨u,m⟩ := g.realize e
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · intro b _ y x h
    obtain ⟨i,p,z⟩ := (m b x y).mp h
    exact v.1 i (mem_filter.mp p).1 y z
  · intro a _ b _ ne y
    apply disjoint_left.mpr
    intro x i j
    obtain ⟨i,p,z⟩ := (m a x y).mp i
    obtain ⟨j,t,w⟩ := (m b x y).mp j
    have diff : i ≠ j := by
      rintro rfl
      exact ne ((mem_filter.mp p).2.symm.trans (mem_filter.mp t).2)
    exact disjoint_left.mp (v.2 i (mem_filter.mp p).1 j (mem_filter.mp t).1 diff y) z w
  · funext y
    ext x
    constructor
    · intro z
      obtain ⟨b,_,w⟩ := mem_biUnion.mp z
      obtain ⟨i,t,p⟩ := (m b x y).mp w
      exact mem_biUnion.mpr ⟨i,(mem_filter.mp t).1,p⟩
    · intro z
      obtain ⟨i,t,p⟩ := mem_biUnion.mp z
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ t,(m _ _ _).mpr ⟨i,mem_filter.mpr ⟨t,rfl⟩,p⟩⟩

theorem Encode.play (g : Encode S R f hr J) {W : Board n r}
    (a : Answers J K (active S R f) m D W) (e : ι → Bool) (v : Valid S R K e) :
    Exact D (W ⊔ result S R e) := by
  obtain ⟨u,p,w⟩ := g.response_eq v
  rw [← w]
  exact a.play u p

theorem Encode.point (g : Encode S R f hr J) (x : Fin n) :
    (atPoint J (active S R f) x).card ≤ (Requests.point S R x).card := by
  have l : atPoint J (active S R f) x ⊆ (Requests.point S R x).image (index R f) := by
    intro b s
    obtain ⟨i,t,e⟩ := g.root b x (mem_filter.mp s).2
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨(mem_filter.mp t).1,e⟩,(mem_filter.mp t).2⟩
  exact (card_le_card l).trans card_image_le

end
end Designs.Resolvable.Requests
