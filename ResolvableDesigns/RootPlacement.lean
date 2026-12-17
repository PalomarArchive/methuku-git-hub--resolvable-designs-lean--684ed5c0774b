module

public import ResolvableDesigns.RequestDraw
public import ResolvableDesigns.ExchangeExact

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

variable {n k r m : ℕ}
  {l z : ℕ}
open Greedy

/-- Each root pair may only use certain tiles. One chosen tile can
serve both blocks at the two roots. -/
structure Placement (L : Fin l → Finset (Fin m))
    (G : Finset (Fin l × Fin m)) (S : Finset (Fin l)) : Prop where
  used : ∀ u i, (u,i) ∈ G → u ∉ S ∧ i ∈ L u
  total : ∀ u, u ∉ S → ∃ i, (u,i) ∈ G
  row : ∀ u i j, (u,i) ∈ G → (u,j) ∈ G → i = j
  col : ∀ u v i, (u,i) ∈ G → (v,i) ∈ G → u = v
  size : G.card + S.card = l

variable {L : Fin l → Finset (Fin m)} {G : Finset (Fin l × Fin m)}
  {S : Finset (Fin l)} {u : Fin l} {i : Fin m}

theorem Placement.put (g : Placement L G S) (hu : u ∈ S)
    (avail : i ∈ L u \ G.image Prod.snd) :
    Placement L (insert (u,i) G) (S.erase u) := by
  have off : ∀ v, (v,i) ∉ G := fun v h => (mem_sdiff.mp avail).2
    (mem_image_of_mem Prod.snd h)
  constructor
  · intro v j h
    rcases mem_insert.mp h with e|a
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨notMem_erase _ _,(mem_sdiff.mp avail).1⟩
    · exact ⟨fun m => (g.used _ _ a).1 (mem_of_mem_erase m),(g.used _ _ a).2⟩
  · intro v h
    by_cases e : v = u
    · subst v
      exact ⟨_,mem_insert_self _ _⟩
    · obtain ⟨j,hj⟩ := g.total v (fun a => h (mem_erase.mpr ⟨e,a⟩))
      exact ⟨_,mem_insert_of_mem hj⟩
  · intro v j t h a
    simp only [mem_insert,Prod.mk.injEq] at h a
    rcases h with ⟨rfl,rfl⟩|h
    · rcases a with ⟨_,e⟩|a
      · exact e.symm
      · exact ((g.used _ _ a).1 hu).elim
    rcases a with ⟨rfl,_⟩|a
    · exact ((g.used _ _ h).1 hu).elim
    exact g.row _ _ _ h a
  · intro v w j h a
    simp only [mem_insert,Prod.mk.injEq] at h a
    rcases h with ⟨rfl,rfl⟩|h
    · rcases a with ⟨e,_⟩|a
      · exact e.symm
      · exact (off _ a).elim
    rcases a with ⟨_,rfl⟩|a
    · exact (off _ h).elim
    exact g.col _ _ _ h a
  · rw [card_insert_of_notMem (off u),card_erase_of_mem hu]
    have := g.size
    have := card_pos.mpr ⟨u,hu⟩
    omega

theorem placement (L : Fin l → Finset (Fin m)) (hz : 0 < z)
    (many : ∀ u, z+l ≤ (L u).card) :
    ∃ d : Draw (Finset (Fin l × Fin m)), d.Spread (z : ℝ)⁻¹ ∧
      ∀ h, Placement L (d.value h) ∅ := by
  let menu := fun u => (L u).image (Prod.mk u)
  have unique : ∀ u ∈ univ, ∀ v ∈ univ, ∀ b ∈ menu u, b ∈ menu v → u = v := by
    intro u _ v _ b h g
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,e⟩ := mem_image.mp g
    exact (Prod.mk.inj e).1.symm
  have start : Placement L ∅ univ := by constructor <;> simp
  apply requests univ menu unique (fun S G => Placement L G S) start (by positivity)
  intro S _ G ok u hu
  let A := L u \ G.image Prod.snd
  have le : z ≤ A.card := by
    have b : (L u).card ≤ A.card + (G.image Prod.snd).card := card_le_card_sdiff_add_card
    have h : (G.image Prod.snd).card ≤ G.card := card_image_le
    have := ok.size
    have := many u
    omega
  have ne := hz.trans_le le
  refine ⟨A.image (Prod.mk u),image_mono _ sdiff_subset,(card_pos.mp ne).image _,?_,?_⟩
  · rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (Nat.cast_le.mpr le)
  · intro b h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    exact ok.put hu m

end
end Designs.Resolvable.Exchange
