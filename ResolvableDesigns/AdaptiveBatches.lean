module

public import ResolvableDesigns.JournalLaw

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling
variable {ι : Type} [DecidableEq ι] {n k t m : ℕ} {a b c p : ℝ}
  {A : Finset ι} {i j : ι} {T : Face n k} {D : Family n k} {U V : Finset (Fin n)}
  {B : ι → Finset (Fin n)} {H : Finset (Face n k × ι)}
variable {d : Draw (Journal ι n k)} {e : d.Ω → Draw (Entry n k)}

/-- A legal move may depend on the complete record of all earlier batches. -/
def Advances (A : Finset ι) (B : ι → Finset (Fin n)) (a p : ℝ)
    (good : Finset ι → Journal ι n k → Prop) : Prop :=
  ∀ S ⊆ A, ∀ i ∈ A, i ∉ S → ∀ h : Journal ι n k, h.Legal S B → good S h →
    ∃ e : Draw (Entry n k), EntryBound B i e a p ∧
      (∀ j T, T ∈ (e.value j).2 → (T.val ∩ B i).card ≤ 1 ∧
        T.val \ B i ⊆ (e.value j).1) ∧
      ∀ j, good (insert i S) (h.add i (e.value j))

theorem advance_all (ha : 0 ≤ a) (hp : 0 ≤ p)
    {good : Finset ι → Journal ι n k → Prop}
    (start : good ∅ (Journal.empty ι n k)) (next : Advances A B a p good) :
    ∀ S ⊆ A, ∃ d : Draw (Journal ι n k), Sound d S B a p ∧ ∀ j, good S (d.value j) := by
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨_,initial B ha hp,fun _ => start⟩
  | @insert i S hi ih =>
    intro sub
    obtain ⟨m,ss⟩ := insert_subset_iff.mp sub
    obtain ⟨d,s,g⟩ := ih ss
    choose e cost kind move using fun j => next S ss i m hi (d.value j) (s.legal j) (g j)
    exact ⟨_,s.next hi ha hp cost kind,fun j => move j.1 j.2⟩

def batchRate (k : ℕ) (p a b c : ℝ) :=
  2 * (p * (2^k * a^k * b + k * (2^(k-1)*a^(k-1)*c)))

theorem Sound.collect (s : Sound d A B a p) (ha : 0 ≤ a) (sa : a ≤ 1)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (mass : 1/2 ≤ d.prob (fun h => Visits k A B h.points a b c))
    (goal : Family n k → Prop) (ok : ∀ j, goal (d.value j).total) :
    ∃ e : Draw (Family n k), e.Spread (batchRate k p a b c) ∧ ∀ j, goal (e.value j) := by
  let G := univ.filter fun j => Visits k A B (d.value j).points a b c
  have h : 1 ≤ 2*∑ j ∈ G, d.w j := by
    change 1/2 ≤ ∑ j ∈ G, d.w j at mass
    linarith
  have e (H : Finset (Face n k × ι)) :
      (∑ j ∈ G with H ⊆ (d.value j).blocks, d.w j) ≤ p^H.card*a^(need (required B) H).card :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ G))
      (fun j _ _ => (d.pos j).le)) (s.fixed H)
  have r := spread G d.w (fun i _ => (d.pos i).le) (fun j => (d.value j).blocks) A B
    (fun j => (d.value j).points) (fun j _ => s.legal j) ha sa hp hb hc e
    (fun _ m => (mem_filter.mp m).2)
  obtain ⟨S,w,u,v,t,g⟩ := output_law G d.w (fun j => (d.value j).total)
    (fun j _ => d.pos j) h (by positivity) r goal (fun j _ => ok j)
  exact ⟨⟨S,Subtype.val,w,u,v⟩,t,g⟩

theorem run_batches (hn : 0 < n) (ha : 0 ≤ a) (sa : a ≤ 1) (hp : 0 ≤ p)
    (hb : 4*(A.card:ℝ) ≤ b) (hc : ∀ x, 4*((A.filter fun i => x ∈ B i).card:ℝ) ≤ c)
    (cut : 4*((n:ℝ)+1)*((k:ℝ)+1)*n^k ≤ exp (a^k*min b c/4))
    {good : Finset ι → Journal ι n k → Prop}
    (start : good ∅ (Journal.empty ι n k)) (next : Advances A B a p good)
    (goal : Family n k → Prop) (done : ∀ h, good A h → goal h.total) :
    ∃ e : Draw (Family n k), e.Spread (batchRate k p a b c) ∧ ∀ j, goal (e.value j) := by
  obtain ⟨d,s,g⟩ := advance_all ha hp start next A Subset.rfl
  exact s.collect ha sa hp (le_trans (by positivity) hb)
    (le_trans (by positivity) (hc ⟨0,hn⟩)) (s.cost.visits hn ha sa hb hc cut)
    goal (fun j => done _ (g j))

end
end Designs.Resolvable.Batches
