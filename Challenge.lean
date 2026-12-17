module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.Permutation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! # Common definitions and Paper I, Lemma 2 (Paper II, Lemma I.2)

Points are labelled from 0. Families are finite sets of faces, so repeated
blocks cannot contribute twice. List *positions*, in contrast, are labelled.
-/

namespace Designs
open Finset
noncomputable section

abbrev Face (n r : ℕ) := {U : Finset (Fin n) // U.card = r}
abbrev Family (n r : ℕ) := Finset (Face n r)
abbrev History (n k : ℕ) := List (Face n k)

variable {n k t h : ℕ}

/-- The five parameters of (1.1). -/
def d (k t : ℕ) := k - t
def b (k t : ℕ) := k.choose t
def N (n t : ℕ) := n.choose t
def B (n k t : ℕ) := (n - t).choose (d k t)
def L (k t j : ℕ) := (k - j).choose (t - j)

def degree (G : Family n k) (U : Finset (Fin n)) : ℕ :=
  (G.filter fun T => U ⊆ T.val).card

def delta (j : ℕ) (G : Family n k) : ℕ :=
  @Finset.sup ℕ (Face n j)
    (@Lattice.toSemilatticeSup ℕ (@DistribLattice.toLattice ℕ instDistribLatticeNat))
    Nat.instOrderBot univ (fun U => degree G U.val)

def covered (t : ℕ) (G : Family n k) : Family n t :=
  univ.filter fun e => 0 < degree G e.val

def IsDesign (t v : ℕ) (D : Family n k) : Prop :=
  1 ≤ v ∧ ∀ e : Face n t, degree D e.val = v

def IsPacking (t : ℕ) (P : Family n k) : Prop := delta t P ≤ 1

/-- Admissibility at the individual index, (1.2). -/
def Admissible (n k t v : ℕ) : Prop :=
  ∀ j : ℕ, j < t → L k t j ∣ v * (n - j).choose (t - j)

def allowed (F : Family n k) : Family n k := univ \ F

/-- All orderings of the allowed blocks. Each occurs once. -/
def orders (F : Family n k) : Finset (History n k) :=
  (allowed F).toList.permutations.toFinset

def H (w : History n k) (j : ℕ) : Family n k := (w.take j).toFinset

def MinDegree (t v : ℕ) (G : Family n k) : Prop :=
  ∀ e : Face n t, v ≤ degree G e.val

/-- Graph of the finite part of a first hitting time. No witness means infinity. -/
def First (w : History n k) (p : Family n k → Prop) (j : ℕ) : Prop :=
  j ≤ w.length ∧ p (H w j) ∧ ∀ r < j, ¬ p (H w r)

/-- (1.3), expressed as τ_v = j < ∞. -/
def Tau (t v : ℕ) (w : History n k) (j : ℕ) : Prop :=
  First w (MinDegree t v) j

/-- Positive increments with total at most h have both length and entries at most h.
The subtype includes every such nonempty sequence. -/
abbrev Schedule (h : ℕ) :=
  {z : (Σ s : Fin (h+1), Fin s.val → Fin (h+1)) //
    1 ≤ z.1.val ∧ (∀ i, 1 ≤ (z.2 i).val) ∧ (∑ i, (z.2 i).val) ≤ h}

abbrev Stage (a : Schedule h) := Fin a.val.1.val

def step (a : Schedule h) (i : Stage a) := (a.val.2 i).val

def level (a : Schedule h) (i : Stage a) :=
  ∑ j : Stage a, if j ≤ i then step a j else 0

def Valid (n k t : ℕ) (a : Schedule h) : Prop :=
  ∀ i, Admissible n k t (step a i)

/-- Values on lists which are not prefixes of an ordering can be arbitrary. -/
abbrev Rules (n k : ℕ) (a : Schedule h) := Stage a → History n k → Family n k

/-- (2.1). Positions rather than distinct entries are counted, even for T = ∅. -/
def ListBound (t J : ℕ) {l : ℕ} (p : Fin l → Family n k) : Prop :=
  ∀ T : Family n k,
    (J * n ^ d k t) ^ T.card * (univ.filter fun i => T ⊆ p i).card ≤ l

/-- Per-stage hypotheses. The list is chosen after the prohibited family C. -/
def PackingHyp (t J K : ℕ) (P : Set (Family n k)) : Prop :=
  (∀ Q ∈ P, IsPacking t Q ∧ J * delta (t-1) Q ≤ n) ∧
  (t = 1 → ∅ ∈ P) ∧
  (2 ≤ t → ∀ C : Family n k, K * delta 1 C ≤ n ^ (k-1) →
    ∃ l : ℕ, 1 ≤ l ∧ ∃ p : Fin l → Family n k,
      (∀ i, p i ∈ P ∧ Disjoint (p i) C) ∧ ListBound t J p)

/-- The time, design and prefix clauses of (2.2) for the whole schedule.
The extra predicate specifies what is required of each chosen design. -/
def Success (t : ℕ) (a : Schedule h) (extra : Stage a → Family n k → Prop)
    (Φ : Rules n k a) (w : History n k) : Prop :=
  ∃ j : Stage a → ℕ,
    (∀ i, Tau t (level a i) w (j i)) ∧
    let D := fun i => Φ i (w.take (j i))
    (∀ i, IsDesign t (step a i) (D i) ∧ D i ⊆ H w (j i) ∧ extra i (D i)) ∧
    Pairwise fun i i' => Disjoint (D i) (D i')

def ContainsPacking (P : Set (Family n k)) (D : Family n k) : Prop :=
  ∃ Q ∈ P, Q ⊆ D

/-- One exceptional set of orderings for the entire predicate. -/
def Except (u : ℕ) (F : Family n k) (p : History n k → Prop) : Prop :=
  ∃ Z ⊆ orders F, u * Z.card ≤ (orders F).card ∧ ∀ w ∈ orders F, w ∉ Z → p w

/-- Prescribing a packing at the hitting times. Paper I, Lemma 2, page 5. -/
def Prescribing : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    ∃ J : ℕ, J ≥ 2 ∧ ∀ K u : ℕ, K ≥ 1 → u ≥ 1 →
      ∃ n₀ : ℕ, n₀ ≥ k ∧ ∀ n ≥ n₀,
        ∀ a : Schedule h, Valid n k t a →
        ∀ F : Family n k, J * K * delta t F ≤ B n k t →
        ∀ P : Stage a → Set (Family n k), (∀ i, PackingHyp t J K (P i)) →
        ∃ Φ : Rules n k a, Except u F (Success t a (fun i => ContainsPacking (P i)) Φ)

end
end Designs

namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t h : ℕ}

/-- A partition of the point set into blocks. -/
def Parallel (C : Family n k) : Prop :=
  ∀ x : Fin n, degree C {x} = 1

/-- The classes are unlabelled. Their union is D, with no block used twice. -/
def Resolution (D : Family n k) (R : Finset (Family n k)) : Prop :=
  (∀ C ∈ R, Parallel C) ∧ (R : Set (Family n k)).Pairwise Disjoint ∧ R.biUnion id = D

def resolutionCount (D : Family n k) : ℕ :=
  (univ.filter fun R => Resolution D R).card

def ResolvableDesign (t v : ℕ) (D : Family n k) : Prop :=
  IsDesign t v D ∧ ∃ R, Resolution D R

/-- Paper II, Section 2.2. Membership requires the conclusion for every completion. -/
def forcing (t v J : ℕ) (goal : Family n k → Prop) : Set (Family n k) :=
  {Q | IsPacking t Q ∧ J * delta (t-1) Q ≤ n ∧
    ∀ D, IsDesign t v D → Q ⊆ D → goal D}

/-- The law is allowed to depend on the prohibited family C. -/
def ForcingLaws (t v J K : ℕ) (goal : Family n k → Prop) : Prop :=
  ∀ C : Family n k, K * delta 1 C ≤ n ^ (k-1) →
    ∃ S : Finset (Family n k), ∃ w : S → ℝ,
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ i : S, i.val ∈ forcing t v J goal ∧ Disjoint i.val C) ∧
      (∀ T : Family n k, (((2 * (J * n ^ d k t)) ^ T.card : ℕ) : ℝ) *
        (∑ i : S with T ⊆ i.val, w i) ≤ 1)

/-- Paper II (1.4). The quotients are integers on the admissible orders. -/
def classes (n k t v : ℕ) := (v * (n-1).choose (t-1)) / (k-1).choose (t-1)
def blocks (n k t v : ℕ) := v * N n t / b k t

/-- The bound counts partitions, so relabelling the classes adds no resolutions. -/
def Many (t v : ℕ) (γ : ℝ) (D : Family n k) : Prop :=
  ResolvableDesign t v D ∧
  (classes n k t v : ℝ) ^ ((1 - γ) * blocks n k t v : ℝ) ≤ (resolutionCount D : ℝ)

/-- At strength ≥ 2, supply the forcing laws at the value of J returned by
Paper I, and then choose K. This is the schedule step of Section 2.2. -/
def ScheduledResolutions : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 2 → h ≥ 1 →
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ J : ℕ, J ≥ 2 ∧ ∀ K u : ℕ, K ≥ 1 → u ≥ 1 →
      ∃ n₀ : ℕ, n₀ ≥ k ∧ ∀ n ≥ n₀, k ∣ n →
        ∀ a : Schedule h, Valid n k t a →
        ∀ F : Family n k, J * K * delta t F ≤ B n k t →
        (∀ i, ForcingLaws t (step a i) J K (Many (n := n) (k := k) t (step a i) γ)) →
        ∃ Φ : Rules n k a, Except u F (Success t a (fun i => Many t (step a i) γ) Φ)

/-- Paper II, Proposition 2. The weights run over the positive support.
The last clause is required of every design containing each outcome. -/
def PropositionTwo : Prop :=
  ∀ k t v : ℕ, k > t → 2 ≤ t → 1 ≤ v →
    ∀ ν ε γ : ℝ, 0 < ν → 0 < ε → 0 < γ → γ < 1 →
      ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, k ∣ n → Admissible n k t v →
      ∀ F : Family n k, (delta 1 F : ℝ) ≤ η * (n : ℝ)^(k-1) →
        ∃ S : Finset (Family n k), ∃ w : S → ℝ,
          (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
          (∀ T : Family n k, (∑ i : S with T ⊆ i.val, w i) ≤
            (ε / (n : ℝ)^d k t)^T.card) ∧
          (∀ i : S, IsPacking t i.val ∧ Disjoint i.val F ∧
            (delta (t-1) i.val : ℝ) ≤ ν * n ∧
            ∀ D, IsDesign t v D → i.val ⊆ D →
              (classes n k t v : ℝ) ^ ((1-γ) * blocks n k t v : ℝ) ≤ (resolutionCount D : ℝ))

/-- The resolution count is only required at strength at least two. -/
def Target (t v : ℕ) (γ : ℝ) (D : Family n k) : Prop :=
  ResolvableDesign t v D ∧ (2 ≤ t → Many t v γ D)

def HasResolution (t v : ℕ) (G : Family n k) := ∃ D ⊆ G, ResolvableDesign t v D

def Hits (t h : ℕ) (w : History n k) : Prop :=
  ∀ v : ℕ, 1 ≤ v → v ≤ h → Admissible n k t v →
    ∃ j, First w (HasResolution t v) j ∧ Tau t v w j

def Goal (t : ℕ) (γ : ℝ) (a : Schedule h) (Φ : Rules n k a) (w : History n k) :=
  Success t a (fun i => Target t (step a i) γ) Φ w

/-- Paper II, Theorem 1. The same rules work for all requested error bounds. -/
def ResolvableMain : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ η : ℝ, 0 < η ∧
    ∃ Φ : (n : ℕ) → Family n k → (a : Schedule h) → Rules n k a,
      ∀ u : ℕ, 1 ≤ u → ∃ n₀ : ℕ, n₀ ≥ k ∧ ∀ n ≥ n₀, k ∣ n →
        ∀ F : Family n k, (delta t F : ℝ) ≤ η * B n k t →
          Except u F fun w =>
            Hits t h w ∧ ∀ a : Schedule h, Valid n k t a → Goal t γ a (Φ n F a) w

open Filter Topology Real

/-- The probability of a particular j-subset, and the probability of size j. -/
def atom (p : ℝ) (M j : ℕ) := p ^ j * (1-p) ^ (M-j)
def bin (p : ℝ) (M j : ℕ) := atom p M j * (M.choose j : ℝ)

/-- Independent Bernoulli retention of each allowed block. -/
def bernoulli (F : Family n k) (p : ℝ) (event : Family n k → Prop) : ℝ :=
  ∑ D ∈ (allowed F).powerset, if event D then atom p (allowed F).card D.card else 0

/-- With the flag set, require the quantitative resolution bound at strength
at least two. With the flag clear, ask only for a resolution. -/
def Contains (t v : ℕ) (γ : ℝ) (strong : Bool) (G : Family n k) : Prop :=
  ∃ D ⊆ G, ResolvableDesign t v D ∧ (strong = true → 2 ≤ t → Many t v γ D)

/-- Probability of fewer than v successes. -/
def lowerTail (M v : ℕ) (p : ℝ) := ∑ j ∈ range v, bin p M j

def psi (t v : ℕ) (F : Family n k) (p : ℝ) :=
  ∑ e : Face n t, lowerTail (B n k t - degree F e.val) v p

/-- The critical window with the factorial correction. -/
def AtWindow (n k t v : ℕ) (p x : ℝ) : Prop :=
  p * B n k t = Real.log (N n t) + ((v-1 : ℕ) : ℝ) * Real.log (Real.log (N n t)) -
    Real.log ((v-1).factorial : ℝ) + x

def Approximation (k t h : ℕ) (η : ℝ) (event : {n : ℕ} → ℕ → Family n k → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, k ∣ n → ∀ F : Family n k,
    (delta t F : ℝ) ≤ η * B n k t → ∀ v, 1 ≤ v → v ≤ h → Admissible n k t v →
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    |bernoulli F p (event v) - Real.exp (-psi t v F p)| < ε

def CompleteLimit (k t h : ℕ) (γ : ℝ) (strong : Bool) : Prop :=
  ∀ x ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, k ∣ n → ∀ v, 1 ≤ v → v ≤ h →
    Admissible n k t v → ∀ p : ℝ, 0 ≤ p → p ≤ 1 → AtWindow n k t v p x →
    |bernoulli (∅ : Family n k) p (Contains t v γ strong) - Real.exp (-Real.exp (-x))| < ε

/-- Both the plain resolvable event and the one with the lower bound on
the number of resolutions, with one common host tolerance. -/
def Window : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
  ∀ γ : ℝ, 0 < γ → γ < 1 →
  ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ ∀ strong : Bool,
    Approximation k t h η (fun v => Contains t v γ strong) ∧ CompleteLimit k t h γ strong

def logRows (t n : ℕ) := log (N n t)

def scale (k t n : ℕ) : ℝ := logRows t n / (B n k t : ℝ)
def elementaryScale (k t n : ℕ) : ℝ :=
  (t : ℝ) * ((d k t).factorial : ℝ) * log n / (n : ℝ)^(d k t)

/-- On the complete host the probabilities are uniformly close to zero below
the lower multiple of the scale, and to one above the upper multiple. -/
def Crossing (k t h : ℕ) (ok : ℕ → ℕ → Prop)
    (E : {n : ℕ} → ℕ → Family n k → Prop) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ v, 1 ≤ v → v ≤ h → ok n v → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (p ≤ (1-δ) * scale k t n → bernoulli (∅ : Family n k) p (E v) < ε) ∧
      ((1+δ) * scale k t n ≤ p → 1-ε < bernoulli (∅ : Family n k) p (E v))

/-- The threshold assertion of Paper II, Corollary 3. -/
def SharpThreshold : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 1 → h ≥ 1 →
    Tendsto (fun n => scale k t n / elementaryScale k t n) atTop (𝓝 1) ∧
    ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ strong : Bool,
      Crossing k t h (fun n v => k ∣ n ∧ Admissible n k t v)
        (fun v => Contains t v γ strong)

theorem applyLemmaI2 : Prescribing → ScheduledResolutions := by
  sorry

theorem theoremOne : Prescribing → PropositionTwo → ResolvableMain := by
  sorry

theorem corollaryThree : ResolvableMain → Window ∧ SharpThreshold := by
  sorry

end
end Designs.Resolvable
