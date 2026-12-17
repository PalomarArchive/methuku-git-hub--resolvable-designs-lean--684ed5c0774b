module

public import ResolvableDesigns.RequestSchedule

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
open ArrayPlan Filter Real
open scoped Topology
variable {τ : ℝ} {v : ℕ}

structure Answered (S : Finset ι) (R : ι → Request n r) (K : Board n r)
    (G F : Family n k) (t : ℕ) (ε : ℝ) (D : Family n k) : Prop where
  pack : IsPacking t (G ∪ D)
  prev : Disjoint G D
  safe : Disjoint D F
  degree : (delta 1 D:ℝ) ≤ ε*(n:ℝ)^(t-1)
  play : Implements S R K ε D

def RequestLaw (n k t v H d : ℕ) (γ ε : ℝ) : Prop :=
  Admissible n k t v →
  ∀ {ι : Type} (S : Finset ι) (R : ι → Request n (classes n k t v))
    (K : Board n (classes n k t v)) (G F : Family n k),
    Sparse S R K t H d γ → IsPacking t G → (delta 1 G:ℝ) ≤ γ*(n:ℝ)^(t-1) →
    (delta 1 F:ℝ) ≤ γ*(n:ℝ)^(k-1) →
    ∃ b : Draw (Family n k), b.Spread (ε/(n:ℝ)^(k-t)) ∧
      ∀ i, Answered S R K G F t ε (b.value i)

/-- Sparse requests can be realised simultaneously. The allowed density
is fixed before both the multiplicity and the partner bound. -/
theorem request_law (hk : t < k) (ht : 2 ≤ t) (hv : 1 ≤ v) (he : 0 < ε) :
    ∃ γ > 0, ∀ H d : ℕ, ∀ᶠ n : ℕ in atTop, RequestLaw n k t v H d γ ε := by
  obtain ⟨q,hq,κ,kp,th⟩ := schedule_law hk ht
  obtain ⟨δ,hd,law⟩ := th ε he
  obtain ⟨τ,γ,g⟩ := allowance hv (by omega : 2 ≤ q) kp he hd
  refine ⟨γ,g.tiny,?_⟩
  intro H d
  obtain ⟨a,ap,l,p⟩ := choose_size H d g.pos
  have c := classFactor_pos hk.le
  filter_upwards [law a ap l,cap_lower kp ap,eventually_ge_atTop (2*k),
    Omissions.eventually_constant q c] with n ok h big size adm ι S R K G F z pack init host
  have hr : q ≤ classes n k t v := by
    have u : (n:ℝ) ≤ (n:ℝ)^(t-1) := by
      exact_mod_cast (Nat.le_self_pow (show t-1 ≠ 0 by omega) n)
    exact Nat.cast_le.mp ((size.trans (mul_le_mul_of_nonneg_left u c.le)).trans
      (class_lower ht hk.le hv big adm))
  obtain ⟨f,s⟩ := split_requests z.mult h.1
  obtain ⟨J,w⟩ := s.encode (by omega) hr
  obtain ⟨bounds,cost⟩ := z.schedule g ap p h.1 h.2 s w (Colour.class_bound n k v t)
    pack init host
  obtain ⟨b,spr,e⟩ := ok _ _ _ _ _ bounds
  exact ⟨b,spr,fun i => ⟨(e i).pack,(e i).prev,(e i).safe,(e i).degree,
    w.implements ap (e i).plays cost⟩⟩

end
end Designs.Resolvable.Requests
