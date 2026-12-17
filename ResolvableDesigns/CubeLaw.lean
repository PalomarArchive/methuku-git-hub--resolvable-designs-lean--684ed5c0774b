module

public import ResolvableDesigns.CycleSums

@[expose] public section
namespace Designs.Resolvable.Routing
open Finset
open scoped Classical
noncomputable section

variable {U V I E F : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype E] [Fintype F]
  {D m : ℕ} {G : Graph V E} {f g : E → ℤ} {c : ℤ}
variable {x y : V} {p q h : E → ℤ} {z : V → ℤ} {u : E ⊕ E ⊕ V → ℤ}
variable {P Q : V → E → ℤ}

structure Cube (G : Graph V E) (m : ℕ) : Prop where
  vertices : Fintype.card V = 2^m
  degree : G.Low m
  route : RoutingLaw G m
  cycles : CycleLaw G m

theorem base : Cube singleton 0 := by
  refine ⟨by simp,fun x => ?_,singleton_route,?_⟩
  · simp [Graph.atVertex]
  · intro f c _ _ _
    refine ⟨fun _ _ => 0,fun x y => by simp [Graph.div],fun _ i => Empty.elim i,
      fun _ i => Empty.elim i,fun i => Empty.elim i⟩

theorem Cube.double (a : Cube G m) : Cube (layers G) (m+1) := by
  refine ⟨?_,a.degree.double,RoutingLaw.double (Cube.route a),a.cycles.double a.degree⟩
  rw [Fintype.card_prod,Fintype.card_bool,a.vertices,pow_succ']

/-- One graph supports both the simultaneous routing and decomposition
of every bounded circulation into local circulations. -/
theorem cube (m : ℕ) : ∃ (V E : Type) (u : Fintype V) (v : Fintype E) (G : Graph V E),
    @Cube V E u v G m := by
  induction m with
  | zero => exact ⟨Unit,Empty,inferInstance,inferInstance,singleton,base⟩
  | succ m ih =>
    obtain ⟨V,E,a,b,G,g⟩ := ih
    exact ⟨Bool × V,E ⊕ E ⊕ V,inferInstance,inferInstance,layers G,g.double⟩

end
end Designs.Resolvable.Routing
