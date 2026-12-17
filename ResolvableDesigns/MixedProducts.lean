module

public import ResolvableDesigns.RestrictedProduct

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing
variable {X Y A B U V I : Type} {x : X} {y z : Y} {D E : Frame X Y}
  {M N : X → Y → ℤ} {r : Rect X Y} {c : ℤ}
variable [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
  {W : Type} [Fintype W] {w : V × V → ℤ}
  {K L N : (V × U) → (V × W) → ℤ}
  {F : V → Frame (V × U) (V × W)}

def atGroup (A : Type) [Fintype A] (x : V) :=
  (univ : Finset (V × A)).filter fun a => a.1 = x

def adjacent (A : Type) [Fintype A] (w : V × V → ℤ) (x : V) :=
  (univ : Finset (V × A)).filter fun b => w (x,b.1) = 1

def source (A : Type) [Fintype A] (w : V × V → ℤ) (y : V) :=
  (univ : Finset (V × A)).filter fun a => w (a.1,y) = 1

def rowProducts (w : V × V → ℤ) (F : V → Frame (V × U) (V × W)) :=
  ∀ x, Product (F x) (atGroup U x) (adjacent W w x)

def colProducts (w : V × V → ℤ) (F : V → Frame (V × U) (V × W)) :=
  ∀ y, Product (F y) (source U w y) (atGroup W y)

theorem mixed (w : V × V → ℤ) :
    ∃ F H : V → Frame (V × U) (V × W), rowProducts w F ∧ colProducts w H := by
  choose F a using fun x => product_exists (atGroup U x) (adjacent W w x)
  choose H b using fun y => product_exists (source U w y) (atGroup W y)
  exact ⟨F,H,a,b⟩

def rowPart (K : V × U → V × W → ℤ) (x : V) (a : V × U) (b : V × W) :=
  if a.1 = x then K a b else 0

def colPart (K : V × U → V × W → ℤ) (y : V) (a : V × U) (b : V × W) :=
  if b.1 = y then K a b else 0

theorem row_ok (z : ByRows K) (x : V) : Balanced (rowPart K x) := by
  constructor
  · rintro ⟨y,a⟩
    by_cases m : y = x
    · subst y;simpa [rowPart] using (z x).1 a
    simp [rowPart,m]
  · intro b
    rw [Fintype.sum_prod_type]
    rw [sum_eq_single x]
    · simpa [rowPart] using (z x).2 b
    · intro y _ m; simp [rowPart,m]
    · simp

theorem col_ok (z : ByCols K) (y : V) : Balanced (colPart K y) := by
  constructor
  · intro a
    rw [Fintype.sum_prod_type]
    rw [sum_eq_single y]
    · simpa [colPart] using (z y).1 a
    · intro x _ m; simp [colPart,m]
    · simp
  · rintro ⟨x,b⟩
    by_cases m : x = y
    · subst x;simpa [colPart] using (z y).2 b
    simp [colPart,m]

end
end Designs.Resolvable.Rectangles
