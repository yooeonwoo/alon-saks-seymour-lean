module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public section

namespace AlonSaksSeymourConjecture.Grid

/-- Each bit records whether the two words differ in that coordinate. -/
abbrev Mask := Bool × Bool × Bool × Bool × Bool × Bool

def bit (s : Mask) : Fin 6 → Bool :=
  ![s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2]

def diff {n} (x y : Fin 6 → Fin n) : Mask :=
  (decide (x 0 ≠ y 0), decide (x 1 ≠ y 1), decide (x 2 ≠ y 2),
   decide (x 3 ≠ y 3), decide (x 4 ≠ y 4), decide (x 5 ≠ y 5))

theorem bit_diff {n} (x y : Fin 6 → Fin n) (i : Fin 6) :
    bit (diff x y) i = decide (x i ≠ y i) := by fin_cases i <;> rfl

def holes : Fin 8 → Mask :=
  ![(false, false, false, false, false, false),
    (true, true, true, true, false, false),
    (true, false, true, false, true, false),
    (false, true, false, true, true, false),
    (false, true, true, false, false, true),
    (true, false, false, true, false, true),
    (true, true, false, false, true, true),
    (false, false, true, true, true, true)]

/-- The four fixed coordinates on each of the fourteen two-dimensional faces.
The first fixed coordinate always records a difference. -/
def slot : Fin 14 → Fin 4 → Fin 6 :=
  ![![0, 2, 3, 4],
    ![1, 0, 2, 4],
    ![0, 3, 2, 5],
    ![0, 1, 3, 5],
    ![4, 2, 3, 5],
    ![3, 0, 1, 2],
    ![5, 0, 1, 3],
    ![0, 4, 5, 1],
    ![1, 4, 5, 0],
    ![2, 3, 0, 4],
    ![0, 2, 1, 4],
    ![2, 0, 3, 5],
    ![0, 1, 2, 3],
    ![2, 3, 4, 5]]

def required : Fin 14 → Fin 4 → Bool :=
  ![![true, false, false, false],
    ![true, false, false, false],
    ![true, true, false, false],
    ![true, true, true, true],
    ![true, false, false, false],
    ![true, false, false, false],
    ![true, false, false, false],
    ![true, true, true, false],
    ![true, true, true, false],
    ![true, true, false, false],
    ![true, true, false, false],
    ![true, false, false, false],
    ![true, true, true, false],
    ![true, true, true, false]]

def Matches (t : Fin 14) (s : Mask) : Prop :=
  ∀ j, bit s (slot t j) = required t j

instance (t : Fin 14) (s : Mask) : Decidable (Matches t s) :=
  inferInstanceAs (Decidable (∀ j, bit s (slot t j) = required t j))

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem first_diff : ∀ t, required t 0 = true := by decide

theorem cover : ∀ s : Mask, (¬ ∃ t, Matches t s) → ∃ r, s = holes r := by decide

private theorem incompatible : ∀ t u : Fin 14, t = u ∨
    ∃ i j : Fin 4, slot t i = slot u j ∧ required t i ≠ required u j := by decide

theorem unique_face {s t u} (ht : Matches t s) (hu : Matches u s) : t = u := by
  rcases incompatible t u with e | ⟨i, j, e, h⟩
  · exact e
  · exact (h ((ht i).symm.trans (e ▸ hu j))).elim

/-- Among the nonzero holes, inclusion of supports forces equality. -/
theorem minimal_hole : ∀ r q : Fin 8,
    (∀ i, bit (holes r) i = true → bit (holes q) i = true) → r = 0 ∨ r = q := by decide

theorem zero_bit : ∀ i, bit (holes 0) i = false := by decide
theorem hole_coord : ∀ r : Fin 8, r ≠ 0 → ∃ i, bit (holes r) i = true := by decide

end AlonSaksSeymourConjecture.Grid
