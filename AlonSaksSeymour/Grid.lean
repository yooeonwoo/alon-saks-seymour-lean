module

public import AlonSaksSeymour.Patterns
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

@[expose] public section

open Finset SimpleGraph

namespace AlonSaksSeymourConjecture.Grid

abbrev Word (n : ℕ) := Fin 6 → Fin n

theorem diff_comm {n} (x y : Word n) : diff x y = diff y x := by
  simp [diff, ne_comm]

def graph (n : ℕ) : SimpleGraph (Word n) where
  Adj x y := ∃ t, Matches t (diff x y)
  symm := ⟨fun x y h => diff_comm x y ▸ h⟩
  loopless := ⟨by
    rintro x ⟨t, ht⟩
    simpa [bit_diff, first_diff] using ht 0⟩

private theorem eq_of_zero {n} {x y : Word n} (h : diff x y = holes 0) : x = y := by
  funext i
  have hi := congrArg (fun s => bit s i) h
  simpa [bit_diff, zero_bit] using hi

/-- In a color class, fix a representative. Words with a fixed nonzero
difference mask from it are distinguished by any coordinate of that mask. -/
theorem color_bound (n : ℕ) [NeZero n] :
    n ^ 6 ≤ (graph n).chromaticNumber.toNat * (8 * n) := by
  classical
  let G := graph n
  let χ := G.chromaticNumber.toNat
  let C : G.Coloring (Fin χ) := (colorable_chromaticNumber G.selfColoring.colorable).some
  let center (c : Fin χ) := if h : ∃ x, C x = c then h.choose else (fun _ => 0 : Word n)
  have center_color (x : Word n) : C (center (C x)) = C x := by
    have h : ∃ y, C y = C x := ⟨x, rfl⟩
    simpa [center, h] using h.choose_spec
  have hole {x y : Word n} (e : C x = C y) : ∃ r, diff x y = holes r :=
    cover _ (fun h => C.valid h e)
  choose index hi using fun x => hole (center_color x)
  let coord (r : Fin 8) := if h : r ≠ 0 then (hole_coord r h).choose else 0
  have hc {r : Fin 8} (h : r ≠ 0) : bit (holes r) (coord r) = true := by
    simpa [coord, h] using (hole_coord r h).choose_spec
  let code (x : Word n) : Fin χ × Fin 8 × Fin n := (C x, index x, x (coord (index x)))
  have inj : Function.Injective code := by
    intro x y e
    have ec : C x = C y := congrArg Prod.fst e
    have er : index x = index y := congrArg (fun p => p.2.1) e
    have ev : x (coord (index x)) = y (coord (index x)) := by
      have ee : x (coord (index x)) = y (coord (index y)) :=
        congrArg (fun p : Fin χ × Fin 8 × Fin n => p.2.2) e
      rwa [← er] at ee
    obtain ⟨r, hr⟩ := hole ec
    have hx := hi x
    have hy := hi y
    rw [← ec, ← er] at hy
    have incl (i) (h : bit (holes r) i = true) : bit (holes (index x)) i = true := by
      by_contra! hf
      have f : bit (holes (index x)) i = false := by simpa using hf
      have a := (congrArg (fun s => bit s i) hx).trans f
      have b := (congrArg (fun s => bit s i) hy).trans f
      have d := (congrArg (fun s => bit s i) hr).trans h
      simp only [bit_diff, decide_eq_false_iff_not, not_not, decide_eq_true_eq] at a b d
      exact d (a.symm.trans b)
    rcases minimal_hole r (index x) incl with h | h
    · exact eq_of_zero (h ▸ hr)
    · by_cases r0 : r = 0
      · exact eq_of_zero (r0 ▸ hr)
      · have d := (congrArg (fun s => bit s (coord r)) hr).trans (hc r0)
        rw [h] at d
        simp [bit_diff, ev] at d
  simpa [Word, χ, G] using Fintype.card_le_of_injective code inj

end AlonSaksSeymourConjecture.Grid
