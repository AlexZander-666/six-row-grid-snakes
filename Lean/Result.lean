import Connect
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Turn enumeration of the longest induced paths in the six-row rectangle

The definition below sums over the fixed-coordinate cell sets themselves.
Choosing an indeterminate as y gives the bivariate series. The equation works over
every commutative coefficient ring, and the specialized counts use cardinality.
-/

noncomputable section
namespace P278.Join
open Geometry PowerSeries Filter Real
open scoped Classical Topology goldenRatio

/-- The number of maximizing fixed-coordinate subsets, with no quotient by symmetry. -/
def totalBoards (n : ℕ) : ℕ := Fintype.card {S : Board n // Optimal S}

variable {R : Type} [CommRing R] (y : R)

/-- The original generating function in the width variable, with turn weight y. -/
def generating : PowerSeries R :=
  PowerSeries.mk fun n ↦ ∑ S : {S : Board n // Optimal S}, y ^ Turns S.val

theorem coefficient (n : ℕ) :
    coeff n (generating y) = ∑ S : {S : Board n // Optimal S}, y ^ Turns S.val := by
  rw [generating, coeff_mk]

theorem zero_width : coeff 0 (generating y) = 0 := by
  rw [coefficient]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  obtain ⟨p, _⟩ := S.property.1.1
  exact Fin.elim0 p.1

/-- The term correcting widths 2 and 6 is included before the rational simplification. -/
theorem generating_eq (H : TableSimulation) :
    generating y = Strip.ev X (C y) Strip.corr +
      Strip.series y Strip.edges Strip.terminal 0 := by
  apply PowerSeries.ext
  intro n
  rw [coefficient, Band.Six.at_count]
  exact sum_items H (fun t ↦ y^t) n

/-- The common denominator, with width variable X. -/
def den : PowerSeries R := 1 - X^4 * (C y)^10 - X^8 * (C y)^12

/-- Numerator for residue classes 0 and 1, including the residue shift. -/
def first : PowerSeries R := Strip.ev X (C y) Strip.P0 + Strip.ev X (C y) Strip.P1

/-- Numerator for residue classes 2 and 3, including the residue shifts. -/
def second : PowerSeries R := Strip.ev X (C y) Strip.P2 + Strip.ev X (C y) Strip.P3

theorem den_unit : IsUnit (den y) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [den]

/-- Cleared form of the exact bivariate identity. -/
theorem cleared (H : TableSimulation) :
    den y ^ 2 * generating y = first y + den y * second y := by
  rw [generating_eq y H]
  exact Strip.band_formula y

/-- Explicit rational form using the inverse of a unit in the formal power series ring. -/
theorem rational (H : TableSimulation) :
    generating y =
      first y * (Ring.inverse (den y))^2 + second y * Ring.inverse (den y) := by
  apply ((den_unit y).pow 2).mul_left_cancel
  rw [cleared y H]
  have h := Ring.mul_inverse_cancel _ (den_unit y)
  calc
    first y + den y * second y =
        first y * (den y * Ring.inverse (den y))^2 +
          den y * second y * (den y * Ring.inverse (den y)) := by rw [h]; simp
    _ = _ := by ring

/-- The specialization y = 1 is the cardinality of the original set of optimizers. -/
theorem real_counts (H : TableSimulation) (n : ℕ) :
    (totalBoards n : ℝ) = Growth.count n := by
  have h := coefficient (1 : ℝ) n
  rw [generating_eq (1 : ℝ) H] at h
  simpa [totalBoards, Growth.count, Growth.band] using h.symm

/-- Exact counts in the four width classes, including all initial exceptions. -/
theorem totals (H : TableSimulation) (j : Fin 4) (q : ℕ) :
    (totalBoards (4*q+j.val) : ℝ) = Growth.total j q := by
  rw [real_counts H, Growth.count_eq]

/-- The leading terms include a linear factor only in the first two classes. -/
theorem leading (H : TableSimulation) (j : Fin 4) :
    Tendsto (fun q : ℕ ↦ (totalBoards (4*q+j.val) : ℝ) / (Growth.poly j q * φ^q))
      atTop (𝓝 (Growth.lead j)) ∧ 0 < Growth.lead j := by
  refine ⟨?_, Growth.lead_pos j⟩
  simpa only [totals H] using Growth.normalized j

/-- The exponential rate takes the root by actual width, with no finer period. -/
theorem rate (H : TableSimulation) (j : Fin 4) :
    Tendsto (fun q : ℕ ↦ (totalBoards (4*q+j.val) : ℝ) ^ (1 / ((4*q+j.val : ℕ) : ℝ)))
      atTop (𝓝 (φ ^ (1 / 4 : ℝ))) ∧ 1 < φ ^ (1 / 4 : ℝ) := by
  simpa only [real_counts H] using Growth.count_rate j

#print axioms coefficient
#print axioms zero_width
#print axioms generating_eq
#print axioms rational
#print axioms totals
#print axioms leading
#print axioms rate
end P278.Join
