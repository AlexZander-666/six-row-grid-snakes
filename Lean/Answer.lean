import Result
import Mathlib.Algebra.Polynomial.Coeff

/-! One top-level statement for the original problem, conditional solely on the table simulation. -/

noncomputable section
namespace P278.Join
open Geometry PowerSeries Filter Real
open scoped Classical Topology goldenRatio

/-- Bivariate series in the width variable over integer polynomials in the turn variable. -/
def F : PowerSeries (Polynomial ℤ) := generating Polynomial.X

/-- Every maximizing set of a specified width and turn count contributes exactly once. -/
theorem turn_coefficient (n t : ℕ) :
    (coeff n F).coeff t =
      (Fintype.card {S : {S : Board n // Optimal S} // t = Turns S.val} : ℤ) := by
  rw [F, coefficient, Polynomial.finsetSum_coeff, Fintype.card_subtype]
  simp only [Polynomial.coeff_X_pow]
  exact Finset.sum_boole _ _

/-- Formula, exact counts, leading terms and growth rates on the original coordinate sets. -/
structure Answer : Prop where
  area : ∀ n : ℕ, 0 < n →
    (∃ S : Board n, IsSnake S ∧ S.card = Band.Six.maximumArea n) ∧
    (∀ S : Board n, IsSnake S → S.card ≤ Band.Six.maximumArea n)
  empty : coeff 0 F = 0
  terms : ∀ n t : ℕ, (coeff n F).coeff t =
    (Fintype.card {S : {S : Board n // Optimal S} // t = Turns S.val} : ℤ)
  identity : F = first Polynomial.X * (Ring.inverse (den Polynomial.X))^2 +
    second Polynomial.X * Ring.inverse (den Polynomial.X)
  counts : ∀ (j : Fin 4) (q : ℕ), (totalBoards (4*q+j.val) : ℝ) = Growth.total j q
  asymptotics : ∀ j : Fin 4,
    Tendsto (fun q : ℕ ↦ (totalBoards (4*q+j.val) : ℝ) / (Growth.poly j q * φ^q))
      atTop (𝓝 (Growth.lead j)) ∧ 0 < Growth.lead j
  growth : ∀ j : Fin 4,
    Tendsto (fun q : ℕ ↦ (totalBoards (4*q+j.val) : ℝ) ^ (1 / ((4*q+j.val : ℕ) : ℝ)))
      atTop (𝓝 (φ ^ (1 / 4 : ℝ))) ∧ 1 < φ ^ (1 / 4 : ℝ)

/-- Supplying the state-table equivalence discharges the one remaining interface. -/
theorem answer (H : TableSimulation) : Answer where
  area := board_area H
  empty := zero_width _
  terms := turn_coefficient
  identity := rational _ H
  counts := totals H
  asymptotics := leading H
  growth := rate H

#print axioms turn_coefficient
#print axioms answer
#check answer

end P278.Join
