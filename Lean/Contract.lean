import Answer
import Result

/-! Statements in the original cell-set model, with no automaton hypotheses. -/
namespace Six
open P278 P278.Join P278.Geometry PowerSeries Filter Real
open scoped Classical Topology goldenRatio
noncomputable section

def Area : Prop := ∀ (n : ℕ), 0 < n →
    (∃ S : Board n, IsSnake S ∧ S.card = Band.Six.maximumArea n) ∧
    (∀ S : Board n, IsSnake S → S.card ≤ Band.Six.maximumArea n)

def Distribution : Prop := ∀ {R : Type} [CommRing R] (y : R),
    generating y =
      first y * (Ring.inverse (den y))^2 + second y * Ring.inverse (den y)

def Exact : Prop := ∀ (j : Fin 4) (q : ℕ),
    (totalBoards (4*q+j.val) : ℝ) = Growth.total j q

def Asymptotics : Prop := ∀ (j : Fin 4),
    Tendsto (fun q : ℕ ↦ (totalBoards (4*q+j.val) : ℝ) / (Growth.poly j q * φ^q))
      atTop (𝓝 (Growth.lead j)) ∧ 0 < Growth.lead j

def Exponential : Prop := ∀ (j : Fin 4),
    Tendsto (fun q : ℕ ↦ (totalBoards (4*q+j.val) : ℝ) ^ (1 / ((4*q+j.val : ℕ) : ℝ)))
      atTop (𝓝 (φ ^ (1 / 4 : ℝ))) ∧ 1 < φ ^ (1 / 4 : ℝ)
end
def Complete : Prop := P278.Join.Answer
end Six
