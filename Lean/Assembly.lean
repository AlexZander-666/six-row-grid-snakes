import Transfer
import Check
namespace Strip
open PowerSeries
set_option maxRecDepth 4000
theorem all_rows (i : ℕ) : eqn i := by
  by_cases hi : i < 251
  · have h := List.all_eq_true.mp check1 i (List.mem_range.mpr hi)
    unfold good at h
    unfold eqn
    exact of_decide_eq_true h
  · have get {α : Type} (l : List α) (d : α) (h : l.length = 251) :
        l.getD i d = d := by
      simp [List.getD, List.getElem?_eq_none (show l.length ≤ i by omega)]
    unfold eqn cert boundary terminal edges
    rw [get certData [] (by rfl),get terminalData none (by rfl),get edgesData [] (by rfl)]
    rfl

variable {R : Type} [CommRing R] (y : R)
noncomputable section
theorem baseval (i : ℕ) : ev X (C y) (boundary i) = C (fee y (terminal i)) := by
  unfold boundary
  cases terminal i <;> simp [fee,ev,valM]

theorem certified (i : ℕ) :
    ev X (C y) (cert i) = ev X (C y) D ^ 2 * series y edges terminal i := by
  refine certify y edges terminal (fun k => ev X (C y) (cert k)) _ ?_ i
  intro k
  have hk := all_rows k
  unfold eqn at hk
  change ev X (C y) (cert k) = _
  rw [hk,ev_plus,ev_mul,ev_mul,ev_adv,baseval,pow_two,mul_comm (C _)]

theorem denom : ev X (C y) D = 1 - X^4*(C y)^10 - X^8*(C y)^12 := by
  simp only [D,ev,valM,Int.cast_neg,Int.cast_one]
  ring

theorem band_formula :
    (1 - X^4*(C y)^10 - X^8*(C y)^12)^2 *
      (ev X (C y) corr + series y edges terminal 0) =
    (ev X (C y) P0 + ev X (C y) P1) +
      (1 - X^4*(C y)^10 - X^8*(C y)^12) * (ev X (C y) P2 + ev X (C y) P3) := by
  have h := congrArg (ev X (C y)) numerator
  simp only [ev_plus,ev_mul,certified,denom] at h
  rw [← h]
  ring
end
#print axioms band_formula
end Strip
