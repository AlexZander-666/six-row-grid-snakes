import Growth

/-! Coefficientwise multiplication by d = 1 - u - u² identifies the total formulas
with the four generating functions of §6. No analytic convergence is assumed. -/

noncomputable section
namespace P278.Growth
open Filter Real
open scoped Topology goldenRatio

/-- Coefficients of d times a series with coefficients a, zero below degree 0. -/
def mulD (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | 1 => a 1 - a 0
  | q + 2 => a (q + 2) - a (q + 1) - a q

/-- Multiply by d² in classes 0,1 and by d in classes 2,3. -/
def clearDenom (j : Fin 4) (a : ℕ → ℝ) : ℕ → ℝ :=
  if j.val < 2 then mulD (mulD a) else mulD a

/-- Coefficients in ascending degree of p_j from §6, with zero tails. -/
def numerator (j : Fin 4) (q : ℕ) : ℝ :=
  match j.val with
  | 0 => [0, 32, 104, 76, -52, -92, -8].getD q 0
  | 1 => [1, 2, 23, 6, 17, 24].getD q 0
  | 2 => [8, 128, -136, -120].getD q 0
  | _ => [2, 8, 8].getD q 0

theorem mulD_injective : Function.Injective mulD := by
  intro a b h
  have h0 : a 0 = b 0 := congrFun h 0
  have h1 : a 1 = b 1 := by
    have he := congrFun h 1
    simpa only [mulD, h0, sub_left_inj] using he
  funext q
  induction q using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih ih' =>
    have he := congrFun h (n + 2)
    simpa only [mulD, ih, ih', sub_left_inj] using he

private theorem coeff_zero (q : ℕ) : mulD (mulD (total 0)) q = numerator 0 q := by
  match q with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => norm_num [mulD, total, lucas, Nat.fib_add_two, numerator, List.getD]
  | n + 7 =>
    simp [mulD, total, lucas, Nat.fib_add_two, numerator, List.getD]
    ring

private theorem coeff_one (q : ℕ) : mulD (mulD (total 1)) q = numerator 1 q := by
  match q with
  | 0 | 1 | 2 | 3 | 4 | 5 => norm_num [mulD, total, lucas, Nat.fib_add_two, numerator, List.getD]
  | n + 6 =>
    simp [mulD, total, lucas, Nat.fib_add_two, numerator, List.getD]
    ring

private theorem coeff_two (q : ℕ) : mulD (total 2) q = numerator 2 q := by
  match q with
  | 0 | 1 | 2 | 3 => norm_num [mulD, total, lucas, numerator, List.getD]
  | n + 4 =>
    simp [mulD, total, lucas, numerator, List.getD]
    ring

private theorem coeff_three (q : ℕ) : mulD (total 3) q = numerator 3 q := by
  match q with
  | 0 | 1 | 2 => norm_num [mulD, total, Nat.fib_add_two, numerator, List.getD]
  | n + 3 =>
    simp [mulD, total, Nat.fib_add_two, numerator, List.getD]
    ring

/-- The complete identities d^r A_j = p_j, with all low-degree corrections. -/
theorem total_coeff (j : Fin 4) (q : ℕ) :
    clearDenom j (total j) q = numerator j q := by
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · exact coeff_zero q
  · exact coeff_one q
  · exact coeff_two q
  · exact coeff_three q

theorem clearDenom_injective (j : Fin 4) : Function.Injective (clearDenom j) := by
  intro a b h
  unfold clearDenom at h
  split at h
  · exact mulD_injective (mulD_injective h)
  · exact mulD_injective h

/-- Since the constant term of the denominator is one, the coefficient identities
fix every entry, including each finite exception. -/
theorem coeff_iff (j : Fin 4) (a : ℕ → ℝ) :
    (∀ q, clearDenom j a q = numerator j q) ↔ a = total j :=
  ⟨fun h => clearDenom_injective j ((funext h).trans (funext (total_coeff j)).symm),
    fun h => h.symm ▸ total_coeff j⟩

theorem rate_of_coeff (counts : ℕ → ℝ) (j : Fin 4)
    (h : ∀ q, clearDenom j (fun k => counts (4 * k + j.val)) q = numerator j q) :
    Tendsto (fun q : ℕ => counts (4 * q + j.val) ^ (1 / ((4 * q + j.val : ℕ) : ℝ)))
      atTop (𝓝 (φ ^ (1 / 4 : ℝ))) ∧ 1 < φ ^ (1 / 4 : ℝ) :=
  transfer counts j (Eventually.of_forall (congrFun ((coeff_iff _ _).mp h)))

end P278.Growth
