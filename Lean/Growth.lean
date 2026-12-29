import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Exponential rates for the four explicit total-count formulas of problem 278.
The combinatorial identification of the counts is a separate obligation. -/

noncomputable section
namespace P278.Growth
open Filter Real
open scoped Topology goldenRatio

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- The right sides for width 4q+j, including the correction terms. Width zero
has coefficient zero. Real subtraction is essential in class 1 at q = 2. -/
def total (j : Fin 4) (q : ℕ) : ℝ :=
  match j.val with
  | 0 => if q = 0 then 0 else if q = 1 then 32 else if q = 2 then 168
         else (32 * (q : ℝ) - 46) * lucas q + 122 * q.fib
  | 1 => if q = 0 then 1 else if q = 1 then 4
         else 16 * (lucas q : ℝ) + (20 * (q : ℝ) - 56) * q.fib
  | 2 => if q = 0 then 8 else if q = 1 then 136 else 8 * (lucas (q - 1) : ℝ)
  | _ => if q = 0 then 2 else 10 * ((q + 1).fib : ℝ)

theorem lucas_binet (q : ℕ) : (lucas q : ℝ) = φ ^ q + ψ ^ q :=
  Nat.twoStepInduction (motive := fun n => (lucas n : ℝ) = φ ^ n + ψ ^ n)
    (by norm_num [lucas]) (by simp [lucas, goldenRatio_add_goldenConj])
    (fun n ih ih' => by
      rw [lucas, Nat.cast_add, ih, ih', pow_add, pow_add ψ n 1, pow_add φ n 2,
          pow_add ψ n 2, goldenRatio_sq, goldenConj_sq]
      ring) q

private theorem small :
    Tendsto (fun q : ℕ => (ψ / φ) ^ q) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (by
      rw [abs_div, abs_of_pos goldenRatio_pos, div_lt_one goldenRatio_pos,
      abs_of_neg goldenConj_neg]
      exact lt_trans (by simpa using neg_lt_neg neg_one_lt_goldenConj) one_lt_goldenRatio)

private theorem lucas_limit :
    Tendsto (fun q : ℕ => (lucas q : ℝ) / φ ^ q) atTop (𝓝 1) :=
  (show Tendsto (fun q : ℕ => 1 + (ψ / φ) ^ q) atTop (𝓝 1) from
    by simpa only [add_zero] using small.const_add 1).congr'
      (Eventually.of_forall fun q => by
        dsimp only
        rw [lucas_binet, add_div, div_self (pow_ne_zero q goldenRatio_ne_zero), div_pow])

private theorem fib_limit :
    Tendsto (fun q : ℕ => (q.fib : ℝ) / φ ^ q) atTop (𝓝 (1 / √5)) :=
  (show Tendsto (fun q : ℕ => (1 - (ψ / φ) ^ q) / √5) atTop (𝓝 (1 / √5)) from
    by simpa only [sub_zero] using (small.const_sub 1).div_const (√5)).congr'
      (Eventually.of_forall fun q => by
        dsimp only
        rw [coe_fib_eq, div_right_comm _ (√5), sub_div (φ ^ q),
          div_self (pow_ne_zero q goldenRatio_ne_zero), div_pow])

def poly (j : Fin 4) (q : ℕ) : ℝ := if j.val < 2 then q else 1

/-- Leading constants relative to poly j q * φ^q. -/
def lead (j : Fin 4) : ℝ :=
  match j.val with
  | 0 => 32
  | 1 => 4 * √5
  | 2 => 8 / φ
  | _ => 2 * √5 * φ

theorem lead_pos (j : Fin 4) : 0 < lead j := by
  unfold lead
  split <;> positivity

private theorem norm_zero :
    Tendsto (fun q : ℕ => total 0 q / (poly 0 q * φ ^ q)) atTop (𝓝 (lead 0)) := by
  have h := (((tendsto_const_div_atTop_nhds_zero_nat (46 : ℝ)).const_sub 32).mul
    lucas_limit).add ((tendsto_const_div_atTop_nhds_zero_nat (122 : ℝ)).mul fib_limit)
  simp only [zero_mul, sub_zero, mul_one, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with q hq
  have h0 : q ≠ 0 := by omega
  have h1 : q ≠ 1 := by omega
  have h2 : q ≠ 2 := by omega
  simp [total, poly, h0, h1, h2]
  field_simp

private theorem norm_one :
    Tendsto (fun q : ℕ => total 1 q / (poly 1 q * φ ^ q)) atTop (𝓝 (lead 1)) := by
  have h := ((tendsto_const_div_atTop_nhds_zero_nat (16 : ℝ)).mul lucas_limit).add
    (((tendsto_const_div_atTop_nhds_zero_nat (56 : ℝ)).const_sub 20).mul fib_limit)
  have hc : 20 * (1 / √5) = lead 1 := by
    change 20 * (1 / √5) = 4 * √5
    rw [mul_one_div, div_eq_iff (by positivity), mul_assoc, ← sq, sq_sqrt (by norm_num)]
    norm_num
  simp only [zero_mul, sub_zero, zero_add, hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  have h0 : q ≠ 0 := by omega
  have h1 : q ≠ 1 := by omega
  simp [total, poly, h0, h1]
  field_simp

private theorem norm_two :
    Tendsto (fun q : ℕ => total 2 q / (poly 2 q * φ ^ q)) atTop (𝓝 (lead 2)) := by
  have h := (lucas_limit.comp (tendsto_sub_atTop_nat 1)).const_mul (8 / φ)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  have h0 : q ≠ 0 := by omega
  have h1 : q ≠ 1 := by omega
  have hp : φ ^ q = φ ^ (q - 1) * φ := (congrArg (φ ^ ·) (show q = q - 1 + 1 by omega)).trans
    (pow_succ φ _)
  simp [total, poly, h0, h1, hp]
  field_simp

private theorem norm_three :
    Tendsto (fun q : ℕ => total 3 q / (poly 3 q * φ ^ q)) atTop (𝓝 (lead 3)) := by
  have h := (fib_limit.comp (tendsto_add_atTop_nat 1)).const_mul (10 * φ)
  have hc : 10 * φ * (1 / √5) = lead 3 := by
    change 10 * φ * (1 / √5) = 2 * √5 * φ
    rw [mul_one_div, div_eq_iff (by positivity), mul_right_comm (2 * √5), mul_assoc 2,
      ← sq, sq_sqrt (by norm_num)]
    norm_num
  rw [hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have h0 : q ≠ 0 := by omega
  simp [total, poly, h0, pow_succ]
  field_simp

/-- All four leading terms, including the linear factors in classes 0 and 1. -/
theorem normalized (j : Fin 4) :
    Tendsto (fun q : ℕ => total j q / (poly j q * φ ^ q)) atTop (𝓝 (lead j)) := by
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · exact norm_zero
  · exact norm_one
  · exact norm_two
  · exact norm_three

private def width (j : Fin 4) (q : ℕ) : ℝ := 4 * (q : ℝ) + j.val

private theorem poly_root (j : Fin 4) :
    Tendsto (fun q : ℕ => poly j q ^ (1 / width j q)) atTop (𝓝 1) := by
  by_cases hj : j.val < 2
  · simp only [poly, if_pos hj]
    exact (tendsto_rpow_div_mul_add 1 4 j.val (by norm_num)).comp tendsto_natCast_atTop_atTop
  · simp only [poly, if_neg hj, one_rpow]
    exact tendsto_const_nhds

private theorem ratio_root (j : Fin 4) :
    Tendsto (fun q : ℕ => (total j q / (poly j q * φ ^ q)) ^ (1 / width j q))
      atTop (𝓝 1) := by
  have hi : Tendsto (fun q : ℕ => 1 / width j q) atTop (𝓝 0) := by
    simpa only [width, zero_mul, add_zero, zero_div, add_comm (j.val : ℝ)] using
      tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) j.val 0 (d := 4) (by norm_num)
  simpa only [rpow_zero] using (normalized j).rpow hi (.inl (lead_pos j).ne')

private theorem geom_root (j : Fin 4) :
    Tendsto (fun q : ℕ => (φ ^ q) ^ (1 / width j q)) atTop (𝓝 (φ ^ (1 / 4 : ℝ))) := by
  have hi : Tendsto (fun q : ℕ => (q : ℝ) / width j q) atTop (𝓝 (1 / 4 : ℝ)) := by
    simpa only [width, one_mul, zero_add, add_comm (j.val : ℝ)] using
      tendsto_add_mul_div_add_mul_atTop_nhds (0 : ℝ) j.val 1 (d := 4) (by norm_num)
  refine ((tendsto_const_nhds (x := φ)).rpow hi (.inl goldenRatio_ne_zero)).congr'
    (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [← rpow_natCast, ← rpow_mul goldenRatio_pos.le, mul_one_div]

/-- Exponential growth per column along every residue class. -/
theorem total_rate (j : Fin 4) :
    Tendsto (fun q : ℕ => total j q ^ (1 / (4 * (q : ℝ) + j.val))) atTop
      (𝓝 (φ ^ (1 / 4 : ℝ))) := by
  have h := (ratio_root j).mul ((poly_root j).mul (geom_root j))
  rw [one_mul, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    (normalized j).eventually (lt_mem_nhds (lead_pos j))] with q hq hpos
  have hp : 0 < poly j q := by
    unfold poly
    split <;> positivity
  have hg := pow_pos goldenRatio_pos q
  change 0 < total j q / (poly j q * φ ^ q) at hpos
  rw [← mul_rpow hp.le hg.le, ← mul_rpow hpos.le (mul_pos hp hg).le,
    div_mul_cancel₀ _ (mul_pos hp hg).ne']
  rfl

theorem rate_gt_one : 1 < φ ^ (1 / 4 : ℝ) :=
  one_lt_rpow one_lt_goldenRatio (by norm_num)

/-- Any real-valued counts agreeing with the formulas eventually have this growth rate. -/
theorem transfer (counts : ℕ → ℝ) (j : Fin 4)
    (h : ∀ᶠ q : ℕ in atTop, counts (4 * q + j.val) = total j q) :
    Tendsto (fun q : ℕ => counts (4 * q + j.val) ^ (1 / ((4 * q + j.val : ℕ) : ℝ)))
      atTop (𝓝 (φ ^ (1 / 4 : ℝ))) ∧ 1 < φ ^ (1 / 4 : ℝ) := by
  refine ⟨(total_rate j).congr' ?_, rate_gt_one⟩
  filter_upwards [h] with q hq
  simp only [hq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

end P278.Growth
