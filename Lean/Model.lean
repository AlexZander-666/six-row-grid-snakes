import Assembly
import Specialize

/-! Specialize the certified band series to y = 1 and read each width class. -/
noncomputable section
namespace P278.Growth
open Filter Real PowerSeries
open scoped Topology goldenRatio

def band : PowerSeries ℝ :=
  Strip.ev X 1 Strip.corr + Strip.series (1 : ℝ) Strip.edges Strip.terminal 0

def count (n : ℕ) : ℝ := coeff n band

def section4 (j : Fin 4) (a : PowerSeries ℝ) (q : ℕ) : ℝ :=
  coeff (4 * q + j.val) a

private def d : PowerSeries ℝ := 1 - X ^ 4 - X ^ 8

private theorem section_mul (j : Fin 4) (a : PowerSeries ℝ) :
    section4 j (d * a) = mulD (section4 j a) := by
  funext q
  unfold section4 d
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_X_pow_mul', coeff_X_pow_mul']
  match q with
  | 0 => rw [if_neg (by omega), if_neg (by omega), sub_zero, sub_zero, mulD]
  | 1 =>
    rw [if_pos (by omega), if_neg (by omega), sub_zero, mulD,
      show 4 * 1 + j.val - 4 = 4 * 0 + j.val by omega]
  | n + 2 =>
    rw [if_pos (by omega), if_pos (by omega), mulD,
      show 4 * (n + 2) + j.val - 4 = 4 * (n + 1) + j.val by omega,
      show 4 * (n + 2) + j.val - 8 = 4 * n + j.val by omega]

private def mass (n : ℕ) : Strip.Poly → ℤ
  | [] => 0
  | m :: ms => (if n = m.w then m.c else 0) + mass n ms

private theorem ev_mass (n : ℕ) (p : Strip.Poly) :
    coeff n (Strip.ev X 1 p : PowerSeries ℝ) = (mass n p : ℝ) := by
  induction p with
  | nil => simp [Strip.ev, mass]
  | cons m ms ih =>
    rw [Strip.ev, map_add, ih, mass, Int.cast_add, Strip.valM, one_pow, mul_one,
      ← map_intCast (C : ℝ →+* PowerSeries ℝ), coeff_mul_C, coeff_X_pow]
    split <;> simp

private theorem mass_high (n : ℕ) (hn : 28 ≤ n) (p : Strip.Poly)
    (hp : p.all (fun m => decide (m.w < 28)) = true) : mass n p = 0 := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [mass, if_neg (show n ≠ m.w by omega), ih hp.2, zero_add]

private def numZ (j : Fin 4) (q : ℕ) : ℤ :=
  match j.val with
  | 0 => [0, 32, 104, 76, -52, -92, -8].getD q 0
  | 1 => [1, 2, 23, 6, 17, 24].getD q 0
  | 2 => [8, 128, -136, -120].getD q 0
  | _ => [2, 8, 8].getD q 0

private theorem numZ_cast (j : Fin 4) (q : ℕ) : (numZ j q : ℝ) = numerator j q := by
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals
    match q with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => norm_num [numZ, numerator, List.getD]

private def rows (j : Fin 4) (q : ℕ) : Prop :=
  let n := 4 * q + j.val
  mass n Strip.P0 + mass n Strip.P1 = (if j.val < 2 then numZ j q else 0) ∧
  mass n Strip.P2 + mass n Strip.P3 = (if j.val < 2 then 0 else numZ j q)

private instance (j : Fin 4) (q : ℕ) : Decidable (rows j q) := by
  unfold rows
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem small_rows : ∀ (j : Fin 4) (q : Fin 7), rows j q.val := by decide +kernel

private theorem all_rows (j : Fin 4) (q : ℕ) : rows j q := by
  by_cases h : q < 7
  · exact small_rows j ⟨q, h⟩
  have hn : 28 ≤ 4 * q + j.val := by omega
  have hz : numZ j q = 0 := by
    unfold numZ
    split <;> simp [List.getD, show 7 ≤ q by omega,
      show 6 ≤ q by omega, show 4 ≤ q by omega, show 3 ≤ q by omega]
  unfold rows
  simp only [mass_high _ hn Strip.P0 (by decide +kernel), mass_high _ hn Strip.P1 (by decide +kernel),
    mass_high _ hn Strip.P2 (by decide +kernel), mass_high _ hn Strip.P3 (by decide +kernel),
    hz, ite_self, zero_add, and_self]

private def lo : PowerSeries ℝ := Strip.ev X 1 Strip.P0 + Strip.ev X 1 Strip.P1
private def hi : PowerSeries ℝ := Strip.ev X 1 Strip.P2 + Strip.ev X 1 Strip.P3

private theorem section_split (j : Fin 4) :
    section4 j lo = (if j.val < 2 then numerator j else 0) ∧
    section4 j hi = (if j.val < 2 then 0 else numerator j) := by
  constructor
  · funext q
    have h := congrArg (Int.cast : ℤ → ℝ) (all_rows j q).1
    rw [section4, lo, map_add, ev_mass, ev_mass]
    simpa only [Int.cast_add, apply_ite, Int.cast_zero, numZ_cast, ite_apply, Pi.zero_apply] using h
  · funext q
    have h := congrArg (Int.cast : ℤ → ℝ) (all_rows j q).2
    rw [section4, hi, map_add, ev_mass, ev_mass]
    simpa only [Int.cast_add, apply_ite, Int.cast_zero, numZ_cast, ite_apply, Pi.zero_apply] using h

private theorem section_add (j : Fin 4) (a b : PowerSeries ℝ) :
    section4 j (a + b) = section4 j a + section4 j b := by
  funext q
  simp only [section4, map_add, Pi.add_apply]

private theorem mulD_zero : mulD 0 = 0 := by
  funext q
  match q with
  | 0 | 1 | _ + 2 => simp [mulD]

private theorem band_eq : d * (d * band) = lo + d * hi := by
  simpa only [map_one, one_pow, mul_one, sq, mul_assoc, band, lo, hi, d] using
    Strip.band_formula (1 : ℝ)

/-- Coefficientwise specialization of the certified band equation. -/
theorem band_coeff (j : Fin 4) : clearDenom j (section4 j band) = numerator j := by
  have h := congrArg (section4 j) band_eq
  rw [section_mul, section_mul, section_add, section_mul, (section_split j).1,
    (section_split j).2] at h
  unfold clearDenom
  by_cases hj : j.val < 2
  · simpa only [if_pos hj, mulD_zero, add_zero] using h
  · simp only [if_neg hj, zero_add] at h ⊢
    exact mulD_injective h

/-- Counts obtained from the corrected transfer series, including width zero. -/
theorem count_eq (j : Fin 4) (q : ℕ) : count (4 * q + j.val) = total j q :=
  congrFun ((coeff_iff j (section4 j band)).mp (congrFun (band_coeff j))) q

/-- Growth of the certified series, with no formula hypothesis. -/
theorem count_rate (j : Fin 4) :
    Tendsto (fun q : ℕ => count (4 * q + j.val) ^ (1 / ((4 * q + j.val : ℕ) : ℝ)))
      atTop (𝓝 (φ ^ (1 / 4 : ℝ))) ∧ 1 < φ ^ (1 / 4 : ℝ) :=
  transfer count j (Eventually.of_forall (count_eq j))

/-- The separate correction consists of all widths 2 and 6. -/
theorem count_walks (n : ℕ) :
    count n = (if n = 2 then 8 else if n = 6 then 136 else 0) +
      Strip.walks (1 : ℝ) Strip.edges Strip.terminal n 0 := by
  rw [count, band, map_add, ev_mass, Strip.series, coeff_mk]
  by_cases h2 : n = 2
  · subst n
    norm_num [mass, Strip.corr]
  by_cases h6 : n = 6
  · subst n
    norm_num [mass, Strip.corr]
  simp [mass, Strip.corr, h2, h6]

end P278.Growth
