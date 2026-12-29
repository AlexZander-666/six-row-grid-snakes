import Sparse
import Mathlib.RingTheory.PowerSeries.Basic
namespace Strip
open PowerSeries
variable {R : Type} [CommRing R] (y : R)
noncomputable section
def fee : Option ℕ → R
  | none => 0
  | some t => y^t

def walks (g : ℕ → List Edge) (f : ℕ → Option ℕ) : ℕ → ℕ → R
  | 0, i => fee y (f i)
  | n+1, i => row y (walks g f n) (g i)

def series (g : ℕ → List Edge) (f : ℕ → Option ℕ) (i : ℕ) : PowerSeries R :=
  mk fun n => walks y g f n i

theorem row_coeff (n : ℕ) (z : ℕ → PowerSeries R) (es : List Edge) :
    coeff n (row (C y) z es) = row y (fun i => coeff n (z i)) es := by
  induction es with
  | nil => simp [row]
  | cons e l ih => rw [row,map_add,← map_pow,coeff_C_mul,ih,row]

theorem row_scale (c : R) (z : ℕ → R) (es : List Edge) :
    row y (fun i => c * z i) es = c * row y z es := by
  induction es with
  | nil => simp [row]
  | cons e es ih => rw [row,ih,row]; ring

theorem series_rec (g : ℕ → List Edge) (f : ℕ → Option ℕ) (i : ℕ) :
    series y g f i = C (fee y (f i)) + X * row (C y) (series y g f) (g i) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp only [series,coeff_mk,walks,map_add,coeff_C,if_true,coeff_zero_X_mul,add_zero]
  | succ n =>
    rw [map_add,coeff_C,if_neg (Nat.succ_ne_zero _),zero_add,coeff_succ_X_mul,row_coeff]
    simp only [series,coeff_mk,walks]

theorem unique (g : ℕ → List Edge) (z w b : ℕ → PowerSeries R)
    (hz : ∀ i, z i = b i + X * row (C y) z (g i))
    (hw : ∀ i, w i = b i + X * row (C y) w (g i)) : z = w := by
  suffices h : ∀ n i, coeff n (z i) = coeff n (w i) from
    funext fun i => PowerSeries.ext fun n => h n i
  intro n
  induction n with
  | zero => intro i; rw [hz i,hw i,map_add,map_add,coeff_zero_X_mul,coeff_zero_X_mul]
  | succ n ih =>
    intro i
    rw [hz i,hw i,map_add,map_add,coeff_succ_X_mul,coeff_succ_X_mul,row_coeff,row_coeff]
    simp only [ih]

theorem certify (g : ℕ → List Edge) (f : ℕ → Option ℕ)
    (z : ℕ → PowerSeries R) (d : PowerSeries R)
    (h : ∀ i, z i = d * C (fee y (f i)) + X * row (C y) z (g i)) :
    ∀ i, z i = d * series y g f i := by
  apply congrFun
  refine unique y g _ _ _ h ?_
  intro i
  rw [series_rec y g f i,row_scale,mul_add,mul_left_comm d X]
end
end Strip
