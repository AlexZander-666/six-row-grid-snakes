import Mathlib.Tactic.Ring
namespace Strip
structure Mon where
  w : ℕ
  t : ℕ
  c : ℤ
  deriving DecidableEq
abbrev Poly := List Mon
def ins (a : Mon) : Poly → Poly
  | [] => [a]
  | b::bs =>
    if a.w == b.w && a.t == b.t then
      if a.c + b.c == 0 then bs else ⟨a.w,a.t,a.c+b.c⟩::bs
    else if a.w < b.w ∨ (a.w = b.w ∧ a.t < b.t) then a::b::bs
    else b::ins a bs
def plus : Poly → Poly → Poly
  | [], p => p
  | a::l, p => ins a (plus l p)
def times (a : Mon) (p : Poly) : Poly :=
  p.map fun b => ⟨a.w+b.w,a.t+b.t,a.c*b.c⟩
def mul : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => plus (times a q) (mul p q)
variable {R : Type} [CommRing R] (x y : R)
def valM (a : Mon) : R := x^a.w * y^a.t * (a.c : R)
def ev : Poly → R
  | [] => 0
  | a::p => valM x y a + ev p
theorem ev_ins (a : Mon) (p : Poly) :
    ev x y (ins a p) = valM x y a + ev x y p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    rw [ins]
    split
    next e =>
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      split
      next h =>
        have hc : (a.c : R) + (b.c : R) = 0 := by
          rw [← Int.cast_add, beq_iff_eq.mp h, Int.cast_zero]
        rw [ev]
        simp only [valM, e.1, e.2]
        rw [← add_assoc, ← mul_add, hc, mul_zero, zero_add]
      next =>
        simp only [ev,valM,e.1,e.2,Int.cast_add,mul_add,add_assoc]
    next =>
      split
      · rfl
      · rw [ev, ih, ev, add_left_comm]
theorem ev_plus (p q : Poly) :
    ev x y (plus p q) = ev x y p + ev x y q := by
  induction p with
  | nil => simp [plus, ev]
  | cons a p ih => rw [plus, ev_ins, ih, ev, add_assoc]
theorem ev_times (a : Mon) (q : Poly) :
    ev x y (times a q) = valM x y a * ev x y q := by
  induction q with
  | nil => simp [times,ev]
  | cons b q ih =>
    change valM x y ⟨a.w+b.w,a.t+b.t,a.c*b.c⟩ + ev x y (times a q) = _
    rw [ih, ev, mul_add]
    simp only [valM,pow_add,Int.cast_mul]
    ring
theorem ev_mul (p q : Poly) :
    ev x y (mul p q) = ev x y p * ev x y q := by
  induction p with
  | nil => simp [mul, ev]
  | cons a p ih => rw [mul, ev_plus, ev_times, ih, ev, add_mul]
structure Edge where
  mask : ℕ
  dst : ℕ
  turns : ℕ
def advance (Q : ℕ → Poly) : List Edge → Poly
  | [] => []
  | e::es => plus (times ⟨1,e.turns,1⟩ (Q e.dst)) (advance Q es)
def row (X : ℕ → R) : List Edge → R
  | [] => 0
  | e::es => y^e.turns * X e.dst + row X es
theorem ev_adv (Q : ℕ → Poly) (es : List Edge) :
    ev x y (advance Q es) = x * row y (fun j => ev x y (Q j)) es := by
  induction es with
  | nil => simp [advance, row, ev]
  | cons e es ih =>
    rw [advance, ev_plus, ev_times, ih,row]
    simp only [valM,pow_one,Int.cast_one,mul_one,mul_assoc,mul_add]
end Strip
