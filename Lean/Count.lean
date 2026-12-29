import Vector
namespace Band.Six
open PowerSeries Strip
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
def fixed (n : ℕ) (w : List Item) : Poly := w.map fun p => ⟨n,p.2,1⟩
theorem corrections : plus (fixed 2 winners2) (plus (fixed 6 winners6) []) = corr := by
  decide +kernel

def enumerated (n : ℕ) := exceptions n ++ words strip n 0

theorem enumerated_iff (w : List ℕ) (n t : ℕ) :
    (w,t) ∈ enumerated n ↔ w.length = n ∧ Run core 0 w t ∧ score w = target n := by
  rw [enumerated,List.mem_append,mem_words,or_comm,← transfer_list]
  by_cases h : w.length = n <;> simp [h]

theorem no_duplicates (n : ℕ) : ((enumerated n).map Prod.fst).Nodup := by
  have hw := words_unique unique_strip n 0 (by decide)
  by_cases h : n = 2 ∨ n = 6
  · have he : words strip n 0 = [] := by
      by_contra hne
      obtain ⟨⟨w,t⟩,hm⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hl,r⟩ := (mem_words ..).mp hm
      have hp := r.possible_true
      rw [hl] at hp
      rcases h with rfl|rfl
      · rw [absent2] at hp; contradiction
      · rw [absent6] at hp; contradiction
    rw [enumerated,he,List.append_nil]
    rcases h with rfl|rfl
    · rw [correct2]; decide +kernel
    · rw [correct6]; decide +kernel
  · simpa only [enumerated,exceptions,if_neg h,List.nil_append] using hw
variable {R : Type} [CommRing R] (y : R)
theorem fixed_ev (n : ℕ) (w : List Item) :
    ev X (C y) (fixed n w) = X^n * C (value y w) := by
  induction w with
  | nil => simp [value,fixed,ev]
  | cons a l ih =>
    change valM X (C y) ⟨n,a.2,1⟩ + ev X (C y) (fixed n l) = _
    rw [ih]
    simp [value,valM,mul_add]
theorem exceptional_coeff (n : ℕ) :
    coeff n (ev X (C y) corr) = value y (exceptions n) := by
  rw [← corrections,ev_plus,ev_plus,ev,add_zero,fixed_ev,fixed_ev,map_add,
      coeff_mul_C,coeff_mul_C,coeff_X_pow,coeff_X_pow]
  by_cases h : n = 2
  · subst n; rw [correct2]; simp
  by_cases k : n = 6
  · subst n; rw [correct6]; simp
  simp [h,k,exceptions,value]

theorem at_count (n : ℕ) :
    coeff n (ev X (C y) corr + series y edges terminal 0) =
    ∑ p ∈ (enumerated n).toFinset, y^p.2 := by
  rw [List.sum_toFinset _ ((no_duplicates n).of_map _),map_add,exceptional_coeff,series,
    coeff_mk,← at_width y n 0 (by decide)]
  simp [enumerated,value]

#print axioms at_count
#print axioms no_duplicates
end Band.Six
