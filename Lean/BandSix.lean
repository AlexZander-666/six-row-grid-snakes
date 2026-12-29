import BandLists

/-! The correction coefficients, ordinary-width witnesses and unrestricted optimality theorem. -/

namespace Band.Six

/-- The polynomial R in coefficient form. -/
def correction (n t : Nat) : Nat :=
  if n = 2 then
    if t = 4 ∨ t = 5 then 4 else 0
  else if n = 6 then
    if t = 8 ∨ t = 9 ∨ t = 12 then 16 else if t = 10 then 56 else if t = 11 then 32 else 0
  else 0

/-- The exceptional list contains no repeated labelled outcomes. -/
theorem exceptions_nodup (n : Nat) : (exceptions n).Nodup := by
  by_cases h : n = 2 ∨ n = 6
  · rcases h with rfl | rfl
    · rw [correct2]
      exact unique2
    · rw [correct6]
      exact unique6
  · simp [exceptions, h]

private def checkCounts (n : Nat) (xs : List (List Nat × Nat)) : Bool :=
  (List.range 13).all (fun t ↦ (xs.countP fun x ↦ x.2 == t) == correction n t) &&
  xs.all fun x ↦ decide (x.2 < 13)

private theorem counts_of_check {n : Nat} {xs : List (List Nat × Nat)}
    (h : checkCounts n xs = true) (t : Nat) :
    (xs.countP fun x ↦ x.2 == t) = correction n t := by
  simp only [checkCounts, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  by_cases ht : t < 13
  · exact h.1 t ht
  · have h0 : correction n t = 0 := by
      unfold correction
      split
      · rw [if_neg (by omega)]
      · split
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        · rfl
    rw [h0]
    apply List.countP_eq_zero.mpr
    intro x hx
    have hb := h.2 x hx
    rw [beq_iff_eq]
    omega

/-- Each coefficient of both corrections, and zero at all other widths and turn degrees. -/
theorem exceptions_count (n t : Nat) :
    ((exceptions n).countP fun x ↦ x.2 == t) = correction n t := by
  by_cases h : n = 2 ∨ n = 6
  · rcases h with rfl | rfl
    · rw [correct2]
      exact counts_of_check (by decide +kernel) t
    · rw [correct6]
      exact counts_of_check (by decide +kernel) t
  · have h₂ : n ≠ 2 := by omega
    have h₆ : n ≠ 6 := by omega
    simp [exceptions, correction, h₂, h₆]

/-- Existence of a strip run from a given vertex, with no prescribed turn charge. -/
def Has (i n : Nat) : Prop := ∃ w t, List.length w = n ∧ Run strip i w t

/-- The indicated sequence leads to an allowed endpoint. -/
def leads (f : Nat → Bool) (i : Nat) : List Nat → Bool
  | [] => f i
  | m :: w => (strip.edges i).any fun e ↦ e.mask == m && leads f e.dst w

theorem leads_sound {f : Nat → Bool} {i : Nat} {w : List Nat}
    (h : leads f i w = true) : ∃ j t, Walk strip i w j t ∧ f j = true := by
  induction w generalizing i with
  | nil => exact ⟨i, 0, Walk.nil i, h⟩
  | cons m w ih =>
    simp only [leads, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨e, he, rfl, hr⟩ := h
    obtain ⟨j, t, r, hj⟩ := ih hr
    exact ⟨j, e.turns + t, Walk.cons he r, hj⟩

theorem prepend {i j n : Nat} {w : List Nat} (h : leads (· == j) i w = true)
    (r : Has j n) : Has i (w.length + n) := by
  obtain ⟨k, t, p, hj⟩ := leads_sound h
  have hk : k = j := beq_iff_eq.mp hj
  subst k
  obtain ⟨v, u, hv, hr⟩ := r
  exact ⟨w ++ v, t + u, by simp [hv], p.join hr⟩

/-- Recognition by the ordinary virtual terminal test. -/
def final (i : Nat) : Bool := (strip.terminal i).isSome

theorem final_run {i : Nat} {w : List Nat} (h : leads final i w = true) : Has i w.length := by
  obtain ⟨j, t, p, hj⟩ := leads_sound h
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hj
  exact ⟨w, t + u, rfl, by simpa using p.join (Run.stop hu)⟩

/-- The two four-column segments exchange the actual ports, and each port has its own exit. -/
def paired (a b : Nat) : Bool :=
  leads final a [59] && leads final b [55] &&
  leads (· == b) a [59,2,59,45] && leads (· == a) b [55,16,55,45]

theorem pairs {a b : Nat} (h : paired a b = true) (k : Nat) :
    Has a (4*k+1) ∧ Has b (4*k+1) := by
  simp only [paired, Bool.and_eq_true] at h
  induction k with
  | zero => exact ⟨final_run h.1.1.1, final_run h.1.1.2⟩
  | succ k ih =>
    rw [show 4 * (k + 1) + 1 = 4 + (4 * k + 1) by omega]
    exact ⟨prepend h.1.2 ih.2, prepend h.2 ih.1⟩

private theorem family0 (k : Nat) : Has 0 (4*k+4) := by
  have h := (pairs (a := 154) (b := 188) (by decide +kernel) k).2
  rw [show 4*k+4 = 3+(4*k+1) by omega]
  exact prepend (w := [59,41,45]) (by decide +kernel) h

private theorem family1 (k : Nat) : Has 0 (4*k+5) := by
  have h := (pairs (a := 155) (b := 189) (by decide +kernel) k).2
  rw [show 4*k+5 = 4+(4*k+1) by omega]
  exact prepend (w := [59,42,43,45]) (by decide +kernel) h

private theorem family2 (k : Nat) : Has 0 (4*k+10) := by
  have h := (pairs (a := 156) (b := 190) (by decide +kernel) k).1
  rw [show 4*k+10 = 9+(4*k+1) by omega]
  exact prepend (w := [63,33,46,43,45,53,21,53,45]) (by decide +kernel) h

private theorem family3 (k : Nat) : Has 0 (4*k+3) := by
  have h := (pairs (a := 157) (b := 191) (by decide +kernel) k).2
  rw [show 4*k+3 = 2+(4*k+1) by omega]
  exact prepend (w := [59,45]) (by decide +kernel) h

/-- Every positive width except the two explicit exceptions occurs in the strip. -/
theorem ordinary (n : Nat) (hn : 0 < n) (h₂ : n ≠ 2) (h₆ : n ≠ 6) : Has 0 n := by
  by_cases h : n = 1
  · subst n
    exact final_run (w := [63]) (by decide +kernel)
  by_cases h0 : n % 4 = 0
  · rw [show n = 4*(n/4-1)+4 by omega]
    exact family0 _
  by_cases h1 : n % 4 = 1
  · rw [show n = 4*(n/4-1)+5 by omega]
    exact family1 _
  by_cases h2 : n % 4 = 2
  · rw [show n = 4*(n/4-2)+10 by omega]
    exact family2 _
  rw [show n = 4*(n/4)+3 by omega]
  exact family3 _

/-- The optimum is attained for each positive width, inside the concrete useful transfer. -/
theorem attainment (n : Nat) (hn : 0 < n) :
    ∃ w t, List.length w = n ∧ Run core 0 w t ∧ score w = target n := by
  by_cases h : n = 2 ∨ n = 6
  · have hx : ∃ w t, (w, t) ∈ exceptions n := by
      rcases h with rfl | rfl
      · rw [correct2]
        exact ⟨[29,55], 5, by decide +kernel⟩
      · rw [correct6]
        exact ⟨[23,53,45,43,42,59], 11, by decide +kernel⟩
    obtain ⟨w, t, hmem⟩ := hx
    obtain ⟨hw, _, hr, hs⟩ := mem_exceptions.mp hmem
    exact ⟨w, t, hw, hr, by rw [target, if_pos h, hs]⟩
  · obtain ⟨w, t, hw, hr⟩ := ordinary n hn (by omega) (by omega)
    obtain ⟨r, hs⟩ := transfer.mpr (Or.inl hr)
    exact ⟨w, t, hw, r, by rw [← hw, hs]⟩

/-- The ordinary numerator is written as 2 + 4 j for j = n mod 4. -/
def maximumArea (n : Nat) : Nat :=
  if n = 0 then 0 else if n = 2 then 9 else if n = 6 then 24 else 15 * (n / 4) + 2 + 4 * (n % 4)

theorem maximumArea_adjust (n : Nat) (hn : 0 < n) :
    4 * (maximumArea n : Int) - 15 * (n : Int) = target n := by
  unfold target maximumArea
  split
  · omega
  · split
    · next h => rw [if_pos (Or.inl h)]; omega
    · split
      · next h => rw [if_pos (Or.inr h)]; omega
      · rw [if_neg (by omega)]
        omega

/-- The ordinary and exceptional target is equivalent to the original area maximization. -/
theorem optimal_iff {n : Nat} (hn : 0 < n) {w : List Nat} {t : Nat}
    (hw : w.length = n) (r : Run core 0 w t) :
    (∀ v k, List.length v = n → Run core 0 v k → area v ≤ area w) ↔ score w = target n := by
  constructor
  · intro h
    obtain ⟨v, k, hv, rv, hs⟩ := attainment n hn
    have hu := area_cap r
    have hvw := h v k hv rv
    rw [hw] at hu
    unfold score at *
    omega
  · intro hs v k hv rv
    have hu := area_cap rv
    rw [hv] at hu
    unfold score at *
    omega

/-- The transfer solves maximization directly, not just counting at a preassigned score. -/
theorem maximum_transfer {n : Nat} (hn : 0 < n) {w : List Nat} {t : Nat} :
    (w.length = n ∧ Run core 0 w t ∧
      ∀ v k, List.length v = n → Run core 0 v k → area v ≤ area w) ↔
      (w.length = n ∧ Run strip 0 w t) ∨ (w, t) ∈ exceptions n := by
  rw [← transfer_list]
  refine and_congr_right fun hw ↦ and_congr_right fun r ↦ ?_
  rw [optimal_iff hn hw r, hw]

/-- For each positive width there is a word of the stated area and every word is at most as large. -/
theorem exact_area (n : Nat) (hn : 0 < n) :
    (∃ w t, List.length w = n ∧ Run core 0 w t ∧ area w = maximumArea n) ∧
    (∀ w t, List.length w = n → Run core 0 w t → area w ≤ maximumArea n) := by
  have ha := maximumArea_adjust n hn
  constructor
  · obtain ⟨w,t,hw,hr,hs⟩ := attainment n hn
    refine ⟨w,t,hw,hr,?_⟩
    unfold score at hs
    omega
  · intro w t hw r
    have hc := area_cap r
    rw [hw] at hc
    unfold score at hc
    omega

#print axioms exceptions_count
#print axioms exceptions_nodup
#print axioms ordinary
#print axioms attainment
#print axioms exact_area
#print axioms maximum_transfer

end Band.Six
