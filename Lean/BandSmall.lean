import BandMatch

/-! Exact small corrections obtained by threshold pruning and full terminal scoring. -/

namespace Band

/-- Keep exactly the score-six completions. The reverse potential is only a pruning bound. -/
def small (g : Graph) (p : Pot) : Nat → Nat → Int → List (List Nat × Nat)
  | 0, i, z =>
      match g.terminal i with
      | some t => if z = 6 then [([], t)] else []
      | none => []
  | n + 1, i, z =>
      (g.edges i).flatMap fun e ↦
        let z' := z + weight e.mask
        if 6 ≤ z' + p.v e.dst then
          (small g p n e.dst z').map fun x ↦ (e.mask :: x.1, e.turns + x.2)
        else []

/-- Completeness of the small-width recursion for every suffix, with exact labels and turns. -/
theorem mem_small {g : Graph} {p : Pot} (h : Local g p)
    {i n t : Nat} {w : List Nat} {z : Int} (hi : i < g.size) :
    (w, t) ∈ small g p n i z ↔ w.length = n ∧ Run g i w t ∧ z + score w = 6 := by
  induction n generalizing w t i z with
  | zero =>
    constructor
    · intro hm
      rw [small] at hm
      split at hm
      · next he =>
        split at hm
        · next hz =>
          simp only [List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          exact ⟨rfl, Run.stop he, by simp [hz]⟩
        · contradiction
      · contradiction
    · rintro ⟨hlen, r, hz⟩
      cases w with
      | cons => contradiction
      | nil =>
        cases r with
        | stop he =>
          simp only [score_nil, Int.add_zero] at hz
          simp [small, he, hz]
  | succ n ih =>
    rw [small]
    constructor
    · intro hm
      obtain ⟨e, he, hd⟩ := List.mem_flatMap.mp hm
      dsimp only at hd
      split at hd
      · obtain ⟨⟨v,k⟩, hv, heq⟩ := List.mem_map.mp hd
        cases heq
        obtain ⟨hlen, r, hz⟩ := (ih (h.arc i hi e he).1).mp hv
        exact ⟨by simp [hlen], Run.step he r, by rw [score_cons]; dsimp only; omega⟩
      · contradiction
    · rintro ⟨hlen, r, hz⟩
      cases r with
      | stop => contradiction
      | @step _ k v e he r =>
        have hj := (h.arc i hi e he).1
        have hb := r.bound h hj
        rw [score_cons] at hz
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
        dsimp only
        rw [if_pos (by omega)]
        exact List.mem_map.mpr ⟨(v, k), (ih hj).mpr ⟨hlen, r, by omega⟩, rfl⟩

namespace Six

/-- Correction list with no terms outside the two exceptional widths. -/
def exceptions (n : Nat) : List (List Nat × Nat) :=
  if n = 2 ∨ n = 6 then small core pot n 0 0 else []

theorem mem_exceptions {w : List Nat} {n t : Nat} :
    (w, t) ∈ exceptions n ↔
    w.length = n ∧ (n = 2 ∨ n = 6) ∧ Run core 0 w t ∧ score w = 6 := by
  unfold exceptions
  split
  · next hn => simp [mem_small bounds bounds.start, hn]
  · next hn => simp [hn]

/-- All ordinary words and both exceptional corrections, disjointly. -/
theorem transfer_list {w : List Nat} {n t : Nat} :
    (w.length = n ∧ Run core 0 w t ∧ score w = target w.length) ↔
      (w.length = n ∧ Run strip 0 w t) ∨ (w, t) ∈ exceptions n := by
  rw [transfer, mem_exceptions]
  by_cases h : w.length = n
  · simp [h]
  · simp [h]

/-- No exceptional word can already have been counted by the strip. -/
theorem exceptional_disjoint {w : List Nat} {n t : Nat}
    (h : (w, t) ∈ exceptions n) : ¬Run strip 0 w t := by
  have hs := (mem_exceptions.mp h).2.2.2
  intro r
  have := ((alignment.high bounds).mp r).2
  omega

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

#print axioms transfer_list
#print axioms exceptional_disjoint
end Six
end Band
