import BandData

/-! Vertexwise certification of both directions of the trim, including all edge labels and fees. -/

namespace Band

def retained (p : Pot) (z : Int) (e : Edge) : Bool :=
  decide (8 ≤ z + weight e.mask + p.v e.dst ∧ z + weight e.mask ≤ p.u e.dst)

theorem retained_iff (p : Pot) (z : Int) (e : Edge) :
    retained p z e = true ↔ InBand p e.dst (z + weight e.mask) := by
  simp [retained, InBand]

/-- For a strip row, compare the full ordered list of projected labelled destinations and costs
against the row obtained by filtering only with the local cut bounds. -/
def aligned (g : Graph) (p : Pot) (a : Graph) (q : Nat → Nat × Int) (j : Nat) : Bool :=
  let i := (q j).1
  let z := (q j).2
  decide (8 ≤ z + p.v i ∧ z ≤ p.u i) &&
  (a.terminal j == if 8 ≤ z ∧ z ≤ 11 then g.terminal i else none) &&
  (a.edges j).all (fun e ↦ decide (e.dst < a.size ∧ (q e.dst).2 = z + weight e.mask)) &&
  ((a.edges j).map (fun e ↦ Edge.mk e.mask (q e.dst).1 e.turns) ==
    (g.edges i).filter (retained p z))

theorem match_of_aligned {g : Graph} {p : Pot} {a : Graph} {q : Nat → Nat × Int}
    (hs : 0 < a.size) (h₀ : q 0 = (0, 0))
    (check : (List.range a.size).all (aligned g p a q) = true) : Match g p a q := by
  have row := fun j (hj : j < a.size) ↦ List.all_eq_true.mp check j (List.mem_range.mpr hj)
  simp only [aligned, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at row
  refine ⟨hs, h₀, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact (row j hj).1.1.1
  · intro j hj t
    rw [(row j hj).1.1.2]
    split
    · next h => exact ⟨fun ht ↦ ⟨ht, h⟩, fun ht ↦ ht.1⟩
    · next h => exact ⟨fun ht ↦ by contradiction, fun ht ↦ (h ht.2).elim⟩
  · intro j hj e he
    have he' : Edge.mk e.mask (q e.dst).1 e.turns ∈
        (a.edges j).map (fun x ↦ Edge.mk x.mask (q x.dst).1 x.turns) :=
      List.mem_map.mpr ⟨e, he, rfl⟩
    rw [(row j hj).2] at he'
    exact ⟨((row j hj).1.2 _ he).1, ((row j hj).1.2 _ he).2, (List.mem_filter.mp he').1⟩
  · intro j hj e he hz
    have hr := List.mem_filter.mpr ⟨he, (retained_iff p (q j).2 e).mpr hz⟩
    rw [← (row j hj).2] at hr
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp hr
    subst e
    obtain ⟨hd, hz'⟩ := (row j hj).1.2 _ hx
    exact ⟨x.dst, hd, Prod.ext rfl hz', hx⟩

namespace Six

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem alignment : Match core pot strip pair := by
  apply match_of_aligned
  · decide
  · rfl
  · decide +kernel

theorem area_cap {w : List Nat} {t : Nat} (r : Run core 0 w t) :
    score w ≤ target w.length :=
  alignment.cap bounds absent2 absent6 r

theorem transfer {w : List Nat} {t : Nat} :
    (Run core 0 w t ∧ score w = target w.length) ↔
    Run strip 0 w t ∨ ((w.length = 2 ∨ w.length = 6) ∧ Run core 0 w t ∧ score w = 6) :=
  alignment.exact bounds absent2 absent6

#print axioms alignment
#print axioms area_cap
#print axioms transfer

end Six
end Band
