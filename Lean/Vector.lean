import Words
import Assembly
import BandLists

namespace Band.Six
open PowerSeries
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def same (i : ℕ) : Bool :=
  decide ((strip.edges i).map Edge.mask |>.Nodup) &&
  (strip.edges i).all (fun e => decide (e.dst < strip.size)) &&
  decide (strip.terminal i = Strip.terminal i) &&
  decide ((((strip.edges i).map conv).map (fun e => (e.mask,e.dst,e.turns))) =
    ((Strip.edges i).map fun e => (e.mask,e.dst,e.turns)))

theorem verified : (List.range strip.size).all same = true := by decide +kernel
theorem consistent (i : ℕ) (hi : i < strip.size) :
    ((strip.edges i).map Edge.mask).Nodup ∧
    (∀ e ∈ strip.edges i, e.dst < strip.size) ∧
    strip.terminal i = Strip.terminal i ∧ (strip.edges i).map conv = Strip.edges i := by
  have he := List.all_eq_true.mp verified i (List.mem_range.mpr hi)
  simp only [same,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at he
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := he
  refine ⟨ha,hb,hc,?_⟩
  exact List.map_injective_iff.mpr (fun (x y : Strip.Edge) h => by cases x; cases y; simp_all only [Prod.mk.injEq]) hd

theorem unique_strip : Deterministic strip :=
  fun i hi => ⟨(consistent i hi).1,(consistent i hi).2.1⟩

theorem at_width {R : Type} [CommRing R] (y : R) (n i : ℕ) (hi : i < strip.size) :
    value y (words strip n i) = Strip.walks y Strip.edges Strip.terminal n i := by
  rw [walks_value]
  induction n generalizing i with
  | zero => rw [Strip.walks,Strip.walks,(consistent i hi).2.2.1]
  | succ n ih =>
    rw [Strip.walks,Strip.walks,← (consistent i hi).2.2.2]
    have good := (consistent i hi).2.1
    generalize strip.edges i = l at good ⊢
    induction l with
    | nil => rfl
    | cons e es h =>
      rw [List.map_cons,Strip.row,Strip.row]
      have hd := good e (by simp)
      rw [h (fun a ha => good a (List.mem_cons_of_mem _ ha))]
      simp only [conv, ih e.dst hd]
end Band.Six
