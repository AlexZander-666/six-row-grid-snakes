import Data
namespace P278.Bridge
open Band
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
def trimRow (i : ℕ) : Bool :=
  (full.edges i).all (fun e => decide (e.dst < 471 ∧ e.mask < 64)) &&
  (full.terminal i == none || useful i) &&
  ((full.edges i).all fun e => !(useful e.dst) || useful i) &&
  (Six.core.edges i == (full.edges i).filter fun e => useful e.dst)
theorem trim : (List.range 471).all trimRow = true := by decide +kernel
theorem trim_spec {i : ℕ} (hi : i < 471) :
    (∀ e ∈ full.edges i, e.dst < 471 ∧ e.mask < 64) ∧
    (full.terminal i = none ∨ useful i = true) ∧
    (∀ e ∈ full.edges i, useful e.dst = true → useful i = true) ∧
    Six.core.edges i = (full.edges i).filter (fun e => useful e.dst) := by
  have h := List.all_eq_true.mp trim i (List.mem_range.mpr hi)
  simpa [trimRow,and_assoc,imp_iff_not_or] using h

theorem to_full {i w t} (r : Run Six.core i w t) (hi : i < 471) :
    Run full i w t ∧ ∀ m ∈ w, m < 64 := by
  induction r with
  | stop he => exact ⟨.stop he,by simp⟩
  | @step i k w e he r ih =>
    rw [(trim_spec hi).2.2.2] at he
    have hem := (List.mem_filter.mp he).1
    have hb := (trim_spec hi).1 e hem
    obtain ⟨h1,h2⟩ := ih hb.1
    exact ⟨.step hem h1,List.forall_mem_cons.mpr ⟨hb.2,h2⟩⟩

theorem to_core {i w t} (r : Run full i w t) (hi : i < 471) :
    Run Six.core i w t ∧ useful i = true := by
  induction r with
  | stop he =>
    refine ⟨.stop he,?_⟩
    exact (trim_spec hi).2.1.resolve_left (by rw [he]; simp)
  | @step i k w e he r ih =>
    obtain ⟨h1,h2⟩ := ih ((trim_spec hi).1 e he).1
    exact ⟨.step (e:=e) (by rw [(trim_spec hi).2.2.2]; exact List.mem_filter.mpr ⟨he,h2⟩) h1,
      (trim_spec hi).2.2.1 e he h2⟩
theorem core_valid (w : List ℕ) (t : ℕ) (r : Run Six.core 0 w t) :
    ∀ m ∈ w, m < 64 := (to_full r (by decide)).2
end P278.Bridge
