import Trim
import Sound
namespace P278.Bridge
open Geometry

def OK : Prop := (List.range 471).all good = true
variable (H : OK)
include H
theorem certified_row {i : ℕ} (hi : i < 471) :
    finishB (states i) = full.terminal i ∧
    (∀ e ∈ full.edges i, (full.edges i).find? (fun a => a.mask == e.mask) = some e) ∧
    ∀ m < 64, localCheck states full i m = true := by
  have h := List.all_eq_true.mp H i (List.mem_range.mpr hi)
  simp only [good,rowCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  exact ⟨h.1.1,fun e he => (h.1.2 e he).2,h.2⟩

theorem entry_ok {i m : ℕ} (hi : i < 471) (hm : m < 64) (j : State) (t : ℕ) :
    step (unpackS (states i)) (decode (bits m)) = some (j,t) ↔
    ∃ e ∈ full.edges i, e.mask = m ∧ unpackS (states e.dst) = j ∧ e.turns = t := by
  have h := (certified_row H hi).2.2 m hm
  rw [← step_ok]
  constructor
  · intro hstep
    unfold localCheck at h
    cases hs : stepB (states i) (bits m) with
    | none => simp [hs] at hstep
    | some a =>
      obtain ⟨k,u⟩ := a
      cases hf : (full.edges i).find? (fun a => a.mask == m) with
      | none => simp [hs,hf] at h
      | some e =>
        simp [hs,hf] at h
        simp [hs,liftOut] at hstep
        exact ⟨e,List.mem_of_find?_eq_some hf,by simpa using (List.find?_some hf),
          (congrArg unpackS (equal_ok _ _ h.1).symm).trans hstep.1,h.2.symm.trans hstep.2⟩
  · rintro ⟨e,he,rfl,rfl,rfl⟩
    unfold localCheck at h
    rw [(certified_row H hi).2.1 _ he] at h
    cases hs : stepB (states i) (bits e.mask) with
    | none => simp [hs] at h
    | some a =>
      obtain ⟨k,u⟩ := a
      simp [hs] at h
      rw [equal_ok _ _ h.1,h.2]
      rfl

theorem simulate {w : List ℕ} {t i : ℕ} (hv : ∀ m ∈ w, m < 64) (hi : i < 471) :
    Band.Run full i w t ↔
    Run (unpackS (states i)) (w.map fun m => decode (bits m)) t := by
  induction w generalizing i t with
  | nil =>
    rw [List.map_nil,run_nil,← finish_ok,(certified_row H hi).1]
    exact ⟨fun h => by cases h with | stop he => exact he, Band.Run.stop⟩
  | cons m w ih =>
    obtain ⟨hm,hw⟩ := List.forall_mem_cons.mp hv
    rw [List.map_cons,run_cons]
    constructor
    · intro r
      cases r with
      | @step i k w e he rr =>
        exact ⟨_,_,_,(entry_ok H hi hm ..).mpr ⟨e,he,rfl,rfl,rfl⟩,
          (ih hw ((trim_spec hi).1 e he).1).mp rr,rfl⟩
    · rintro ⟨j,u,v,hs,r,rfl⟩
      obtain ⟨e,he,rfl,rfl,rfl⟩ := (entry_ok H hi hm j u).mp hs
      exact .step he ((ih hw ((trim_spec hi).1 e he).1).mpr r)
theorem bridge (w : List ℕ) (t : ℕ) (hv : ∀ m ∈ w, m < 64) :
    Band.Run Band.Six.core 0 w t ↔ Run .start (w.map fun m => decode (bits m)) t := by
  have h : Band.Run Band.Six.core 0 w t ↔ Band.Run full 0 w t :=
    ⟨fun r => (to_full r (by decide)).1,fun r => (to_core r (by decide)).1⟩
  rw [h,simulate H hv (by decide)]
  rfl
end P278.Bridge
