import Columns

/-!
# From optimal fixed-coordinate boards to labelled items

The single interface is the state-table simulation. All mask bounds on table runs and
the correspondence of the geometric machine with the original predicates are proved.
-/

namespace P278.Join
open Geometry Bridge Band.Six
open scoped Classical
noncomputable section

/-- The sole interface to the proof of the transition-table simulation. -/
def TableSimulation : Prop :=
  ∀ (w : List ℕ) (t : ℕ), (∀ m ∈ w, m < 64) →
    (Band.Run core 0 w t ↔ Geometry.Run .start (w.map (fun m ↦ decode (bits m))) t)

variable {n : ℕ}

/-- Each accepted labelled word keeps its entire virtual-boundary charge. -/
theorem pack_run (H : TableSimulation) (u : Word n) (t : ℕ) :
    Band.Run core 0 (pack u) t ↔ Accepts u ∧ charge u = t := by
  have h := H (pack u) t (pack_range u)
  change Band.Run core 0 (pack u) t ↔ Geometry.Run .start ((pack u).map rows) t at h
  rw [h, unpack_pack, machine_correct]

theorem run_nonempty {w : List ℕ} {t : ℕ} (r : Band.Run core 0 w t) : 0 < w.length := by
  cases w with
  | nil =>
    cases r with
    | stop ht =>
      rw [show core.terminal 0 = none by rfl] at ht
      contradiction
  | cons => simp

/-- Maximization is over all fixed-coordinate words of this width. -/
theorem winning_iff (H : TableSimulation) (u : Word n) (t : ℕ) :
    (pack u, t) ∈ enumerated n ↔ Winning u ∧ charge u = t := by
  simp only [enumerated_iff, pack_length, true_and]
  constructor
  · rintro ⟨r, hs⟩
    have hn : 0 < n := by simpa using run_nonempty r
    have hu := (pack_run H u t).mp r
    refine ⟨⟨hu.1, ?_⟩, hu.2⟩
    intro v hv
    have rv := (pack_run H v (charge v)).mpr ⟨hv, rfl⟩
    have he := (Band.Six.optimal_iff hn (pack_length u) r).mpr hs
    simpa only [pack_area] using he (pack v) (charge v) (pack_length v) rv
  · rintro ⟨⟨hu, hw⟩, ht⟩
    have r := (pack_run H u t).mpr ⟨hu, ht⟩
    have hn : 0 < n := by simpa using run_nonempty r
    refine ⟨r, (Band.Six.optimal_iff hn (pack_length u) r).mp ?_⟩
    intro v k hv rv
    obtain ⟨v', rfl⟩ := pack_exists v hv (run_range rv bounds.start)
    rw [pack_area, pack_area]
    exact hw v' ((pack_run H v' k).mp rv).1

/-- A bijective reindexing valid for arbitrary additive weights on the turn statistic. -/
theorem sum_items (H : TableSimulation) {A : Type} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    (∑ S : {S : Board n // Optimal S}, f (Turns S.val)) =
      ∑ x ∈ (enumerated n).toFinset, f x.2 := by
  rw [Geometry.optimal_sum]
  refine Finset.sum_bij (fun u _ ↦ (pack u.val, charge u.val)) ?_ ?_ ?_ ?_
  · intro u _
    exact List.mem_toFinset.mpr ((winning_iff H u.val _).mpr ⟨u.property, rfl⟩)
  · intro u _ v _ e
    exact Subtype.ext (pack_injective (Prod.mk.inj e).1)
  · rintro ⟨w, t⟩ h
    have hw := List.mem_toFinset.mp h
    obtain ⟨hlen, r, _⟩ := (enumerated_iff w n t).mp hw
    obtain ⟨u, rfl⟩ := pack_exists w hlen (run_range r bounds.start)
    obtain ⟨hu, heq⟩ := (winning_iff H u t).mp hw
    exact ⟨⟨u, hu⟩, Finset.mem_univ _, Prod.ext rfl heq⟩
  · intro _ _
    rfl

/-- The geometric maximum, including an actual attaining board at every positive width. -/
theorem board_area (H : TableSimulation) (n : ℕ) (hn : 0 < n) :
    (∃ S : Board n, IsSnake S ∧ S.card = maximumArea n) ∧
    (∀ S : Board n, IsSnake S → S.card ≤ maximumArea n) := by
  obtain ⟨⟨w,t,hlen,r,ha⟩, hb⟩ := exact_area n hn
  constructor
  · obtain ⟨u, rfl⟩ := pack_exists w hlen (run_range r bounds.start)
    obtain ⟨S, rfl⟩ := (columns n).surjective u
    refine ⟨S, (accepts_iff S).mpr ((pack_run H _ t).mp r).1, ?_⟩
    rw [area_columns]
    exact (pack_area _).symm.trans ha
  · intro S hS
    have h := (accepts_iff S).mp hS
    have hr := (pack_run H (columns n S) _).mpr ⟨h, rfl⟩
    rw [area_columns]
    change Geometry.weight (columns n S) ≤ maximumArea n
    rw [← pack_area]
    exact hb _ _ (pack_length _) hr

#print axioms pack_run
#print axioms sum_items
#print axioms board_area
end
end P278.Join
