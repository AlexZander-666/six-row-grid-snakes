import Std

/-!
# The optimal strip for labelled column walks

The graph presented here is the useful part of the transfer, with original breadth-first indices.
All costs are charged on labelled columns except for the residual charge at the virtual boundary.
The arguments work directly with lists of column masks and exact turn counts.
-/

namespace Band

/-- A real column, the index of its target, and all turns settled on this edge. -/
structure Edge where
  mask : Nat
  dst : Nat
  turns : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- Rows outside the valid index range are never inspected by a reachable run. -/
structure Graph where
  size : Nat
  edges : Nat → List Edge
  terminal : Nat → Option Nat

/-- Column size from the six row bits. -/
def pop (m : Nat) : Nat :=
  m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2 + m / 16 % 2 + m / 32 % 2

/-- The adjusted area increment of one actual column, including an empty one. -/
def weight (m : Nat) : Int := 4 * (pop m : Int) - 15

/-- The area of a word counts occupied cells in every column. -/
def area (w : List Nat) := (w.map pop).sum

/-- The total adjustment, with no adjustment for a virtual boundary. -/
def score (w : List Nat) : Int := 4 * (area w : Int) - 15 * (w.length : Int)

@[simp] theorem score_nil : score [] = 0 := rfl

@[simp] theorem score_cons (m : Nat) (w : List Nat) :
    score (m :: w) = weight m + score w := by
  simp [score, area, weight]
  omega

theorem score_mod (w : List Nat) : score w % 4 = (w.length : Int) % 4 := by
  unfold score
  omega

/-- Acceptance with the exact terminal turn charge. Leading and trailing real zeros remain in w. -/
inductive Run (g : Graph) : Nat → List Nat → Nat → Prop where
  | stop {i t} (h : g.terminal i = some t) : Run g i [] t
  | step {i t w e} (h : e ∈ g.edges i) (r : Run g e.dst w t) :
      Run g i (e.mask :: w) (e.turns + t)

/-- A prefix walk without a terminal charge. -/
inductive Walk (g : Graph) : Nat → List Nat → Nat → Nat → Prop where
  | nil (i) : Walk g i [] i 0
  | cons {i j t w e} (h : e ∈ g.edges i) (r : Walk g e.dst w j t) :
      Walk g i (e.mask :: w) j (e.turns + t)

variable {g : Graph} {i j t k : Nat} {w v : List Nat}

theorem Walk.join (p : Walk g i w j t) (r : Run g j v k) :
    Run g i (w ++ v) (t + k) := by
  induction p with
  | nil => simpa using r
  | cons h _ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact Run.step h (ih r)

/-- Upper bounds on the prefix and suffix at each vertex. -/
structure Pot where
  u : Nat → Int
  v : Nat → Int

/-- A finite local certificate. -/
structure Local (g : Graph) (p : Pot) : Prop where
  start : 0 < g.size
  init : p.u 0 = 0
  joint : ∀ i, i < g.size → p.u i + p.v i ≤ 11
  term : ∀ i, i < g.size → ∀ t, g.terminal i = some t → 0 ≤ p.v i
  arc : ∀ i, i < g.size → ∀ e ∈ g.edges i, e.dst < g.size ∧
    p.u i + weight e.mask ≤ p.u e.dst ∧ weight e.mask + p.v e.dst ≤ p.v i

variable {p : Pot}

/-- Both potential inequalities telescope along every walk in the useful graph. -/
theorem Walk.bounds (h : Local g p) (r : Walk g i w j t) (hi : i < g.size) :
    j < g.size ∧ p.u i + score w ≤ p.u j ∧ score w + p.v j ≤ p.v i := by
  induction r with
  | nil => simp [hi]
  | cons he _ ih =>
    obtain ⟨hd, hu, hv⟩ := h.arc _ hi _ he
    obtain ⟨hj, h₁, h₂⟩ := ih hd
    rw [score_cons]
    exact ⟨hj, by omega, by omega⟩

/-- Positive adjusted cycles are impossible. -/
theorem Walk.no_positive_cycle (h : Local g p) (r : Walk g i w i t) (hi : i < g.size) :
    score w ≤ 0 := by
  have := (r.bounds h hi).2.1
  omega

/-- Every terminal suffix costs at most the reverse potential. -/
theorem Run.bound (h : Local g p) (r : Run g i w t) (hi : i < g.size) :
    score w ≤ p.v i := by
  induction r with
  | stop ht => exact h.term _ hi _ ht
  | step he _ ih =>
    obtain ⟨hd, _, hv⟩ := h.arc _ hi _ he
    have := ih hd
    rw [score_cons]
    omega

/-- The lower cut bound applies only when the full score has a suitable lower bound. -/
theorem cut_bound (h : Local g p) (a : Walk g 0 w j t) (b : Run g j v k)
    (d : Int) (hd : d ≤ score (w ++ v)) :
    d - p.v j ≤ score w ∧ score w ≤ p.u j := by
  obtain ⟨hj, hu, _⟩ := a.bounds h h.start
  have hv := b.bound h hj
  have h₀ := h.init
  have hadd : score (w ++ v) = score w + score v := by
    simp [score, area]
    omega
  omega

/-- The strip guard for an intermediate or terminal cut. -/
def InBand (p : Pot) (i : Nat) (z : Int) : Prop := 8 ≤ z + p.v i ∧ z ≤ p.u i

/-- A strip walk includes the terminal charge and every original edge label. -/
inductive Lift (g : Graph) (p : Pot) : Nat → Int → List Nat → Nat → Prop where
  | stop {i z t} (hz : InBand p i z) (ht : g.terminal i = some t) (lo : 8 ≤ z)
      (hi : z ≤ 11) : Lift g p i z [] t
  | step {i z e w t} (hz : InBand p i z) (he : e ∈ g.edges i)
      (r : Lift g p e.dst (z + weight e.mask) w t) :
      Lift g p i z (e.mask :: w) (e.turns + t)

/-- Each strip row uses at most four integral scores. -/
theorem InBand.four (h : Local g p) (hi : i < g.size) {z : Int} (hz : InBand p i z) :
    ∃ d : Fin 4, z = p.u i - (d.val : Int) := by
  have := h.joint _ hi
  unfold InBand at hz
  exact ⟨⟨(p.u i - z).toNat, by omega⟩, by simp; omega⟩

/-- Lift a suffix whenever the final score is high enough and the incoming upper bound holds. -/
theorem Run.lift (h : Local g p) (r : Run g i w t) (hi : i < g.size) {z : Int}
    (hu : z ≤ p.u i) (lo : 8 ≤ z + score w) : Lift g p i z w t := by
  induction r generalizing z with
  | stop ht =>
    have := h.term _ hi _ ht
    have := h.joint _ hi
    rw [score_nil] at lo
    exact Lift.stop (by unfold InBand; omega) ht (by omega) (by omega)
  | step he r ih =>
    obtain ⟨hd, he₁, he₂⟩ := h.arc _ hi _ he
    have := r.bound h hd
    rw [score_cons] at lo
    exact Lift.step (by unfold InBand; omega) he (ih hd (by omega) (by omega))

/-- Erasing the adjustment keeps the identical word and the identical number of turns. -/
theorem Lift.erase {z : Int} (r : Lift g p i z w t) :
    Run g i w t ∧ 8 ≤ z + score w ∧ z + score w ≤ 11 := by
  induction r with
  | stop _ ht lo hi => exact ⟨.stop ht, by simp [lo], by simp [hi]⟩
  | step _ he _ ih =>
    rw [score_cons]
    exact ⟨.step he ih.1, by omega, by omega⟩

/-- Full transfer and strip agree word for word on the high-score part. -/
theorem lift_iff (h : Local g p) :
    Lift g p 0 0 w t ↔ Run g 0 w t ∧ 8 ≤ score w := by
  constructor
  · intro r
    exact ⟨r.erase.1, by simpa using r.erase.2.1⟩
  · rintro ⟨r, lo⟩
    exact r.lift h h.start (by rw [h.init]; omega) (by simpa using lo)


/-- Local arithmetic and terminal checks on a single row. -/
def goodRow (g : Graph) (p : Pot) (i : Nat) : Bool :=
  decide (p.u i + p.v i ≤ 11) &&
  (match g.terminal i with | none => true | some _ => decide (0 ≤ p.v i)) &&
  (g.edges i).all fun e ↦
    decide (e.dst < g.size ∧ p.u i + weight e.mask ≤ p.u e.dst ∧
      weight e.mask + p.v e.dst ≤ p.v i)

/-- From a verified table to unrestricted propositional local bounds. -/
theorem local_of_check (hi : 0 < g.size) (h₀ : p.u 0 = 0)
    (h : (List.range g.size).all (goodRow g p) = true) : Local g p := by
  have atRow := fun i (hi : i < g.size) ↦ List.all_eq_true.mp h i (List.mem_range.mpr hi)
  refine ⟨hi, h₀, ?_, ?_, ?_⟩
  · intro i hsize
    have hrow := atRow i hsize
    simp only [goodRow, Bool.and_eq_true, decide_eq_true_eq] at hrow
    exact hrow.1.1
  · intro i hsize t ht
    have hrow := atRow i hsize
    simp only [goodRow, ht, Bool.and_eq_true, decide_eq_true_eq] at hrow
    exact hrow.1.2
  · intro i hsize e he
    have hrow := atRow i hsize
    simp only [goodRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrow
    exact hrow.2 e he

/-- The generic all-width score, allowing exactly two small exceptions. -/
def target (n : Nat) : Int := if n = 2 ∨ n = 6 then 6 else 8 + (n : Int) % 4

/-- A test of nonemptiness at a given width in a graph. -/
def possible (g : Graph) : Nat → Nat → Bool
  | 0, i => (g.terminal i).isSome
  | n + 1, i => (g.edges i).any fun e ↦ possible g n e.dst

theorem Run.possible_true (r : Run g i w t) : possible g w.length i = true := by
  induction r with
  | stop ht => simp [possible, ht]
  | step he _ ih =>
    simp only [List.length_cons, possible, List.any_eq_true]
    exact ⟨_, he, ih⟩

/-- Label-preserving correspondence between a numbered transfer and the conceptual strip. -/
structure Match (g : Graph) (p : Pot) (a : Graph) (q : Nat → Nat × Int) : Prop where
  start : 0 < a.size
  init : q 0 = (0, 0)
  good : ∀ j, j < a.size → InBand p (q j).1 (q j).2
  term : ∀ j, j < a.size → ∀ t, a.terminal j = some t ↔
    g.terminal (q j).1 = some t ∧ 8 ≤ (q j).2 ∧ (q j).2 ≤ 11
  fwd : ∀ j, j < a.size → ∀ e ∈ a.edges j,
    e.dst < a.size ∧ (q e.dst).2 = (q j).2 + weight e.mask ∧
      (⟨e.mask, (q e.dst).1, e.turns⟩ : Edge) ∈ g.edges (q j).1
  rev : ∀ j, j < a.size → ∀ e ∈ g.edges (q j).1,
    InBand p e.dst ((q j).2 + weight e.mask) →
      ∃ k, k < a.size ∧ q k = (e.dst, (q j).2 + weight e.mask) ∧
        (⟨e.mask, k, e.turns⟩ : Edge) ∈ a.edges j

variable {a : Graph} {q : Nat → Nat × Int}

/-- The alignment of the labelled strip also preserves the virtual boundary. -/
theorem Match.forward (h : Match g p a q) (r : Run a j w t) (hj : j < a.size) :
    Lift g p (q j).1 (q j).2 w t := by
  induction r with
  | stop ht =>
    obtain ⟨ht', hlo, hhi⟩ := (h.term _ hj _).mp ht
    exact .stop (h.good _ hj) ht' hlo hhi
  | step he _ ih =>
    obtain ⟨hd, hz, he'⟩ := h.fwd _ hj _ he
    have rr := ih hd
    rw [hz] at rr
    have tmp := Lift.step (h.good _ hj) he' rr
    exact tmp

theorem Lift.guard {z : Int} (r : Lift g p i z w t) : InBand p i z := by
  cases r with
  | stop hz _ _ _ => exact hz
  | step hz _ _ => exact hz

/-- A suffix can be transferred from its exact labelled entry, without a symmetry factor. -/
theorem Match.reverse (h : Match g p a q) {z : Int} (r : Lift g p i z w t)
    (hj : j < a.size) (hq : q j = (i, z)) : Run a j w t := by
  induction r generalizing j with
  | stop _ ht lo hi =>
    apply Run.stop
    rw [h.term _ hj, hq]
    exact ⟨ht, lo, hi⟩
  | step _ he rr ih =>
    have rev := h.rev _ hj
    rw [hq] at rev
    obtain ⟨k, hk, heq, ha⟩ := rev _ he rr.guard
    have tmp := Run.step ha (ih hk heq)
    exact tmp

/-- The actual strip transfer counts precisely the high-score words, including turns. -/
theorem Match.high (h : Match g p a q) (l : Local g p) :
    Run a 0 w t ↔ Run g 0 w t ∧ 8 ≤ score w := by
  rw [← lift_iff l]
  constructor
  · intro r
    have rr := h.forward r h.start
    rw [h.init] at rr
    exact rr
  · intro r
    exact h.reverse r h.start h.init

/-- Excluding the two widths from the strip automatically lowers their upper bound by four. -/
theorem Match.cap (h : Match g p a q) (l : Local g p) (h₂ : possible a 2 0 = false)
    (h₆ : possible a 6 0 = false) (r : Run g 0 w t) : score w ≤ target w.length := by
  have hm := score_mod w
  have hb := r.bound l l.start
  have hj := l.joint 0 l.start
  have hz := l.init
  unfold target
  split
  · next hx =>
    have hn : score w < 8 := by
      apply Classical.byContradiction
      intro hbad
      have yes := ((h.high l).mpr ⟨r, by omega⟩).possible_true
      rcases hx with hlen | hlen
      · rw [hlen, h₂] at yes
        contradiction
      · rw [hlen, h₆] at yes
        contradiction
    omega
  · omega

/-- Coefficientwise membership, including the small-width corrections and the zero-width case. -/
theorem Match.exact (h : Match g p a q) (l : Local g p) (h₂ : possible a 2 0 = false)
    (h₆ : possible a 6 0 = false) :
    (Run g 0 w t ∧ score w = target w.length) ↔
    Run a 0 w t ∨ ((w.length = 2 ∨ w.length = 6) ∧ Run g 0 w t ∧ score w = 6) := by
  rw [h.high l]
  by_cases hs : w.length = 2 ∨ w.length = 6
  · simp only [target, hs, if_true, true_and]
    constructor
    · exact Or.inr
    · rintro (⟨r, hlo⟩ | e)
      · have := h.cap l h₂ h₆ r
        rw [target, if_pos hs] at this
        omega
      · exact e
  · simp only [target, hs, if_false, false_and, or_false]
    refine and_congr_right fun r ↦ ?_
    have := h.cap l h₂ h₆ r
    rw [target, if_neg hs] at this
    have hm := score_mod w
    constructor <;> intro <;> omega

end Band
