import Geometry

/-! Deterministic six-row frontier machine, including the saturated-endpoint convention. -/
namespace P278.Geometry
open Finset
open scoped Classical
noncomputable section

inductive State where
  | start
  | done
  | live (a l : Mask) (P : Rel Row)

def joined (a : Mask) (P : Rel Row) : Prop :=
  ∀ r ∈ a, ∀ s ∈ a, P r s

def hits (a b : Mask) (P : Rel Row) : Prop :=
  ∀ r ∈ a, ∃ s ∈ a, P r s ∧ s ∈ b

def legal (l a b : Mask) : Prop :=
  ∀ r ∈ a, vertical a r + horizontal l b r ≤ 2

def openAll (l a : Mask) (P : Rel Row) : Prop :=
  ∀ r ∈ a, ∃ s ∈ a, P r s ∧ vertical a s + horizontal l ∅ s < 2

/-- Final mask, left contacts, and connectivity on the final mask. -/
def finish : State → Option ℕ
  | .start => none
  | .done => some 0
  | .live a l P => if joined a P then some (tau l a ∅) else none

def advance (a l : Mask) (P : Rel Row) (b : Mask) : Option (State × ℕ) :=
  let Q := nextPart a b P
  if legal l a b ∧ legal a b ∅ ∧ hits a b P ∧ safe a b P then
    if openAll a b Q then some (.live b (b ∩ a) Q, tau l a b)
    else if joined b Q then some (.done, tau l a b + tau a b ∅)
    else none
  else none

def step : State → Mask → Option (State × ℕ)
  | .start, b => if b = ∅ then some (.start,0) else advance ∅ ∅ Eq b
  | .done, b => if b = ∅ then some (.done,0) else none
  | .live a l P, b =>
    if b = ∅ then
      if joined a P then some (.done,tau l a ∅) else none
    else advance a l P b

inductive Run : State → List Mask → ℕ → Prop
  | stop {i t} (h : finish i = some t) : Run i [] t
  | cons {i j b u v w} (h : step i b = some (j,u)) (r : Run j w v) :
    Run i (b :: w) (u+v)

variable {n : ℕ}

theorem run_cons (i : State) (b : Mask) (bs : List Mask) (t : ℕ) :
    Run i (b::bs) t ↔ ∃ j u v, step i b = some (j,u) ∧ Run j bs v ∧ t = u+v := by
  constructor
  · intro h
    cases h with
    | cons e r => exact ⟨_,_,_,e,r,rfl⟩
  · rintro ⟨j,u,v,e,r,rfl⟩
    exact .cons e r

theorem run_nil (i : State) (t : ℕ) : Run i [] t ↔ finish i = some t := by
  constructor
  · intro h
    cases h with
    | stop e => exact e
  · exact Run.stop

theorem run_unique {i : State} {bs : List Mask} {u v : ℕ} (h : Run i bs u) (g : Run i bs v) :
    u = v := by
  induction h generalizing v with
  | stop he => exact Option.some.inj (he.symm.trans ((run_nil ..).mp g))
  | cons e _ ih =>
    obtain ⟨j,t,s,h',r,rfl⟩ := (run_cons ..).mp g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans h'))
    rw [ih r]

def EmptyTail (bs : List Mask) : Prop := ∀ b ∈ bs, b = ∅

theorem done_iff (bs : List Mask) (t : ℕ) :
    Run .done bs t ↔ EmptyTail bs ∧ t = 0 := by
  induction bs generalizing t with
  | nil => simp [run_nil,finish,EmptyTail,eq_comm]
  | cons b bs ih =>
    rw [run_cons]
    by_cases hb : b = ∅
    · subst b
      simp [step,ih,EmptyTail,eq_comm]
    · simp [step,hb,EmptyTail]

theorem can_open (l a b : Mask) (P : Rel Row) (hd : legal l a b)
    (hh : hits a b P) : openAll l a P := by
  intro r hr
  obtain ⟨s,hs,he,hb⟩ := hh r hr
  have h := hd s hs
  refine ⟨s,hs,he,?_⟩
  simp [horizontal,hb] at h ⊢
  omega

theorem restrict_left (l a b : Mask) (r : Row) (hr : r ∈ a) :
    horizontal (a ∩ l) b r = horizontal l b r := by simp [horizontal,hr]

theorem restrict_tau (l a b : Mask) : tau (a ∩ l) a b = tau l a b := by
  unfold tau
  exact congrArg Finset.card (filter_congr fun r hr ↦ by rw [restrict_left _ _ _ _ hr])

theorem restrict_legal (l a b : Mask) : legal (a ∩ l) a b ↔ legal l a b := by
  unfold legal
  exact forall_congr' fun r ↦ forall_congr' fun hr ↦ by rw [restrict_left _ _ _ _ hr]

theorem restrict_open (l a : Mask) (P : Rel Row) : openAll (a ∩ l) a P ↔ openAll l a P := by
  unfold openAll
  refine forall_congr' fun r ↦ forall_congr' fun hr ↦ exists_congr fun s ↦ ?_
  exact and_congr_right fun hs ↦ by rw [restrict_left _ _ _ _ hs]

/-- A saturated component forces immediate termination or rejection. -/
theorem sealed (l a : Mask) (P : Rel Row) (bs : List Mask) (t : ℕ)
    (h : ¬openAll l a P) :
    Run (.live a l P) bs t ↔ joined a P ∧ EmptyTail bs ∧ t = tau l a ∅ := by
  cases bs with
  | nil =>
    rw [run_nil,finish]
    split <;> simp_all [EmptyTail,eq_comm]
  | cons b bs =>
    rw [run_cons]
    by_cases hb : b = ∅
    · subst b
      by_cases hj : joined a P <;> simp [step,hj,done_iff,EmptyTail,eq_comm]
    · have bad : ¬(legal l a b ∧ legal a b ∅ ∧ hits a b P ∧ safe a b P) :=
        fun hc ↦ h (can_open l a b P hc.1 hc.2.2.1)
      simp [step,hb,advance,bad,EmptyTail]

def allowed (l a : Mask) (P : Rel Row) (b : Mask) : Prop :=
  legal l a b ∧ legal a b ∅ ∧ hits a b P ∧ safe a b P

theorem advance_iff (a l : Mask) (P : Rel Row) (b : Mask) (bs : List Mask) (t : ℕ) :
    (∃ j u v, advance a l P b = some (j,u) ∧ Run j bs v ∧ t = u+v) ↔
    allowed l a P b ∧ ∃ v, Run (.live b (b ∩ a) (nextPart a b P)) bs v ∧ t = tau l a b + v := by
  by_cases h : allowed l a P b
  · rw [and_iff_right h]
    unfold allowed at h
    simp only [advance,if_pos h]
    by_cases ho : openAll a b (nextPart a b P)
    · simp [ho]
    · have hn := mt (restrict_open a b (nextPart a b P)).mp ho
      by_cases hj : joined b (nextPart a b P) <;>
        simp [ho,hj,sealed _ _ _ _ _ hn,restrict_tau,done_iff]
  · simp [h]
    unfold allowed at h
    simp [advance,h]

def stub (a l : Mask) (P : Rel Row) : State :=
  if a = ∅ then .start else .live a (a ∩ l) P

theorem allowed_empty (a l : Mask) (P : Rel Row) :
    allowed l a P ∅ ↔ a = ∅ := by
  constructor
  · intro h
    apply eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨s,_,_,h'⟩ := h.2.2.1 r hr
    simp at h'
  · rintro rfl
    simp [allowed,legal,hits,safe,localEdges,avoids]

theorem stub_stop (a l : Mask) (P : Rel Row) (t : ℕ) :
    Run (stub a l P) [] t ↔ a ≠ ∅ ∧ joined a P ∧ t = tau l a ∅ := by
  rw [run_nil]
  by_cases ha : a = ∅ <;> by_cases hj : joined a P <;>
    simp [stub,ha,finish,hj,restrict_tau,eq_comm]

theorem stub_cons (a l : Mask) (P : Rel Row) (b : Mask) (bs : List Mask) (t : ℕ)
    (hP : a = ∅ → P = Eq) :
    Run (stub a l P) (b::bs) t ↔
    (a ≠ ∅ ∧ joined a P ∧ EmptyTail (b::bs) ∧ t = tau l a ∅) ∨
    (allowed l a P b ∧ ∃ v, Run (stub b a (nextPart a b P)) bs v ∧ t = tau l a b + v) := by
  rw [run_cons]
  by_cases hb : b = ∅
  · subst b
    by_cases ha : a = ∅
    · subst a
      simp [stub,step,allowed_empty,tau]
    · by_cases hj : joined a P <;>
        simp [stub,ha,step,hj,allowed_empty,EmptyTail,done_iff,restrict_tau]
  · have he : ¬EmptyTail (b::bs) := fun h ↦ hb (h b (by simp))
    simp only [he,false_and,and_false,false_or]
    by_cases ha : a = ∅
    · subst a
      rw [hP rfl]
      simp only [stub,if_true,if_neg hb,step]
      rw [advance_iff]
      simp [allowed,legal,tau]
    · simp only [stub,if_neg ha,if_neg hb,step]
      rw [advance_iff,restrict_tau]
      simp only [allowed,restrict_legal]

/-- One-based real columns, with two zero-width boundary masks. -/
def col (w : Word n) (k : ℕ) : Mask :=
  if h : 0 < k ∧ k ≤ n then w ⟨k-1,by omega⟩ else ∅

@[simp] theorem col_zero (w : Word n) : col w 0 = ∅ := by simp [col]
@[simp] theorem col_succ (w : Word n) (c : Fin n) : col w (c.val+1) = w c := by
  simp [col]

theorem col_out (w : Word n) (k : ℕ) (hk : n < k) : col w k = ∅ := by simp [col,not_le.mpr hk]

theorem col_left (w : Word n) (c : Fin n) : col w c.val = left w c := by
  by_cases h : c.val = 0
  · rw [first_left w c h,h,col_zero]
  · let d : Fin n := ⟨c.val-1,by omega⟩
    have hd : d.val+1 = c.val := by dsimp [d];omega
    rw [left_prev w c d hd,← col_succ w d,hd]

theorem col_right (w : Word n) (c : Fin n) : col w (c.val+2) = right w c := by
  by_cases h : c.val+1 = n
  · rw [last_right w c h,col_out _ _ (by omega)]
  · let d : Fin n := ⟨c.val+1,by omega⟩
    rw [right_next w c d rfl]
    exact col_succ w d

theorem part_empty (w : Word n) (k : ℕ) (hk : k ≤ n) (h : col w k = ∅) :
    part w k = Eq := by
  cases k with
  | zero => rfl
  | succ k =>
    let c : Fin n := ⟨k,by omega⟩
    have he : w c = ∅ := (col_succ w c).symm.trans h
    rw [← (local_correct w c).1,he]
    funext r s
    simp [nextPart,localEdges,joinAll,startRel]

def suffix (w : Word n) (k : ℕ) : List Mask := (List.ofFn w).drop k

@[simp] theorem suffix_end (w : Word n) : suffix w n = [] := by simp [suffix]
theorem suffix_step (w : Word n) (k : ℕ) (hk : k < n) :
    suffix w k = col w (k+1) :: suffix w (k+1) := by
  unfold suffix
  rw [List.drop_eq_getElem_cons (by simpa using hk)]
  simp [col,hk]

theorem empty_suffix (w : Word n) (k : ℕ) (hk : k ≤ n) :
    EmptyTail (suffix w k) ↔ ∀ i, k < i → col w i = ∅ := by
  induction hk using Nat.decreasingInduction with
  | self =>
    simp only [suffix_end,EmptyTail,List.not_mem_nil,false_implies,implies_true,true_iff]
    exact col_out w
  | of_succ k hk ih =>
    rw [suffix_step w k hk]
    have he : ∀ x xs, EmptyTail (x::xs) ↔ x = ∅ ∧ EmptyTail xs := by simp [EmptyTail]
    rw [he,ih]
    constructor
    · rintro ⟨h,h'⟩ i hi
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hlt
      · exact h
      · exact h' i hlt
    · exact fun h ↦ ⟨h _ (Nat.lt_succ_self k),fun i hi ↦ h i (by omega)⟩


def feeAt (w : Word n) (k : ℕ) : ℕ := tau (col w (k-1)) (col w k) (col w (k+1))

def tally (w : Word n) (k : ℕ) : ℕ := ∑ i ∈ Ico k (n+1), feeAt w i

theorem tally_step (w : Word n) (k : ℕ) (hk : k ≤ n) :
    tally w k = feeAt w k + tally w (k+1) := by
  unfold tally
  rw [← insert_Ico_add_one_left_eq_Ico (show k < n+1 by omega),sum_insert]
  simp

theorem tally_last (w : Word n) (k : ℕ) (hk : k ≤ n)
    (h : ∀ i, k < i → col w i = ∅) :
    tally w k = tau (col w (k-1)) (col w k) ∅ := by
  rw [tally_step w k hk]
  have ht : tally w (k+1) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have := (mem_Ico.mp hi).1
    simp [feeAt,h i (by omega),tau]
  rw [ht,Nat.add_zero,feeAt,h (k+1) (by omega)]

theorem tally_charge (w : Word n) : tally w 0 = charge w := by
  unfold tally charge
  rw [← range_eq_Ico,sum_range_succ']
  have hz : feeAt w 0 = 0 := by simp [feeAt,tau]
  rw [hz,Nat.add_zero,← Fin.sum_univ_eq_sum_range (fun i ↦ feeAt w (i+1))]
  apply sum_congr rfl
  intro c _
  rw [feeAt,Nat.add_sub_cancel,col_succ,col_left,col_right]

def pass (w : Word n) (i : ℕ) : Prop :=
  allowed (col w (i-1)) (col w i) (part w i) (col w (i+1))

def ending (w : Word n) (j : ℕ) : Prop :=
  j ≤ n ∧ col w j ≠ ∅ ∧ joined (col w j) (part w j) ∧ (∀ i, j < i → col w i = ∅)

def plan (w : Word n) (k : ℕ) : Prop :=
  ∃ j, k ≤ j ∧ ending w j ∧ ∀ i, k ≤ i → i < j → pass w i

theorem plan_step (w : Word n) (k : ℕ) :
    plan w k ↔ ending w k ∨ pass w k ∧ plan w (k+1) := by
  constructor
  · rintro ⟨j,hkj,hj,h⟩
    rcases eq_or_lt_of_le hkj with rfl | hlt
    · exact .inl hj
    · exact .inr ⟨h k le_rfl hlt,j,hlt,hj,fun i hi hij ↦ h i (by omega) hij⟩
  · rintro (h | ⟨hp,j,hj,he,h⟩)
    · exact ⟨k,le_rfl,h,fun i hi hi' ↦ by omega⟩
    · refine ⟨j,by omega,he,?_⟩
      intro i hi hij
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact hp
      · exact h i hlt hij

theorem plan_end (w : Word n) : plan w n ↔ ending w n := by
  rw [plan_step]
  have hn : ¬plan w (n+1) := by
    rintro ⟨j,hj,he,_⟩
    have := he.1
    omega
  simp [hn]

def current (w : Word n) (k : ℕ) : State :=
  stub (col w k) (col w (k-1)) (part w k)

theorem run_plan (w : Word n) (k : ℕ) (hk : k ≤ n) (t : ℕ) :
    Run (current w k) (suffix w k) t ↔ plan w k ∧ t = tally w k := by
  induction hk using Nat.decreasingInduction generalizing t with
  | self =>
    have he := col_out w
    rw [current,suffix_end,stub_stop,plan_end,tally_last w n le_rfl he]
    simp only [ending,le_refl,true_and,iff_true_intro he,and_true,and_assoc]
  | of_succ k hk ih =>
    have hc : nextPart (col w k) (col w (k+1)) (part w k) = part w (k+1) := by
      let c : Fin n := ⟨k,hk⟩
      rw [show col w k = left w c from col_left w c,
        show col w (k+1) = w c from col_succ w c]
      exact (local_correct w c).1
    rw [current,suffix_step w k hk,stub_cons _ _ _ _ _ _ (part_empty w k hk.le),hc]
    have hs : stub (col w (k+1)) (col w k) (part w (k+1)) = current w (k+1) := by
      simp [current]
    rw [hs,← suffix_step w k hk,empty_suffix w k hk.le,plan_step,or_and_right]
    apply or_congr
    · unfold ending
      have he := tally_last w k hk.le
      grind
    · rw [tally_step w k hk.le]
      simp only [ih,pass,feeAt]
      constructor
      · rintro ⟨hp,v,⟨h,rfl⟩,rfl⟩
        exact ⟨⟨hp,h⟩,rfl⟩
      · rintro ⟨⟨hp,h⟩,rfl⟩
        exact ⟨hp,_,⟨h,rfl⟩,rfl⟩

theorem ending_iff (w : Word n) (m : Fin n) :
    ending w (m.val+1) ↔ LastOccupied w m ∧ OneBlock w m := by
  unfold ending LastOccupied OneBlock joined
  rw [col_succ]
  constructor
  · rintro ⟨_,hne,hj,hz⟩
    refine ⟨⟨nonempty_iff_ne_empty.mpr hne,?_⟩,hj⟩
    intro c hc
    by_contra h
    have he := hz (c.val+1) (by omega)
    rw [col_succ] at he
    exact hc.ne_empty he
  · rintro ⟨⟨hne,hm⟩,hj⟩
    refine ⟨m.isLt,hne.ne_empty,hj,?_⟩
    intro i hi
    by_cases h : i ≤ n
    · let c : Fin n := ⟨i-1,by omega⟩
      have hci : c.val+1 = i := by dsimp [c];omega
      rw [← hci,col_succ]
      by_contra hn
      have := hm c (nonempty_iff_ne_empty.mpr hn)
      omega
    · exact col_out w i (by omega)

theorem links_iff (w : Word n) (m : Fin n) :
    Links w m ↔ ∀ i, i < m.val+1 → hits (col w i) (col w (i+1)) (part w i) := by
  constructor
  · intro h i hi
    cases i with
    | zero => simp [hits]
    | succ k =>
      let c : Fin n := ⟨k,by omega⟩
      change hits (col w (c.val+1)) (col w (c.val+2)) (part w (c.val+1))
      rw [col_succ,col_right]
      exact h c (by change k < m.val;omega)
  · intro h c hc
    have hh := h (c.val+1) (by omega)
    rw [col_succ,col_right] at hh
    exact hh

theorem safe_iff (w : Word n) (k : ℕ) (hk : k ≤ n) :
    cycleFree w k ↔ ∀ i, i < k → safe (col w i) (col w (i+1)) (part w i) := by
  induction k with
  | zero => simp [cycleFree]
  | succ k ih =>
    let c : Fin n := ⟨k,by omega⟩
    have h := (local_correct w c).2
    rw [← col_left,← col_succ w c] at h
    change cycleFree w (k+1) ↔ cycleFree w k ∧ safe (col w k) (col w (k+1)) (part w k) at h
    rw [h,ih (by omega)]
    constructor
    · rintro ⟨hp,hk⟩ i hi
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact hk
      · exact hp i hlt
    · exact fun hp ↦ ⟨fun i hi ↦ hp i (by omega),hp k (by omega)⟩

theorem deg_iff (w : Word n) :
    DegreeOK w ↔ ∀ i, i ≤ n → legal (col w (i-1)) (col w i) (col w (i+1)) := by
  constructor
  · intro h i hi
    cases i with
    | zero => simp [legal]
    | succ k =>
      let c : Fin n := ⟨k,by omega⟩
      change legal (col w c.val) (col w (c.val+1)) (col w (c.val+2))
      rw [col_left,col_succ,col_right]
      exact h c
  · intro h c
    have hc := h (c.val+1) c.isLt
    rw [Nat.add_sub_cancel,col_left,col_succ,col_right] at hc
    exact hc

theorem legal_less (l a b : Mask) (h : legal l a b) : legal l a ∅ := by
  intro r hr
  have hd := h r hr
  simp [horizontal] at hd ⊢
  omega

/-- Passing exactly the prefix through the last occupied column suffices.
Trailing real zeroes still count towards the length of the word. -/
theorem plan_iff (w : Word n) : plan w 0 ↔ Accepts w := by
  unfold Accepts
  rw [safe_iff w n le_rfl,deg_iff]
  constructor
  · rintro ⟨j,_,hj,hp⟩
    have hjn := hj.1
    have hj0 : 0 < j := by
      by_contra! he
      have h := hj.2.1
      rw [show j = 0 by omega,col_zero] at h
      contradiction
    let m : Fin n := ⟨j-1,by omega⟩
    have hm : m.val+1 = j := by dsimp [m];omega
    have he := (ending_iff w m).mp (by rwa [hm])
    refine ⟨⟨m,he.1,?_,he.2⟩,?_,?_⟩
    · rw [links_iff,hm]
      exact fun i hi ↦ (hp i (Nat.zero_le i) hi).2.2.1
    · intro i hi
      by_cases h : i < j
      · exact (hp i (Nat.zero_le i) h).2.2.2
      · rw [hj.2.2.2 (i+1) (by omega)]
        simp [safe,localEdges,avoids]
    · intro i hi
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hp i (Nat.zero_le i) h).1
      · have ht := (hp (i-1) (by omega) (by omega)).2.1
        rw [show i-1+1 = i by omega] at ht
        rw [hj.2.2.2 (i+1) (by omega)]
        exact ht
      · rw [hj.2.2.2 i h]
        simp [legal]
  · rintro ⟨⟨m,hm,hl,hj⟩,hs,hd⟩
    refine ⟨m.val+1,by omega,(ending_iff w m).mpr ⟨hm,hj⟩,?_⟩
    intro i _ hi
    have h := hd (i+1) (by omega)
    rw [Nat.add_sub_cancel] at h
    exact ⟨hd i (by omega),legal_less _ _ _ h,(links_iff w m).mp hl i hi,hs i (by omega)⟩

/-- All words, including all empty padding and singleton paths, with exact turn counts. -/
theorem machine_correct (w : Word n) (t : ℕ) :
    Run .start (List.ofFn w) t ↔ Accepts w ∧ charge w = t := by
  have h := run_plan w 0 (Nat.zero_le _) t
  rw [plan_iff,tally_charge] at h
  simpa [current,stub,suffix,eq_comm] using h

theorem board_correct (S : Board n) (t : ℕ) :
    Run .start (List.ofFn (columns n S)) t ↔ IsSnake S ∧ Turns S = t := by
  rw [machine_correct,accepts_iff,turns_columns]
  rfl

#print axioms machine_correct
#print axioms board_correct
#print axioms run_unique
