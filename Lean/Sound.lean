import Bits
namespace P278.Bridge
open Geometry
@[simp] theorem mem_six (r : Row) : r ∈ six := by revert r; decide
@[simp] theorem mem_decode (a : Bits) (r : Row) : r ∈ decode a ↔ a r = true := by simp [decode]
@[simp] theorem dec_zero : decode zero = ∅ := by ext; simp [zero]
@[simp] theorem dec_land (a b : Bits) : decode (land a b) = decode a ∩ decode b := by
  ext; simp [land]
theorem popB (p : Bits) : six.countP p = (decode p).card := by
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup
    (List.Nodup.filter p (show six.Nodup by decide))]
  congr 1
  ext; simp
theorem vert_ok (a : Bits) (r : Row) : vert a r = vertical (decode a) r := by
  classical
  rw [vert,popB,vertical]
  congr 1
  ext; rw [Finset.mem_filter]; simp [UnitStep]
theorem horiz_ok (a b : Bits) (r : Row) :
    horiz a b r = horizontal (decode a) (decode b) r := by
  simp only [horiz,horizontal,mem_decode]
  cases a r <;> cases b r <;> rfl
theorem cost_ok (l a b : Bits) : cost l a b = tau (decode l) (decode a) (decode b) := by
  rw [cost,popB,tau]
  congr 1
  ext; simp [vert_ok,horiz_ok,and_assoc]
theorem empty_ok (a : Bits) : isEmpty a = true ↔ decode a = ∅ := by
  simp [isEmpty,Finset.eq_empty_iff_forall_notMem]
theorem legal_ok (l a b : Bits) :
    legalB l a b = true ↔ legal (decode l) (decode a) (decode b) := by
  simp [legalB,legal,vert_ok,horiz_ok,imp_iff_not_or]
theorem hit_ok (a b : Bits) (p : BR Row) :
    hitB a b p = true ↔ hits (decode a) (decode b) (unpack p) := by
  simp [hitB,hits,unpack,imp_iff_not_or,and_assoc]
theorem joined_ok (a : Bits) (p : BR Row) :
    joinedB a p = true ↔ joined (decode a) (unpack p) := by
  simp [joinedB,joined,unpack,imp_iff_not_or]
theorem open_ok (l a : Bits) (p : BR Row) :
    openB l a p = true ↔ openAll (decode l) (decode a) (unpack p) := by
  simp [openB,openAll,unpack,vert_ok,horiz_ok,imp_iff_not_or,and_assoc]

def toRel {α : Type} (p : BR α) : Rel α := fun u v => p u v
theorem to_merge (p : BR Site) (u v : Site) :
    toRel (mergeB p u v) = merge (toRel p) u v := by
  funext x y; simp [toRel,merge,mergeB,or_assoc]
theorem scan_ok (p : BR Site) (es : List (Site × Site)) :
    toRel (scan p es) = joinAll (toRel p) es ∧
    (safeB p es = true ↔ avoids (toRel p) es) := by
  induction es generalizing p with
  | nil => simp [scan,joinAll,safeB,avoids]
  | cons e es ih =>
    obtain ⟨h,k⟩ := ih (mergeB p e.1 e.2)
    rw [to_merge] at h k
    simp only [scan,joinAll,h,safeB,avoids,Bool.and_eq_true,k]
    simp [toRel]
theorem init_ok (p : BR Row) : toRel (initB p) = startRel (unpack p) := by
  funext u v; simp [toRel,initB,startRel,unpack,and_assoc]
theorem links_ok (a b : Bits) : links a b = localEdges (decode a) (decode b) := by
  unfold links localEdges
  congr 1
  funext e
  cases h : e.1.1 <;> simp
theorem update_ok (a b : Bits) (p : BR Row) :
    unpack (update a b p) = nextPart (decode a) (decode b) (unpack p) := by
  have h := (scan_ok (initB p) (links a b)).1
  rw [init_ok,links_ok] at h
  funext r s
  unfold nextPart
  rw [← h,← links_ok];rfl
theorem safe_ok (a b : Bits) (p : BR Row) :
    safeB (initB p) (links a b) = true ↔ safe (decode a) (decode b) (unpack p) := by
  rw [(scan_ok ..).2,init_ok,links_ok];rfl
def liftOut (p : BS × ℕ) := (unpackS p.1,p.2)
theorem adv_ok (a l : Bits) (p : BR Row) (b : Bits) :
    (advB a l p b).map liftOut = advance (decode a) (decode l) (unpack p) (decode b) := by
  classical
  simp only [advB,advance,Bool.and_eq_true,legal_ok,hit_ok,safe_ok,open_ok,joined_ok,
    cost_ok,dec_zero,update_ok, and_assoc]
  split
  · split
    · simp [liftOut,unpackS,update_ok]
    · split <;> rfl
  · rfl
theorem eqR_ok : unpack eqR = Eq := by funext r s; simp [unpack,eqR]
theorem step_ok (i : BS) (b : Bits) :
    (stepB i b).map liftOut = step (unpackS i) (decode b) := by
  classical
  cases i <;> simp only [stepB,step,unpackS,empty_ok,joined_ok,cost_ok,dec_zero]
  · split
    · rfl
    · rw [adv_ok,dec_zero,eqR_ok]
  · split <;> rfl
  · split
    · split <;> rfl
    · rw [adv_ok]
theorem finish_ok (i : BS) : finishB i = finish (unpackS i) := by
  classical
  cases i <;> simp only [finishB,unpackS,finish,joined_ok,cost_ok,dec_zero]
theorem equal_ok (i j : BS) (h : equalS i j = true) : i = j := by
  cases i <;> cases j <;> simp [equalS] at h ⊢
  exact ⟨funext fun r => (h r).1.1,funext fun r => (h r).1.2,
    funext fun r => funext fun s => (h r).2 s⟩
end P278.Bridge
