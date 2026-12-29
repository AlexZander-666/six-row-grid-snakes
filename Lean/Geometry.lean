import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Six-row induced paths

The first coordinate is the physical column, the second is the row.
Inactive sites are isolated in the ambient graph and never enter the support test.
-/
namespace P278.Geometry

open SimpleGraph Finset
open scoped Classical

noncomputable section

abbrev Row := Fin 6
abbrev Cell (n : ℕ) := Fin n × Row
abbrev Mask := Finset Row
abbrev Board (n : ℕ) := Finset (Cell n)
abbrev Word (n : ℕ) := Fin n → Mask

variable {n : ℕ}

/-- A coordinate-preserving bijection, with no quotient by symmetry. -/
def columns (n : ℕ) : Board n ≃ Word n where
  toFun S c := univ.filter fun r ↦ (c,r) ∈ S
  invFun w := univ.filter fun p ↦ p.2 ∈ w p.1
  left_inv S := by ext ⟨c,r⟩; simp
  right_inv w := by ext c r; simp

@[simp] theorem mem_column (S : Board n) (c : Fin n) (r : Row) :
    r ∈ columns n S c ↔ (c,r) ∈ S := by simp [columns]

theorem area_columns (S : Board n) : S.card = ∑ c, (columns n S c).card := by
  calc
    _ = ∑ p : Cell n, if p ∈ S then 1 else 0 := by simp
    _ = _ := by rw [Fintype.sum_prod_type]; simp [columns]

/-- The unit steps in a single axis. -/
def UnitStep (i j : ℕ) : Prop := i+1 = j ∨ j+1 = i

/-- Every selected pair sharing a side is adjacent. -/
def grid (S : Board n) : SimpleGraph (Cell n) where
  Adj p q := p ∈ S ∧ q ∈ S ∧
    ((p.1 = q.1 ∧ UnitStep p.2.val q.2.val) ∨ (p.2 = q.2 ∧ UnitStep p.1.val q.1.val))
  symm := by
    constructor
    rintro p q ⟨hp,hq,d⟩
    exact ⟨hq,hp,d.imp (fun h ↦ ⟨h.1.symm,h.2.elim Or.inr Or.inl⟩) (fun h ↦ ⟨h.1.symm,h.2.elim Or.inr Or.inl⟩)⟩
  loopless := by
    constructor
    rintro p ⟨_,_,h⟩
    unfold UnitStep at h
    omega

def vdeg (S : Board n) (p : Cell n) : ℕ :=
  (univ.filter fun r : Row ↦ (grid S).Adj p (p.1,r)).card

def hdeg (S : Board n) (p : Cell n) : ℕ :=
  (univ.filter fun c : Fin n ↦ (grid S).Adj p (c,p.2)).card

/-- Support nonempty, connected and acyclic, with maximum degree two. -/
def IsSnake (S : Board n) : Prop :=
  S.Nonempty ∧
  (∀ p ∈ S, ∀ q ∈ S, (grid S).Reachable p q) ∧
  (grid S).IsAcyclic ∧
  ∀ p ∈ S, vdeg S p + hdeg S p ≤ 2

def Turns (S : Board n) : ℕ :=
  (S.filter fun p ↦ vdeg S p = 1 ∧ hdeg S p = 1).card

/-- Both neighbours outside the rectangle are absent. -/
def left (w : Word n) (c : Fin n) : Mask :=
  univ.filter fun r ↦ ∃ j : Fin n, j.val+1 = c.val ∧ r ∈ w j

def right (w : Word n) (c : Fin n) : Mask :=
  univ.filter fun r ↦ ∃ j : Fin n, c.val+1 = j.val ∧ r ∈ w j

def vertical (a : Mask) (r : Row) : ℕ :=
  (a.filter fun i ↦ UnitStep r.val i.val).card

def horizontal (l b : Mask) (r : Row) : ℕ :=
  (if r ∈ l then 1 else 0) + (if r ∈ b then 1 else 0)

def tau (l a b : Mask) : ℕ :=
  (a.filter fun r ↦ vertical a r = 1 ∧ horizontal l b r = 1).card

theorem vertical_eq (S : Board n) (c : Fin n) (r : Row) (h : (c,r) ∈ S) :
    vdeg S (c,r) = vertical (columns n S c) r := by
  unfold vdeg vertical
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,mem_column]
  simp [grid,h,UnitStep]

theorem one_side {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (h : ∀ x y, p x → p y → x = y) :
    (univ.filter p).card = if ∃ x, p x then 1 else 0 := by
  split
  next hex =>
    obtain ⟨x,hx⟩ := hex
    have : univ.filter p = {x} := by
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun hy ↦ h y x hy hx, fun e ↦ e.symm ▸ hx⟩
    simp [this]
  next hn => simp [not_exists.mp hn]

theorem horizontal_eq (S : Board n) (c : Fin n) (r : Row) (h : (c,r) ∈ S) :
    hdeg S (c,r) = horizontal (left (columns n S) c) (right (columns n S) c) r := by
  let L := fun j : Fin n ↦ j.val+1 = c.val ∧ (j,r) ∈ S
  let R := fun j : Fin n ↦ c.val+1 = j.val ∧ (j,r) ∈ S
  have A : (univ.filter fun j : Fin n ↦ (grid S).Adj (c,r) (j,r)) =
      univ.filter L ∪ univ.filter R := by
    ext j
    simp [L,R,grid,h,UnitStep]
    tauto
  have B : Disjoint (univ.filter L) (univ.filter R) := by
    simp only [Finset.disjoint_left,mem_filter,mem_univ,true_and,L,R]
    intros
    omega
  change (univ.filter fun j : Fin n ↦ (grid S).Adj (c,r) (j,r)).card = _
  rw [A,card_union_of_disjoint B,one_side L,one_side R]
  · simp [horizontal,left,right,L,R]
    split_ifs <;> rfl
  · unfold R; intros; omega
  · unfold L; intros; omega

/-- Each physical column contributes exactly one charge, even at either boundary. -/
theorem turns_columns (S : Board n) :
    Turns S = ∑ c, tau (left (columns n S) c) (columns n S c) (right (columns n S) c) := by
  let T := S.filter fun p ↦ vdeg S p = 1 ∧ hdeg S p = 1
  change T.card = _
  rw [area_columns]
  apply Finset.sum_congr rfl
  intro c _
  unfold tau
  apply congrArg Finset.card
  ext r
  simp only [mem_filter,mem_column,T]
  by_cases h : (c,r) ∈ S
  · rw [vertical_eq S c r h,horizontal_eq S c r h]
  · simp [h]

theorem first_left (w : Word n) (c : Fin n) (h : c.val = 0) : left w c = ∅ := by
  ext r
  simp [left,h]

theorem last_right (w : Word n) (c : Fin n) (h : c.val+1 = n) : right w c = ∅ := by
  ext r
  simp [right,h]
  intros
  omega

theorem tau_single (a : Mask) : tau ∅ a ∅ = 0 := by simp [tau,horizontal]

theorem turns_width_one (S : Board 1) : Turns S = 0 := by
  rw [turns_columns]
  apply sum_eq_zero
  intro c _
  rw [first_left _ _ (by omega),last_right _ _ (by omega),tau_single]

/-- A single merging operation on the equivalence relation of the current components. -/
def merge {α : Type} (R : α → α → Prop) (u v x y : α) : Prop :=
  R x y ∨ (R x u ∧ R v y) ∨ (R x v ∧ R u y)

variable {α : Type}

/-- The two groups joined by one contact are precisely the two old classes. -/
theorem reach_merge (G : SimpleGraph α) (u v x y : α) (hne : u ≠ v) :
    (G ⊔ edge u v).Reachable x y ↔ merge G.Reachable u v x y := by
  have H : (G ⊔ edge u v).Adj u v :=
    Or.inr ((edge_adj u v u v).mpr ⟨.inl ⟨rfl,rfl⟩,hne⟩)
  have old : ∀ {a b}, G.Reachable a b → (G ⊔ edge u v).Reachable a b :=
    fun h ↦ h.mono le_sup_left
  constructor
  · rw [reachable_iff_reflTransGen]
    intro h
    induction h with
    | refl => exact .inl .rfl
    | @tail a b _ ha ih =>
      rcases (sup_adj ..).mp ha with ha | ha
      · rcases ih with h | ⟨l,r⟩ | ⟨l,r⟩
        · exact .inl (h.trans ha.reachable)
        · exact .inr (.inl ⟨l,r.trans ha.reachable⟩)
        · exact .inr (.inr ⟨l,r.trans ha.reachable⟩)
      · rcases ((edge_adj ..).mp ha).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rcases ih with h | ⟨l,r⟩ | ⟨l,r⟩
          · exact .inr (.inl ⟨h,.rfl⟩)
          · exact .inr (.inl ⟨l,.rfl⟩)
          · exact .inl l
        · rcases ih with h | ⟨l,r⟩ | ⟨l,r⟩
          · exact .inr (.inr ⟨h,.rfl⟩)
          · exact .inl l
          · exact .inr (.inr ⟨l,.rfl⟩)
  · rintro (h | ⟨l,r⟩ | ⟨l,r⟩)
    · exact old h
    · exact (old l).trans (H.reachable.trans (old r))
    · exact (old l).trans (H.reachable.symm.trans (old r))

/-- The cycle test has both directions, assuming a fresh induced edge. -/
theorem cycle_test (G : SimpleGraph α) (u v : α) (hne : u ≠ v) (h : ¬G.Adj u v) :
    (G ⊔ edge u v).IsAcyclic ↔ G.IsAcyclic ∧ ¬G.Reachable u v := by
  simp [isAcyclic_sup_fromEdgeSet_iff,hne,h]

abbrev Rel (α : Type) := α → α → Prop

/-- Adding all new edges. This graph is used only in the correctness proof. -/
def addAll (G : SimpleGraph α) : List (α × α) → SimpleGraph α
  | [] => G
  | e :: es => addAll (G ⊔ edge e.1 e.2) es

/-- Computation on the equivalence relation alone. -/
def joinAll (R : Rel α) : List (α × α) → Rel α
  | [] => R
  | e :: es => joinAll (merge R e.1 e.2) es

/-- Every new edge must meet two different current classes. -/
def avoids (R : Rel α) : List (α × α) → Prop
  | [] => True
  | e :: es => ¬R e.1 e.2 ∧ avoids (merge R e.1 e.2) es

def Agree (K : α → Prop) (R T : Rel α) : Prop :=
  ∀ x y, K x → K y → (R x y ↔ T x y)

/-- The same restricted relation computes both the new partition and the cycle flag. -/
theorem scan_correct (K : α → Prop) (es : List (α × α)) (G : SimpleGraph α) (R : Rel α)
    (hR : Agree K R G.Reachable)
    (hK : ∀ e ∈ es, K e.1 ∧ K e.2)
    (hf : ∀ e ∈ es, e.1 ≠ e.2 ∧ ¬G.Adj e.1 e.2)
    (hd : es.Nodup)
    (ho : ∀ e ∈ es, (e.2,e.1) ∉ es) :
    Agree K (joinAll R es) (addAll G es).Reachable ∧
    ((addAll G es).IsAcyclic ↔ G.IsAcyclic ∧ avoids R es) := by
  induction es generalizing G R with
  | nil => exact ⟨hR,by simp [addAll,avoids]⟩
  | cons e es ih =>
    obtain ⟨hk,hl⟩ := hK e (by simp)
    obtain ⟨he,hg⟩ := hf e (by simp)
    obtain ⟨hd,hd'⟩ := List.nodup_cons.mp hd
    have hr : Agree K (merge R e.1 e.2) (G ⊔ edge e.1 e.2).Reachable := by
      intro x y hx hy
      rw [reach_merge _ _ _ _ _ he]
      unfold merge
      rw [hR x y hx hy,hR x _ hx hk,hR _ y hl hy,hR x _ hx hl,hR _ y hk hy]
    have hnew : ∀ f ∈ es, f.1 ≠ f.2 ∧ ¬(G ⊔ edge e.1 e.2).Adj f.1 f.2 := by
      intro f h
      obtain ⟨h1,h2⟩ := hf f (List.mem_cons_of_mem _ h)
      refine ⟨h1,fun H ↦ ?_⟩
      rcases (sup_adj ..).mp H with H | H
      · exact h2 H
      rcases ((edge_adj ..).mp H).1 with ⟨a,b⟩ | ⟨a,b⟩
      · have : f = e := Prod.ext a b
        exact hd (this ▸ h)
      · have : f = (e.2,e.1) := Prod.ext a b
        exact ho e (by simp) (List.mem_cons_of_mem _ (this ▸ h))
    obtain ⟨r,t⟩ := ih _ _ hr (fun f h ↦ hK f (List.mem_cons_of_mem _ h)) hnew hd'
      (fun f h h' ↦ ho f (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ h'))
    refine ⟨r,?_⟩
    rw [addAll,t,cycle_test _ _ _ he hg,avoids,hR _ _ hk hl,and_assoc]

theorem addAll_adj (G : SimpleGraph α) (es : List (α × α)) (x y : α) :
    (addAll G es).Adj x y ↔ G.Adj x y ∨
      (((x,y) ∈ es ∨ (y,x) ∈ es) ∧ x ≠ y) := by
  induction es generalizing G with
  | nil => simp [addAll]
  | cons e es ih =>
    rw [addAll,ih,sup_adj,edge_adj]
    simp only [List.mem_cons,Prod.ext_iff]
    tauto

/-- Processed columns are numbered 0 through k−1. -/
def before (S : Board n) (k : ℕ) : SimpleGraph (Cell n) :=
  grid (S.filter fun p ↦ p.1.val < k)

theorem before_adj (S : Board n) (k : ℕ) (p q : Cell n) :
    (before S k).Adj p q ↔ (grid S).Adj p q ∧ p.1.val < k ∧ q.1.val < k := by
  simp only [before,grid,mem_filter]
  tauto

theorem before_mono (S : Board n) {i j : ℕ} (h : i ≤ j) : before S i ≤ before S j := by
  intro x y hxy
  obtain ⟨a,b,c⟩ := (before_adj ..).mp hxy
  exact (before_adj ..).mpr ⟨a,b.trans_le h,c.trans_le h⟩

theorem before_le (S : Board n) (k : ℕ) : before S k ≤ grid S :=
  fun _ _ h ↦ ((before_adj ..).mp h).1

theorem before_zero (S : Board n) : before S 0 = ⊥ := by
  ext x y
  simp [before_adj]

theorem before_all (S : Board n) : before S n = grid S := by
  ext x y
  simp [before_adj]

/-- Orient vertical edges downwards, horizontal edges to the right. -/
def Forward (p q : Cell n) : Prop :=
  (p.1 = q.1 ∧ p.2.val+1 = q.2.val) ∨ (p.2 = q.2 ∧ p.1.val+1 = q.1.val)

/-- An edge is handled exactly when reading its rightmost column. -/
def layer (w : Word n) (k : ℕ) : List (Cell n × Cell n) :=
  (univ.filter fun e : Cell n × Cell n ↦
    e.1.2 ∈ w e.1.1 ∧ e.2.2 ∈ w e.2.1 ∧ e.2.1.val = k ∧ Forward e.1 e.2).toList

theorem layer_mem (S : Board n) (k : ℕ) (p q : Cell n) :
    (p,q) ∈ layer (columns n S) k ↔
    p ∈ S ∧ q ∈ S ∧ q.1.val = k ∧ Forward p q := by
  simp only [layer,mem_toList,mem_filter,mem_univ,true_and,mem_column]

theorem forward_adj (S : Board n) (p q : Cell n) :
    (grid S).Adj p q ↔ p ∈ S ∧ q ∈ S ∧ (Forward p q ∨ Forward q p) := by
  simp only [grid,UnitStep,Forward]
  grind

theorem add_layer (S : Board n) (k : ℕ) :
    addAll (before S k) (layer (columns n S) k) = before S (k+1) := by
  ext p q
  rw [addAll_adj,before_adj,before_adj,layer_mem,layer_mem,forward_adj]
  unfold Forward
  grind

/-- Only the last old column and the incoming column are consulted. -/
def Window (k : ℕ) (p : Cell n) : Prop := p.1.val+1 = k ∨ p.1.val = k

def openWindow (k : ℕ) (P : Rel Row) (p q : Cell n) : Prop :=
  p = q ∨ (p.1.val+1 = k ∧ q.1.val+1 = k ∧ P p.2 q.2)

/-- Restricted partition. Sites not in the mask remain isolated. -/
def part (w : Word n) : ℕ → Rel Row
  | 0 => Eq
  | k+1 => fun r s ↦ ∃ c : Fin n, c.val = k ∧
      joinAll (openWindow k (part w k)) (layer w k) (c,r) (c,s)

def cycleFree (w : Word n) : ℕ → Prop
  | 0 => True
  | k+1 => cycleFree w k ∧ avoids (openWindow k (part w k)) (layer w k)

def Represents (S : Board n) (k : ℕ) (P : Rel Row) : Prop :=
  ∀ c : Fin n, c.val+1 = k → ∀ r s, P r s ↔ (before S k).Reachable (c,r) (c,s)

theorem reached_before (S : Board n) (k : ℕ) (p q : Cell n)
    (h : (before S k).Reachable p q) : p = q ∨ q.1.val < k := by
  rw [reachable_iff_reflTransGen] at h
  cases h with
  | refl => exact Or.inl rfl
  | tail _ h => exact Or.inr ((before_adj ..).mp h).2.2

theorem openWindow_correct (S : Board n) (k : ℕ) (P : Rel Row)
    (hp : Represents S k P) :
    Agree (Window k) (openWindow k P) (before S k).Reachable := by
  rintro ⟨c,r⟩ ⟨d,s⟩ hc hd
  change c.val+1 = k ∨ c.val = k at hc
  change d.val+1 = k ∨ d.val = k at hd
  constructor
  · rintro (h | ⟨h1,h2,h3⟩)
    · rw [h]
    · change c.val+1 = k at h1
      change d.val+1 = k at h2
      have h : d = c := by omega
      subst d
      exact (hp c h1 r s).mp h3
  · intro h
    rcases reached_before S k _ _ h with he | he
    · exact .inl he
    rcases reached_before S k _ _ h.symm with hf | hf
    · exact .inl hf.symm
    change d.val < k at he
    change c.val < k at hf
    have hcd : d = c := by omega
    subst d
    have hk : c.val+1 = k := by omega
    exact .inr ⟨hk,hk,(hp c hk r s).mpr h⟩

theorem layer_correct_any (S : Board n) (k : ℕ) (P : Rel Row) (hp : Represents S k P)
    (es : List (Cell n × Cell n)) (hd : es.Nodup)
    (hm : ∀ e, e ∈ es ↔ e ∈ layer (columns n S) k) :
    Agree (Window k) (joinAll (openWindow k P) es)
      (before S (k+1)).Reachable ∧
    ((before S (k+1)).IsAcyclic ↔ (before S k).IsAcyclic ∧
      avoids (openWindow k P) es) := by
  have ha : addAll (before S k) es = before S (k+1) := by
    rw [← add_layer]
    ext x y
    rw [addAll_adj,addAll_adj,hm,hm]
  rw [← ha]
  refine scan_correct _ _ _ _ (openWindow_correct S k P hp) ?_ ?_ ?_ ?_
  · rintro ⟨p,q⟩ h
    obtain ⟨_,_,hq,hf⟩ := (layer_mem ..).mp ((hm _).mp h)
    unfold Window
    dsimp
    unfold Forward at hf
    omega
  · rintro ⟨p,q⟩ h
    obtain ⟨_,_,hq,hf⟩ := (layer_mem ..).mp ((hm _).mp h)
    refine ⟨?_,fun h ↦ ?_⟩
    · change p ≠ q
      unfold Forward at hf
      grind
    · have := ((before_adj ..).mp h).2.2
      change q.1.val < k at this
      omega
  · exact hd
  · rintro ⟨p,q⟩ h h'
    have h1 := ((layer_mem ..).mp ((hm _).mp h)).2.2.2
    have h2 := ((layer_mem ..).mp ((hm _).mp h')).2.2.2
    unfold Forward at h1 h2
    grind

theorem layer_correct (S : Board n) (k : ℕ) (P : Rel Row) (hp : Represents S k P) :
    Agree (Window k) (joinAll (openWindow k P) (layer (columns n S) k))
      (before S (k+1)).Reachable ∧
    ((before S (k+1)).IsAcyclic ↔ (before S k).IsAcyclic ∧
      avoids (openWindow k P) (layer (columns n S) k)) := by
  exact layer_correct_any S k P hp _ (Finset.nodup_toList _) (fun _ ↦ Iff.rfl)

/-- Global invariant, with no assumption on the input word or any optimality cutoff. -/
theorem frontier_correct (S : Board n) (k : ℕ) :
    Represents S k (part (columns n S) k) ∧
    (cycleFree (columns n S) k ↔ (before S k).IsAcyclic) := by
  induction k with
  | zero =>
    refine ⟨fun c h ↦ ?_,?_⟩
    · omega
    · rw [before_zero]
      exact iff_of_true trivial isAcyclic_bot
  | succ k ih =>
    obtain ⟨ha,hf⟩ := layer_correct S k _ ih.1
    refine ⟨?_,by rw [cycleFree,hf,ih.2]⟩
    intro c h r s
    have hc : c.val = k := by omega
    have hh := ha (c,r) (c,s) (.inr hc) (.inr hc)
    rw [part,← hh]
    constructor
    · rintro ⟨d,hd,u⟩
      have he : d = c := by omega
      subst d
      exact u
    · exact fun u ↦ ⟨c,hc,u⟩

/-- Every old component must contact the next physical column before the last occupied one. -/
def Links (w : Word n) (m : Fin n) : Prop :=
  ∀ c : Fin n, c < m → ∀ r ∈ w c, ∃ s ∈ w c, part w (c.val+1) r s ∧ s ∈ right w c

def LastOccupied (w : Word n) (m : Fin n) : Prop :=
  (w m).Nonempty ∧ ∀ c : Fin n, (w c).Nonempty → c ≤ m

def OneBlock (w : Word n) (m : Fin n) : Prop :=
  ∀ r ∈ w m, ∀ s ∈ w m, part w (m.val+1) r s

def ConnectedWord (w : Word n) : Prop :=
  ∃ m, LastOccupied w m ∧ Links w m ∧ OneBlock w m

theorem last_unique (w : Word n) {c d : Fin n}
    (hc : LastOccupied w c) (hd : LastOccupied w d) : c = d :=
  le_antisymm (hd.2 c hc.1) (hc.2 d hd.1)

/-- Follow a walk to its first crossing of the cut, retaining a walk in the prefix. -/
theorem cross_cut (S : Board n) (k : ℕ) (p q : Cell n) (hp : p.1.val < k)
    (h : (grid S).Reachable p q) :
    (q.1.val < k ∧ (before S k).Reachable p q) ∨
    ∃ x y, (before S k).Reachable p x ∧ (grid S).Adj x y ∧
      x.1.val+1 = k ∧ y.1.val = k ∧ x.2 = y.2 := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .inl ⟨hp,.rfl⟩
  | @tail a b _ hab ih =>
    rcases ih with ⟨ha,hpa⟩ | hex
    · by_cases hb : b.1.val < k
      · exact .inl ⟨hb,hpa.trans ((before_adj ..).mpr ⟨hab,ha,hb⟩).reachable⟩
      · refine .inr ⟨a,b,hpa,hab,?_⟩
        have hor := ((forward_adj ..).mp hab).2.2
        unfold Forward at hor
        grind
    · exact .inr hex

theorem links_of_connected (S : Board n)
    (hc : ∀ p ∈ S, ∀ q ∈ S, (grid S).Reachable p q)
    (m : Fin n) (hm : (columns n S m).Nonempty) : Links (columns n S) m := by
  obtain ⟨t,ht⟩ := hm
  intro c hcm r hr
  have h := hc (c,r) ((mem_column ..).mp hr) (m,t) ((mem_column ..).mp ht)
  rcases cross_cut S (c.val+1) (c,r) (m,t) (Nat.lt_succ_self _) h with h | h
  · have : m.val < c.val+1 := h.1
    omega
  obtain ⟨⟨a,s⟩,⟨b,u⟩,hpath,hadj,hc',hb,hs⟩ := h
  change a.val+1 = c.val+1 at hc'
  change s = u at hs
  have he : a = c := by omega
  subst a u
  have ht' := (forward_adj ..).mp hadj
  refine ⟨s,(mem_column ..).mpr ht'.1,?_,?_⟩
  · exact ((frontier_correct S _).1 c rfl r s).mpr hpath
  · exact mem_filter.mpr ⟨mem_univ _,b,hb.symm,(mem_column ..).mpr ht'.2.1⟩

/-- Every selected prefix site reaches a member of the current frontier. -/
def Covered (S : Board n) (k : ℕ) : Prop :=
  ∀ p ∈ S, p.1.val < k → ∃ q ∈ S, q.1.val+1 = k ∧ (before S k).Reachable p q

theorem links_cover (S : Board n) (m : Fin n) (h : Links (columns n S) m)
    (k : ℕ) (hk : k ≤ m.val+1) : Covered S k := by
  induction k with
  | zero =>
    intro p _ hp
    omega
  | succ k ih =>
    intro p hp hpk
    by_cases h0 : p.1.val = k
    · exact ⟨p,hp,by omega,.rfl⟩
    obtain ⟨⟨c,r⟩,hr,hc,hpath⟩ := ih (by omega) p hp (by omega)
    change c.val+1 = k at hc
    obtain ⟨s,hs,hpart,hnext⟩ := h c (by omega) r ((mem_column ..).mpr hr)
    obtain ⟨j,hj,hjs⟩ := (mem_filter.mp hnext).2
    have hcs := (mem_column ..).mp hs
    have hjs' := (mem_column ..).mp hjs
    have hreach := ((frontier_correct S _).1 c rfl r s).mp hpart
    rw [hc] at hreach
    have hadj : (grid S).Adj (c,s) (j,s) := ⟨hcs,hjs',.inr ⟨rfl,.inl hj⟩⟩
    have ha : (before S (k+1)).Adj (c,s) (j,s) :=
      (before_adj ..).mpr ⟨hadj,by dsimp; omega,by dsimp; omega⟩
    exact ⟨(j,s),hjs',by dsimp; omega,
      ((hpath.trans hreach).mono (before_mono S (Nat.le_succ k))).trans ha.reachable⟩

theorem last_bounds (S : Board n) (m : Fin n) (h : LastOccupied (columns n S) m)
    (p : Cell n) (hp : p ∈ S) : p.1.val < m.val+1 := by
  have := h.2 p.1 ⟨p.2,(mem_column ..).mpr hp⟩
  omega

theorem connected_iff (S : Board n) :
    ConnectedWord (columns n S) ↔ S.Nonempty ∧
      ∀ p ∈ S, ∀ q ∈ S, (grid S).Reachable p q := by
  constructor
  · rintro ⟨m,hm,hl,hb⟩
    obtain ⟨t,ht⟩ := hm.1
    refine ⟨⟨(m,t),(mem_column ..).mp ht⟩,?_⟩
    intro p hp q hq
    have ha := links_cover S m hl (m.val+1) le_rfl
    obtain ⟨⟨c,r⟩,hr,hc,hp'⟩ := ha p hp (last_bounds S m hm p hp)
    obtain ⟨⟨d,s⟩,hs,hd,hq'⟩ := ha q hq (last_bounds S m hm q hq)
    change c.val+1 = m.val+1 at hc
    change d.val+1 = m.val+1 at hd
    have hcm : c = m := by omega
    have hdm : d = m := by omega
    subst c d
    have hpath := ((frontier_correct S _).1 m rfl r s).mp
      (hb r ((mem_column ..).mpr hr) s ((mem_column ..).mpr hs))
    exact ((hp'.trans hpath).trans hq'.symm).mono (before_le ..)
  · rintro ⟨hne,hc⟩
    obtain ⟨⟨m,t⟩,ht,hmax⟩ := Finset.exists_max_image S Prod.fst hne
    have hm : LastOccupied (columns n S) m := by
      refine ⟨⟨t,(mem_column ..).mpr ht⟩,?_⟩
      rintro c ⟨r,hr⟩
      exact hmax (c,r) ((mem_column ..).mp hr)
    refine ⟨m,hm,links_of_connected S hc m hm.1,?_⟩
    intro r hr s hs
    apply ((frontier_correct S _).1 m rfl r s).mpr
    have he : before S (m.val+1) = grid S := by
      unfold before
      rw [filter_true_of_mem (fun p hp ↦ last_bounds S m hm p hp)]
    rw [he]
    exact hc _ ((mem_column ..).mp hr) _ ((mem_column ..).mp hs)

def DegreeOK (w : Word n) : Prop :=
  ∀ c : Fin n, ∀ r ∈ w c, vertical (w c) r + horizontal (left w c) (right w c) r ≤ 2

def Accepts (w : Word n) : Prop :=
  ConnectedWord w ∧ cycleFree w n ∧ DegreeOK w

def weight (w : Word n) : ℕ := ∑ c, (w c).card

def charge (w : Word n) : ℕ := ∑ c, tau (left w c) (w c) (right w c)

theorem accepts_iff (S : Board n) : IsSnake S ↔ Accepts (columns n S) := by
  unfold Accepts IsSnake
  rw [connected_iff,(frontier_correct S n).2,before_all,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h c r hr
    have hm := (mem_column ..).mp hr
    rw [← vertical_eq _ _ _ hm,← horizontal_eq _ _ _ hm]
    exact h _ hm
  · rintro h ⟨c,r⟩ hr
    rw [vertical_eq _ _ _ hr,horizontal_eq _ _ _ hr]
    exact h _ _ ((mem_column ..).mpr hr)

/-- Arbitrary widths, no leading- or trailing-column normalization. -/
def snakeEquiv (n : ℕ) : {S : Board n // IsSnake S} ≃ {w : Word n // Accepts w} :=
  (columns n).subtypeEquiv accepts_iff

def Optimal (S : Board n) : Prop :=
  IsSnake S ∧ ∀ T : Board n, IsSnake T → T.card ≤ S.card

def Winning (w : Word n) : Prop :=
  Accepts w ∧ ∀ v : Word n, Accepts v → weight v ≤ weight w

theorem optimal_iff (S : Board n) : Optimal S ↔ Winning (columns n S) := by
  unfold Optimal Winning
  rw [accepts_iff]
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · intro h v hv
    obtain ⟨T,rfl⟩ := (columns n).surjective v
    have h' := h T ((accepts_iff _).mpr hv)
    rw [area_columns T,area_columns S] at h'
    exact h'
  · intro h T ht
    rw [area_columns T,area_columns S]
    exact h _ ((accepts_iff _).mp ht)

def optimalEquiv (n : ℕ) : {S : Board n // Optimal S} ≃ {w : Word n // Winning w} :=
  (columns n).subtypeEquiv optimal_iff

theorem optimal_preserves (S : {S : Board n // Optimal S}) :
    S.val.card = weight (optimalEquiv n S).val ∧
    Turns S.val = charge (optimalEquiv n S).val :=
  ⟨area_columns S.val,turns_columns S.val⟩

theorem optimal_sum {A : Type} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    (∑ S : {S : Board n // Optimal S}, f (Turns S.val)) =
      ∑ w : {w : Word n // Winning w}, f (charge w.val) := by
  rw [← Equiv.sum_comp (optimalEquiv n) (fun w ↦ f (charge w.val))]
  exact sum_congr rfl fun S _ ↦ congrArg f (optimal_preserves S).2


/-! ### A width-independent two-column computation -/

abbrev Site := Bool × Row

/-- False denotes the old frontier. All targets are new. -/
def contacts : List (Site × Site) :=
  [((true,0),(true,1)), ((true,1),(true,2)), ((true,2),(true,3)),
   ((true,3),(true,4)), ((true,4),(true,5)),
   ((false,0),(true,0)), ((false,1),(true,1)), ((false,2),(true,2)),
   ((false,3),(true,3)), ((false,4),(true,4)), ((false,5),(true,5))]

theorem contacts_nodup : contacts.Nodup := by decide

theorem contacts_iff : ∀ e : Site × Site, e ∈ contacts ↔
    e.2.1 = true ∧ ((e.1.1 = false ∧ e.1.2 = e.2.2) ∨
                     (e.1.1 = true ∧ e.1.2.val+1 = e.2.2.val)) := by
  decide +kernel

def localEdges (a b : Mask) : List (Site × Site) :=
  contacts.filter fun e ↦ decide (e.1.2 ∈ (if e.1.1 then b else a) ∧ e.2.2 ∈ b)

theorem mem_localEdges (a b : Mask) (e : Site × Site) : e ∈ localEdges a b ↔
    e.2.1 = true ∧ e.2.2 ∈ b ∧
    ((e.1.1 = false ∧ e.1.2 ∈ a ∧ e.1.2 = e.2.2) ∨
     (e.1.1 = true ∧ e.1.2 ∈ b ∧ e.1.2.val+1 = e.2.2.val)) := by
  rw [localEdges,List.mem_filter,contacts_iff,decide_eq_true_eq]
  cases he : e.1.1 <;> simp <;> tauto

def startRel (P : Rel Row) (p q : Site) : Prop :=
  p = q ∨ (p.1 = false ∧ q.1 = false ∧ P p.2 q.2)

def nextPart (a b : Mask) (P : Rel Row) (r s : Row) : Prop :=
  joinAll (startRel P) (localEdges a b) (true,r) (true,s)

def safe (a b : Mask) (P : Rel Row) : Prop :=
  avoids (startRel P) (localEdges a b)

def embed (c : Fin n) (p : Site) : Cell n :=
  (if p.1 then c else ⟨c.val-1,by omega⟩,p.2)

def valid (c : Fin n) (p : Site) : Prop := p.1 = true ∨ 0 < c.val

theorem embed_injective (c : Fin n) {p q : Site}
    (hp : valid c p) (hq : valid c q) (h : embed c p = embed c q) : p = q := by
  rcases p with ⟨b,r⟩
  rcases q with ⟨d,s⟩
  cases b <;> cases d <;> simp [embed,valid] at * <;> grind

theorem local_valid (w : Word n) (c : Fin n) (e : Site × Site)
    (h : e ∈ localEdges (left w c) (w c)) : valid c e.1 ∧ valid c e.2 := by
  rw [mem_localEdges] at h
  refine ⟨?_,.inl h.1⟩
  rcases h.2.2 with ⟨_,hl,_⟩ | ⟨hb,_⟩
  · obtain ⟨j,hj,_⟩ := (mem_filter.mp hl).2
    exact .inr (by omega)
  · exact .inl hb

def lifted (w : Word n) (c : Fin n) :=
  (localEdges (left w c) (w c)).map (Prod.map (embed c) (embed c))

theorem lifted_nodup (w : Word n) (c : Fin n) : (lifted w c).Nodup := by
  apply List.Nodup.map_on _ (contacts_nodup.filter _)
  intro e h f h' he
  have a := local_valid w c e h
  have b := local_valid w c f h'
  exact Prod.ext (embed_injective c a.1 b.1 (congrArg Prod.fst he))
    (embed_injective c a.2 b.2 (congrArg Prod.snd he))

theorem left_prev (w : Word n) (c d : Fin n) (h : d.val+1 = c.val) : left w c = w d := by
  ext r
  simp only [left,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,hr⟩
    have he : j = d := by omega
    exact he ▸ hr
  · exact fun hr ↦ ⟨d,h,hr⟩

theorem right_next (w : Word n) (c d : Fin n) (h : c.val+1 = d.val) : right w c = w d := by
  ext r
  simp only [right,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,hr⟩
    have he : j = d := by omega
    exact he ▸ hr
  · exact fun hr ↦ ⟨d,h,hr⟩

theorem lifted_mem (w : Word n) (c : Fin n) (e : Cell n × Cell n) :
    e ∈ lifted w c ↔ e ∈ layer w c.val := by
  rw [lifted,List.mem_map]
  constructor
  · rintro ⟨⟨⟨b,r⟩,⟨d,s⟩⟩,he,rfl⟩
    rw [mem_localEdges] at he
    dsimp at he
    obtain ⟨rfl,hs,h⟩ := he
    rcases h with ⟨rfl,hr,rfl⟩ | ⟨rfl,hr,hstep⟩
    · obtain ⟨j,hj,hjr⟩ := (mem_filter.mp hr).2
      have he : (⟨c.val-1,by omega⟩ : Fin n) = j := by apply Fin.ext; dsimp; omega
      simp only [layer,mem_toList,mem_filter,mem_univ,true_and]
      simp [embed,he,hjr,hs,Forward,hj]
    · simp only [layer,mem_toList,mem_filter,mem_univ,true_and]
      simp [embed,hr,hs,Forward,hstep]
  · rcases e with ⟨⟨d,r⟩,⟨f,s⟩⟩
    simp only [layer,mem_toList,mem_filter,mem_univ,true_and]
    unfold Forward
    rintro ⟨hr,hs,hf,h⟩
    have he : f = c := Fin.ext hf
    subst f
    rcases h with ⟨rfl,hv⟩ | ⟨rfl,hh⟩
    · exact ⟨((true,r),(true,s)),by simp [mem_localEdges,hr,hs,hv],by simp [embed]⟩
    · change d.val+1 = c.val at hh
      have hd : (⟨c.val-1,by omega⟩ : Fin n) = d := by apply Fin.ext; dsimp; omega
      exact ⟨((false,r),(true,r)),by simp [mem_localEdges,hr,hs,left_prev w c d hh],by simp [embed,hd]⟩

theorem transport_scan {β : Type} (f : α → β) (K : α → Prop)
    (es : List (α × α)) (R : Rel α) (T : Rel β)
    (h : Agree K R (fun p q ↦ T (f p) (f q))) (hk : ∀ e ∈ es, K e.1 ∧ K e.2) :
    Agree K (joinAll R es) (fun p q ↦ joinAll T (es.map (Prod.map f f)) (f p) (f q)) ∧
      (avoids R es ↔ avoids T (es.map (Prod.map f f))) := by
  induction es generalizing R T with
  | nil => exact ⟨h,Iff.rfl⟩
  | cons e es ih =>
    obtain ⟨hu,hv⟩ := hk e (by simp)
    have h' : Agree K (merge R e.1 e.2) (fun p q ↦ merge T (f e.1) (f e.2) (f p) (f q)) := by
      intro p q hp hq
      unfold merge
      rw [h _ _ hp hq,h _ _ hp hu,h _ _ hv hq,h _ _ hp hv,h _ _ hu hq]
    obtain ⟨a,b⟩ := ih _ _ h' (fun z hz ↦ hk z (List.mem_cons_of_mem _ hz))
    refine ⟨a,?_⟩
    simp only [List.map_cons,avoids,Prod.map,h _ _ hu hv,b]

theorem startRel_correct (c : Fin n) (P : Rel Row) :
    Agree (valid c) (startRel P) (fun p q ↦ openWindow c.val P (embed c p) (embed c q)) := by
  rintro ⟨b,r⟩ ⟨d,s⟩ hp hq
  cases b <;> cases d <;> simp [valid,startRel,openWindow,embed] at * <;> grind

theorem local_correct (w : Word n) (c : Fin n) :
    nextPart (left w c) (w c) (part w c.val) = part w (c.val+1) ∧
      (cycleFree w (c.val+1) ↔ cycleFree w c.val ∧ safe (left w c) (w c) (part w c.val)) := by
  obtain ⟨S,rfl⟩ := (columns n).surjective w
  let w := columns n S
  have h := (frontier_correct S c.val).1
  obtain ⟨hu,hv⟩ := layer_correct_any S c.val _ h (lifted w c) (lifted_nodup w c) (lifted_mem w c)
  obtain ⟨ha,hb⟩ := transport_scan (embed c) (valid c) _ _ _
    (startRel_correct c (part w c.val)) (local_valid w c)
  constructor
  · funext r s
    apply propext
    refine (ha (true,r) (true,s) (.inl rfl) (.inl rfl)).trans ?_
    exact (hu (c,r) (c,s) (.inr rfl) (.inr rfl)).trans
      (((frontier_correct S _).1 c rfl r s).symm)
  · rw [(frontier_correct S _).2,(frontier_correct S _).2,hv]
    exact and_congr_right fun _ ↦ hb.symm

#print axioms local_correct
#print axioms connected_iff
#print axioms optimal_sum
end
end P278.Geometry
