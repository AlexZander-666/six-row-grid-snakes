import Transfer
import Band
namespace Band
abbrev Item := List ℕ × ℕ
def push (e : Edge) (p : Item) : Item := (e.mask :: p.1, e.turns + p.2)
def words (g : Graph) : ℕ → ℕ → List Item
  | 0, i => match g.terminal i with
    | none => []
    | some t => [([],t)]
  | n+1, i => (g.edges i).flatMap fun e => (words g n e.dst).map (push e)
theorem mem_words (g : Graph) (n i : ℕ) (w : List ℕ) (t : ℕ) :
    (w,t) ∈ words g n i ↔ w.length = n ∧ Run g i w t := by
  induction n generalizing i w t with
  | zero =>
    rw [words]
    split <;> rename_i h
    · simp only [List.not_mem_nil, false_iff, not_and]
      intro he r
      obtain rfl := List.length_eq_zero_iff.mp he
      cases r with | stop ht => rw [h] at ht; contradiction
    · simp only [List.mem_singleton,Prod.mk.injEq,List.length_eq_zero_iff]
      constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨rfl,.stop h⟩
      · rintro ⟨rfl,r⟩; cases r with | stop ht => rw [h] at ht; exact ⟨rfl,(Option.some.inj ht).symm⟩
  | succ n ih =>
    rw [words,List.mem_flatMap]
    constructor
    · rintro ⟨e,h,he⟩
      obtain ⟨⟨u,k⟩,mem,hp⟩ := List.mem_map.mp he
      change (e.mask::u,e.turns+k) = _ at hp
      cases hp
      obtain ⟨hl,r⟩ := (ih ..).mp mem
      exact ⟨by simp [hl],.step h r⟩
    · rintro ⟨hl,r⟩
      cases r with
      | stop => simp at hl
      | @step i k u e h r =>
        exact ⟨e,h,List.mem_map.mpr ⟨(u,k),(ih ..).mpr ⟨by simpa using hl,r⟩,rfl⟩⟩
def Deterministic (g : Graph) : Prop := ∀ i, i < g.size →
  ((g.edges i).map Edge.mask).Nodup ∧ ∀ e ∈ g.edges i, e.dst < g.size

theorem words_unique {g : Graph} (h : Deterministic g) (n i : ℕ) (hi : i < g.size) :
    ((words g n i).map Prod.fst).Nodup := by
  induction n generalizing i with
  | zero => rw [words]; split <;> simp
  | succ n ih =>
    rw [words,List.map_flatMap,List.nodup_flatMap]
    constructor
    · intro e he
      have hd := ih _ ((h i hi).2 e he)
      change (((words g n e.dst).map (push e)).map Prod.fst).Nodup
      rw [List.map_map]
      have hne := hd.map (f := List.cons e.mask) (by intro a b ha; exact (List.cons.inj ha).2)
      rw [List.map_map] at hne
      exact hne
    · have hne := List.pairwise_map.mp (h i hi).1
      refine hne.imp ?_
      intro a b hab
      apply List.disjoint_iff_ne.mpr
      intro u hu v hv
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
      intro he
      exact hab (List.cons.inj he).1
def conv (e : Edge) : Strip.Edge := ⟨e.mask,e.dst,e.turns⟩
variable {R : Type} [CommRing R] (y : R)
def value (ws : List Item) := (ws.map fun p => y^p.2).sum
theorem pushed (ws : List Item) (e : Edge) :
    value y (ws.map (push e)) = y^e.turns * value y ws := by
  simp only [value,List.map_map,Function.comp_def,push,pow_add,List.sum_map_mul_left]
theorem walks_value (g : Graph) (n i : ℕ) :
    value y (words g n i) = Strip.walks y (fun j => (g.edges j).map conv) g.terminal n i := by
  induction n generalizing i with
  | zero => rw [words,Strip.walks]; split <;> rename_i h <;> simp [h,value,Strip.fee]
  | succ n ih =>
    rw [words,Strip.walks]
    induction g.edges i with
    | nil => simp [Strip.row,value]
    | cons a l hl =>
      rw [List.flatMap_cons,List.map_cons,Strip.row]
      have app (u v : List Item) : value y (u++v) = value y u + value y v := by simp [value]
      rw [app,pushed,ih,hl]
      rfl
end Band
