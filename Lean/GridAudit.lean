import Machine

/-!
# Agreement with the induced simple graph on the selected cells alone

This audit removes the isolated ambient sites. Vertices of `selected S` are exactly
the cells of the specified finite set.
-/
namespace P278.Geometry

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

def selected (S : Board n) : SimpleGraph (↥(S : Set (Cell n))) :=
  (grid S).induce (S : Set (Cell n))

theorem selected_adj (S : Board n) (p q : ↥(S : Set (Cell n))) :
    (selected S).Adj p q ↔
    (p.val.1 = q.val.1 ∧ UnitStep p.val.2.val q.val.2.val) ∨
    (p.val.2 = q.val.2 ∧ UnitStep p.val.1.val q.val.1.val) := by
  have hp : p.val ∈ S := p.property
  have hq : q.val ∈ S := q.property
  rw [selected,induce_adj]
  simp only [grid,hp,hq,true_and]

theorem grid_degree (S : Board n) (p : Cell n) :
    (grid S).degree p = vdeg S p + hdeg S p := by
  let A := univ.filter fun r : Row ↦ (grid S).Adj p (p.1,r)
  let B := univ.filter fun j : Fin n ↦ (grid S).Adj p (j,p.2)
  let f := fun r : Row ↦ (p.1,r)
  let g := fun j : Fin n ↦ (j,p.2)
  have hf : Function.Injective f := fun _ _ h ↦ congrArg Prod.snd h
  have hg : Function.Injective g := fun _ _ h ↦ congrArg Prod.fst h
  have hn : (grid S).neighborFinset p = A.image f ∪ B.image g := by
    ext q
    rw [mem_neighborFinset,mem_union,mem_image,mem_image]
    constructor
    · intro h
      rcases h.2.2 with h' | h'
      · have he : f q.2 = q := Prod.ext h'.1 rfl
        exact .inl ⟨q.2,mem_filter.mpr ⟨mem_univ _,show (grid S).Adj p (f q.2) by rwa [he]⟩,he⟩
      · have he : g q.1 = q := Prod.ext rfl h'.1
        exact .inr ⟨q.1,mem_filter.mpr ⟨mem_univ _,show (grid S).Adj p (g q.1) by rwa [he]⟩,he⟩
    · rintro (⟨r,hr,rfl⟩ | ⟨c,hc,rfl⟩)
      · exact (mem_filter.mp hr).2
      · exact (mem_filter.mp hc).2
  have hd : Disjoint (A.image f) (B.image g) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
    obtain ⟨j,hj,h⟩ := mem_image.mp hq'
    have hs : (grid S).Adj p (f r) := (mem_filter.mp hr).2
    have he : (g j).2 = (f r).2 := congrArg Prod.snd h
    exact hs.ne (Prod.ext rfl he)
  rw [← card_neighborFinset_eq_degree,hn,card_union_of_disjoint hd,
    card_image_of_injective _ hf,card_image_of_injective _ hg]
  rfl

theorem selected_degree (S : Board n) (p : ↥(S : Set (Cell n))) :
    (selected S).degree p = vdeg S p.val + hdeg S p.val := by
  have hh : (grid S).neighborSet p.val ⊆ (S : Set (Cell n)) := fun _ h ↦ h.2.1
  rw [← grid_degree]
  unfold selected
  convert! degree_induce_of_neighborSet_subset hh using 1
  congr 1
  apply Subsingleton.elim

theorem restrict_walk {S : Board n} (G : SimpleGraph (Cell n)) (hG : G ≤ grid S)
    {H : SimpleGraph (↥(S : Set (Cell n)))}
    (hH : ∀ p q : ↥(S : Set (Cell n)), G.Adj p.val q.val → H.Adj p q)
    {p q : Cell n} (hp : p ∈ S) (hq : q ∈ S) (h : G.Reachable p q) :
    H.Reachable ⟨p,hp⟩ ⟨q,hq⟩ := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .rfl
  | @tail a b _ ha ih =>
    have hmem : a ∈ S := (hG ha).1
    exact (ih hmem).trans (hH ⟨a,hmem⟩ ⟨b,hq⟩ ha).reachable

theorem selected_reach (S : Board n) (p q : ↥(S : Set (Cell n))) :
    (selected S).Reachable p q ↔ (grid S).Reachable p.val q.val := by
  constructor
  · intro h
    exact h.map (show selected S →g grid S from ⟨Subtype.val,fun h ↦ h⟩)
  · exact restrict_walk _ le_rfl (fun _ _ h ↦ h) p.property q.property

theorem selected_acyclic (S : Board n) :
    (selected S).IsAcyclic ↔ (grid S).IsAcyclic := by
  refine ⟨?_,fun h ↦ h.induce _⟩
  intro h
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro p q hpq
  let x : ↥(S : Set (Cell n)) := ⟨p,hpq.1⟩
  let y : ↥(S : Set (Cell n)) := ⟨q,hpq.2.1⟩
  have hxy : (selected S).Adj x y := hpq
  have hb := isAcyclic_iff_forall_adj_isBridge.mp h hxy
  rw [isBridge_iff] at hb ⊢
  intro hreach
  apply hb
  refine restrict_walk ((grid S).deleteEdges {s(p,q)}) (deleteEdges_le _) ?_ hpq.1 hpq.2.1 hreach
  intro u v hadj
  rw [deleteEdges_adj] at hadj ⊢
  refine ⟨hadj.1,fun he ↦ hadj.2 ?_⟩
  rw [Set.mem_singleton_iff] at he ⊢
  exact congrArg (Sym2.map Subtype.val) he

theorem snake_iff_selected (S : Board n) :
    IsSnake S ↔ (selected S).IsTree ∧ ∀ p, (selected S).degree p ≤ 2 := by
  constructor
  · rintro ⟨⟨x,hx⟩,hc,ha,hd⟩
    let _ : Nonempty ↥(S : Set (Cell n)) := ⟨⟨x,hx⟩⟩
    have ht : (selected S).Connected := ⟨fun p q ↦ (selected_reach S p q).mpr (hc _ p.property _ q.property)⟩
    refine ⟨⟨ht,(selected_acyclic S).mpr ha⟩,?_⟩
    intro p
    rw [selected_degree]
    exact hd _ p.property
  · rintro ⟨ht,hd⟩
    obtain ⟨x⟩ := ht.connected.nonempty
    exact ⟨⟨x.val,x.property⟩,
      fun p hp q hq ↦ (selected_reach S ⟨p,hp⟩ ⟨q,hq⟩).mp (ht.connected _ _),
      (selected_acyclic S).mp ht.isAcyclic,
      fun p hp ↦ (selected_degree S ⟨p,hp⟩) ▸ hd ⟨p,hp⟩⟩

/-- Degree two, with a neighbour in the same column and one in the same row. -/
def Corner (S : Board n) (p : Cell n) : Prop :=
  (grid S).degree p = 2 ∧
  (∃ q, (grid S).Adj p q ∧ q.1 = p.1) ∧
  (∃ q, (grid S).Adj p q ∧ q.2 = p.2)

theorem corner_iff (S : Board n) (p : Cell n) :
    Corner S p ↔ vdeg S p = 1 ∧ hdeg S p = 1 := by
  have hv : (∃ q, (grid S).Adj p q ∧ q.1 = p.1) ↔ 0 < vdeg S p := by
    rw [vdeg,card_pos]
    constructor
    · rintro ⟨q,hq,he⟩
      refine ⟨q.2,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rwa [show (p.1,q.2) = q from Prod.ext he.symm rfl]
    · rintro ⟨i,hi⟩
      exact ⟨(p.1,i),(mem_filter.mp hi).2,rfl⟩
  have hh : (∃ q, (grid S).Adj p q ∧ q.2 = p.2) ↔ 0 < hdeg S p := by
    rw [hdeg,card_pos]
    constructor
    · rintro ⟨q,hq,he⟩
      refine ⟨q.1,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rwa [show (q.1,p.2) = q from Prod.ext rfl he.symm]
    · rintro ⟨i,hi⟩
      exact ⟨(i,p.2),(mem_filter.mp hi).2,rfl⟩
  rw [Corner,grid_degree,hv,hh]
  omega

theorem turns_corners (S : Board n) : Turns S = (S.filter (Corner S)).card := by
  unfold Turns
  exact congrArg Finset.card (filter_congr fun p _ ↦ (corner_iff S p).symm)

/-- The machine accepts exactly the induced trees of maximum degree at most two.
The empty set is excluded by the tree axiom; a singleton is allowed. -/
theorem machine_tree (S : Board n) (t : ℕ) :
    Run .start (List.ofFn (columns n S)) t ↔
      ((selected S).IsTree ∧ ∀ p, (selected S).degree p ≤ 2) ∧
      (S.filter (Corner S)).card = t := by
  rw [board_correct,snake_iff_selected,turns_corners]

theorem empty_rejected (n : ℕ) (t : ℕ) :
    ¬Run .start (List.ofFn (columns n ∅)) t := by simp [board_correct,IsSnake]

theorem singleton_board (p : Cell n) :
    IsSnake {p} ∧ Turns {p} = 0 := by
  have hg : grid ({p} : Board n) = ⊥ := by
    ext x y
    simp only [grid,mem_singleton,bot_adj,iff_false]
    rintro ⟨rfl,rfl,h⟩
    unfold UnitStep at h
    omega
  simp [IsSnake,hg,isAcyclic_bot,vdeg,hdeg,Turns]

#print axioms machine_tree
#print axioms singleton_board
#print axioms empty_rejected
end
end P278.Geometry
