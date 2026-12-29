import Count
import BandSix
import Bits
import Model

/-! Six-row column encoding and its length and area laws. -/

namespace P278.Join
open Geometry Bridge
noncomputable section

/-- Value of a labelled input column as a subset of the six rows. -/
def rows (m : ℕ) : Mask := decode (bits m)

/-- A concrete left inverse for the injectivity check. -/
private def code (s : Mask) : ℕ :=
  (if 0 ∈ s then 1 else 0) + (if 1 ∈ s then 2 else 0) +
  (if 2 ∈ s then 4 else 0) + (if 3 ∈ s then 8 else 0) +
  (if 4 ∈ s then 16 else 0) + (if 5 ∈ s then 32 else 0)

private theorem roundtrip : ∀ m : Fin 64,
    code (rows m.val) = m.val ∧ Band.pop m.val = (rows m.val).card := by
  decide +kernel

/-- Every row subset occurs with precisely one six-bit label. -/
def labels : Fin 64 ≃ Mask := by
  refine Equiv.ofBijective (fun x ↦ rows x.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · intro i j h
    apply Fin.ext
    exact (roundtrip i).1.symm.trans ((congrArg code h).trans (roundtrip j).1)
  · rw [Fintype.card_finset, Fintype.card_fin, Fintype.card_fin]
    rfl

theorem pop_eq (m : ℕ) (hm : m < 64) : Band.pop m = (rows m).card :=
  (roundtrip ⟨m,hm⟩).2

/-- Encode an ordered list of actual columns without dropping leading or trailing zeroes. -/
def pack {n : ℕ} (w : Word n) : List ℕ := List.ofFn fun i ↦ (labels.symm (w i)).val

variable {n : ℕ}

@[simp] theorem pack_length (w : Word n) : (pack w).length = n := List.length_ofFn

theorem pack_range (w : Word n) : ∀ m ∈ pack w, m < 64 := by
  intro m hm
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
  exact (labels.symm (w i)).isLt

@[simp] theorem unpack_pack (w : Word n) : (pack w).map rows = List.ofFn w := by
  rw [pack, List.map_ofFn, List.ofFn_inj]
  funext i
  exact labels.apply_symm_apply (w i)

theorem pack_injective : Function.Injective (@pack n) := by
  intro u v huv
  apply List.ofFn_injective
  rw [← unpack_pack, ← unpack_pack, huv]

theorem pack_exists (w : List ℕ) (hw : w.length = n) (hr : ∀ m ∈ w, m < 64) :
    ∃ u : Word n, pack u = w := by
  subst n
  refine ⟨fun i ↦ rows (w.get i), ?_⟩
  have he : (fun i ↦ (labels.symm (rows (w.get i))).val) = w.get := by
    funext i
    let x : Fin 64 := ⟨w.get i, hr _ (List.get_mem _ _)⟩
    change (labels.symm (labels x)).val = x.val
    rw [Equiv.symm_apply_apply]
  rw [pack, he, List.ofFn_get]

@[simp] theorem pack_area (w : Word n) : Band.area (pack w) = Geometry.weight w := by
  rw [Band.area, pack, List.map_ofFn, List.sum_ofFn, Geometry.weight]
  apply Finset.sum_congr rfl
  intro i _
  let m := labels.symm (w i)
  exact (roundtrip m).2.trans (congrArg Finset.card (labels.apply_symm_apply (w i)))

private theorem row_range :
    (List.range Band.Six.core.size).all (fun i ↦
      (Band.Six.core.edges i).all fun e ↦ decide (e.mask < 64)) = true := by
  decide +kernel

/-- A successful run in the numbered useful transfer can read only genuine masks. -/
theorem run_range {i t : ℕ} {w : List ℕ} (r : Band.Run Band.Six.core i w t)
    (hi : i < Band.Six.core.size) : ∀ m ∈ w, m < 64 := by
  induction r with
  | stop => simp
  | step he _ ih =>
    have all := List.all_eq_true.mp row_range _ (List.mem_range.mpr hi)
    have one := of_decide_eq_true (List.all_eq_true.mp all _ he)
    have tail := ih (Band.Six.bounds.arc _ hi _ he).1
    simp only [List.mem_cons]
    rintro m (rfl | hm)
    · exact one
    · exact tail _ hm

#print axioms labels
#print axioms pack_exists
#print axioms pack_area
#print axioms run_range

end
end P278.Join
