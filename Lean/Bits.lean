import Machine
import BandData
namespace P278.Bridge
open Geometry
abbrev Bits := Row → Bool
abbrev BR (α : Type) := α → α → Bool
def decode (a : Bits) : Mask := Finset.univ.filter fun r => a r
def unpack (p : BR Row) : Rel Row := fun r s => p r s
def bits (m : ℕ) : Bits := fun r => m.testBit r.val
def six : List Row := [0,1,2,3,4,5]
def zero : Bits := fun _ => false
def eqR : BR Row := fun i j => i == j
def isEmpty (a : Bits) := six.all fun r => !(a r)
def land (a b : Bits) : Bits := fun r => a r && b r
def vert (a : Bits) (r : Row) :=
  six.countP fun i => a i && (r.val+1 == i.val || i.val+1 == r.val)
def horiz (l b : Bits) (r : Row) := (l r).toNat + (b r).toNat
def legalB (l a b : Bits) :=
  six.all fun r => !(a r) || decide (vert a r + horiz l b r ≤ 2)
def cost (l a b : Bits) :=
  six.countP fun r => a r && vert a r == 1 && horiz l b r == 1
def joinedB (a : Bits) (p : BR Row) :=
  six.all fun r => !(a r) || six.all fun s => !(a s) || p r s
def hitB (a b : Bits) (p : BR Row) :=
  six.all fun r => !(a r) || six.any fun s => a s && p r s && b s
def openB (l a : Bits) (p : BR Row) :=
  six.all fun r => !(a r) || six.any fun s => a s && p r s && decide (vert a s + horiz l zero s < 2)
def mergeB (p : BR Site) (u v : Site) : BR Site :=
  fun x y => p x y || (p x u && p v y) || (p x v && p u y)
def scan (p : BR Site) : List (Site × Site) → BR Site
  | [] => p
  | e::es => scan (mergeB p e.1 e.2) es
def safeB (p : BR Site) : List (Site × Site) → Bool
  | [] => true
  | e::es => !(p e.1 e.2) && safeB (mergeB p e.1 e.2) es
def initB (p : BR Row) : BR Site := fun u v => u == v || (!u.1 && !v.1 && p u.2 v.2)
def links (a b : Bits) :=
  contacts.filter fun e => (if e.1.1 then b else a) e.1.2 && b e.2.2
def update (a b : Bits) (p : BR Row) : BR Row :=
  fun r s => scan (initB p) (links a b) (true,r) (true,s)
inductive BS where
 | start
 | done
 | live (a l : Bits) (p : BR Row)
def unpackS : BS → State
  | .start => .start
  | .done => .done
  | .live a l p => .live (decode a) (decode l) (unpack p)
def finishB : BS → Option ℕ
  | .start => none
  | .done => some 0
  | .live a l p => if joinedB a p then some (cost l a zero) else none
def advB (a l : Bits) (p : BR Row) (b : Bits) : Option (BS × ℕ) :=
  let q := update a b p
  if legalB l a b && legalB a b zero && hitB a b p && safeB (initB p) (links a b) then
    if openB a b q then some (.live b (land b a) q,cost l a b)
    else if joinedB b q then some (.done,cost l a b + cost a b zero)
    else none
  else none
def stepB : BS → Bits → Option (BS × ℕ)
  | .start, b => if isEmpty b then some (.start,0) else advB zero zero eqR b
  | .done, b => if isEmpty b then some (.done,0) else none
  | .live a l p, b => if isEmpty b then
      if joinedB a p then some (.done,cost l a zero) else none
    else advB a l p b
def equalS : BS → BS → Bool
  | .start,.start | .done,.done => true
  | .live a l p,.live c k q =>
    six.all fun r => (a r == c r) && (l r == k r) && six.all fun s => p r s == q r s
  | _,_ => false
end P278.Bridge
