import Bits
namespace P278.Bridge
open Band
def relBits (xs : List ℕ) : BR Geometry.Row :=
  fun r s => r == s || xs.any fun b => bits b r && bits b s
def localCheck (states : ℕ → BS) (g : Graph) (i m : ℕ) : Bool :=
  match stepB (states i) (bits m), (g.edges i).find? (fun e => e.mask == m) with
  | none, none => true
  | some (j,t), some e => equalS j (states e.dst) && t == e.turns
  | _,_ => false
def rowCheck (states : ℕ → BS) (g : Graph) (i : ℕ) : Bool :=
  finishB (states i) == g.terminal i &&
  (g.edges i).all (fun e => decide (e.mask < 64 ∧ e.dst < g.size) &&
    ((g.edges i).find? fun a => a.mask == e.mask) == some e) &&
  (List.range 64).all (localCheck states g i)
end P278.Bridge
