import LachesisAMD.Decode

namespace Lachesis.AMD

def Coord.describe (c : Coord) : String :=
  s!"group {c.group}, thread {localId c.wave c.lane}"

/-- Concrete interpreter for small launches. Alignment plus a fixed access
size makes equality of start addresses sufficient to test for overlap.
Events are returned in issue order per lane. This enumeration is a tool,
separate from the universally quantified proofs in Proofs.lean. -/
def check (p : List Instr) (a : Launch) : Except String (Array (Coord × Write)) := do
  unless a.Valid do throw "invalid launch, alignment or address range"
  let mut owners : Std.HashMap Nat Coord := {}
  let mut events := #[]
  for g in [:a.groups] do
    for w in [:(a.threads + 31) / 32] do
      let some t := execute p a g w
        | throw s!"refused execution at group {g}, wave {w} (check registers and waits)"
      for i in List.finRange 32 do
        let c : Coord := ⟨g, w, i⟩
        for e in (t i).reverse do
          unless e.Fits a do
            throw s!"invalid store at byte {e.addr} by {c.describe}"
          if let some d := owners[e.addr]? then
            if c != d then
              throw s!"race at byte {e.addr} between {d.describe} and {c.describe}"
          owners := owners.insert e.addr c
          events := events.push (c, e)
  return events

end Lachesis.AMD
