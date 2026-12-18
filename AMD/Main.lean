import LachesisAMD.Check

open Lachesis.AMD

def main (args : List String) : IO UInt32 := do
  let [path, groups, threads, value, bytes, base] := args
    | IO.eprintln "usage: amdchk FILE.hex GROUPS THREADS VALUE BYTES BASE (decimal)"
      return 2
  let some [g, t, x, n, b] := [groups, threads, value, bytes, base].mapM String.toNat?
    | IO.eprintln "expected nonnegative decimal numbers"
      return 2
  if x ≥ 2^32 then
    IO.eprintln "value exceeds 32 bits"
    return 2
  let some p := decode (← IO.FS.readFile path)
    | IO.eprintln "invalid layout or unsupported gfx1201 encoding"
      return 2
  match check p ⟨g, t, BitVec.ofNat 32 x, b, n⟩ with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok events =>
    IO.println s!"ok {events.size} stores"
    for (c, e) in events do
      IO.println s!"{e.addr} {e.value.toNat} {c.group} {localId c.wave c.lane}"
    return 0
