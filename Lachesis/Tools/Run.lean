import Tools.Walk
import Proofs.Kit.Sample
import Lean.Data.Json

/-!
# `lake exe evtrun KERNEL.ptx LAUNCH.json`

Walks one cluster of a kernel's launch through the model's step rules (`Tools/Walk.lean`) and prints how it ended, each line that has no step, fails or is undefined, who waits for what, and the lines that no thread executed. It exits 0 where every thread came to its end with nothing wrong.

The launch, in JSON: `grid`, `block`, `cluster` (three numbers each), `dyn`, `arch`; `args`, a number (or its text, `0x…`) for each parameter; `allocs`, each with `base`, `size`, `init` (`null` for contents the host never wrote, else bytes in hex, repeated) and `at` (pairs of an offset and the bytes there); `maps`, each with `param` and `off`, its place, and `base`, `axes` (size, stride, box, step), `span`, `atom`, `pack`, `pad`, whose bits are put into the argument in the litmus launch's encoding (`mapBits`); `run`, the clusters to walk; and `grants`, how many others `try_cancel` hands out.

`--past N` goes on past `N` lines that fail, as `Fails` does; `--seconds S` ends the walk; `--entry NAME` picks one entry of several.
-/

open Lean Lachesis Lachesis.Front

def natOfText (s : String) : Nat :=
  if s.startsWith "0x" then (s.drop 2).foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0 else s.toNat!

def number (j : Json) : Except String Nat := (natOfText <$> j.getStr?) <|> j.getNat?

def bytesOf (s : String) : Array (Fin 256) :=
  let digit := fun (c : Char) => if c.isDigit then c.toNat - 48 else c.toNat - 87
  let cs := s.toList.toArray
  (Array.range (cs.size / 2)).map fun i => Fin.ofNat 256 (16 * digit cs[2 * i]! + digit cs[2 * i + 1]!)

def triple (j : Json) (k : String) : Except String (Nat × Nat × Nat) := do
  let [a, b, c] := (← (← j.getObjValAs? (Array Json) k).mapM number).toList | throw s!"{k}: three numbers"
  pure (a, b, c)

def allocOf (j : Json) : Except String Alloc := do
  let init := (j.getObjValAs? String "init").toOption.map bytesOf
  let patches ← ((j.getObjValAs? (Array (Nat × String)) "at").toOption.getD #[]).mapM fun (o, s) => pure (o, bytesOf s)
  let table : Std.HashMap Nat (Fin 256) := patches.foldl (fun m (o, bs) => bs.foldl (fun (m, o) b => (m.insert o b, o + 1)) (m, o) |>.1) {}
  pure { base := ← number (← j.getObjVal? "base"), size := ← number (← j.getObjVal? "size")
         init := fun b => (table.get? b).orElse fun _ => init.map fun bs => bs.getD (b % bs.size) 0 }

def launchOf (d : KDecoded) (j : Json) : Except String KLaunch := do
  let params := d.params
  let maps ← ((j.getObjValAs? (Array Json) "maps").toOption.getD #[]).mapM fun m => do
    let i ← m.getObjValAs? Nat "param"
    let off ← m.getObjValAs? Nat "off"
    let axes ← (← m.getObjValAs? (Array (Array Nat)) "axes").mapM fun
      | #[size, stride, box, step] => pure ({ size, stride, box, step } : Axis)
      | _ => throw "an axis has four numbers"
    let nat := fun k (n : Nat) => (m.getObjValAs? Nat k).toOption.getD n
    let some p := params[i]? | throw s!"no parameter {i}"
    pure (i, off, p, ({ base := ← number (← m.getObjVal? "base"), axes := axes.toList, span := nat "span" 16, atom := nat "atom" 16, pack := nat "pack" 1, pad := nat "pad" 0 } : Tmap))
  let args ← (← j.getObjValAs? (Array Json) "args").mapM number
  let args := maps.foldl (fun (as : Array Nat) (i, off, _, m) => as.modify i (· + 2 ^ (8 * off) * mapBits m)) args
  pure { grid := ← triple j "grid", block := ← triple j "block", cluster := ← triple j "cluster", dyn := ← j.getObjValAs? Nat "dyn"
         arch := ← j.getObjValAs? Nat "arch", args := args.toList, allocs := (← (← j.getObjValAs? (Array Json) "allocs").mapM allocOf).toList
         maps := maps.toList.map fun (_, off, p, m) => (paramGeneric + p.base + off, m)
         mapOf := mapOfBits, leader := fun _ _ _ => 0, policy := fun _ => false }

def main (args : List String) : IO UInt32 := do
  let rec opt (k : String) : List String → Option String
    | a :: b :: as => if a == k then some b else opt k (b :: as)
    | _ => none
  let kernel :: launch :: _ := args | IO.eprintln "evtrun KERNEL.ptx LAUNCH.json [--past N] [--seconds S] [--entry NAME]"; return 2
  let text ← IO.FS.readFile kernel
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile launch))
  let name := opt "--entry" args
  match decodeKernelText text name with
  | .error e => IO.println s!"UNREAD: {e}"; return 1
  | .ok d =>
    let ℓ ← IO.ofExcept (launchOf d j)
    let ps := d.params
    if ℓ.args.length != ps.length then IO.println s!"launch: {ℓ.args.length} arguments for {ps.length} parameters {ps.map fun p => (p.name, p.size)}"; return 2
    for (p, n) in ps.zip ℓ.args do if 256 ^ p.size ≤ n then IO.println s!"launch: an argument larger than {p.name}, {p.size} bytes"; return 2
    unless ℓ.checkAdmits d do
      IO.println s!"launch: not shown to be one a host can make (checkAdmits): target runs {decide (d.target.Runs ℓ.arch)}, launchable {decide (PTX.Launchable d.dirs d.peers ℓ.grid ℓ.block ℓ.cluster)}, .global variables {(d.V.vars.filter (·.space == .global)).map (·.name)}, maps well formed {ℓ.maps.map fun m => (decide m.2.Ok, (ℓ.allocLoc m.2.align m.2.base).isSome)}, shared ends at {((d.vars ℓ.dyn).vars.filter (·.space == .shared)).map fun v => v.base + v.size}"
    let run := (j.getObjValAs? (List Nat) "run").toOption.getD [0]
    let nat := fun k (n : Nat) => ((opt k args).bind (·.toNat?)).getD n
    let ok ← Walk.walk text ℓ name run ((j.getObjValAs? Nat "grants").toOption.getD 1) (nat "--past" 0) (nat "--seconds" 600)
    return if ok then 0 else 1
