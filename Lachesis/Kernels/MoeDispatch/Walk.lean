import Kernels.MoeDispatch.Sample

/-! Run with Lean, then feed the JSON line to evtrun with kernel.ptx.
Project rank 1 just after prepare, with the other seven senders' notifications.
The runner only needs words this CTA can read. -/
namespace Lachesis.Dispatch
open Lean

#eval show IO Unit from do
  let r := 1
  let (blocks, threads, dyn, args) := sample.geometry 0 r 1
  let hex := fun n => "0x" ++ String.ofList (Nat.toDigits 16 n)
  let octet := fun (n : Nat) => (String.ofList (Nat.toDigits 16 (256 + n % 256))).drop 1 |>.toString
  let allocs := (sample.allocations 0 r 1).zipIdx.map fun (a,i) =>
    let initial := if i < 8 then "00" else String.join ((List.range 32).map fun b =>
      octet (sample.data (sample.memory 0 r 1 i) b).val)
    let changes := if i = r then [(0,"01"), (40, String.ofList (List.replicate 128 'f'))] ++
      ((List.range 8).filter (· != r)).flatMap (fun q =>
        [(At.dispatch q, "01"), (At.received 0 q, "00020000")])
      else []
    Json.mkObj [("base",toJson a.base), ("size",toJson a.size), ("init",toJson initial), ("at",toJson changes)]
  IO.println (Json.mkObj [("arch",toJson Env.b300), ("grid",toJson [blocks,1,1]),
    ("block",toJson [threads,1,1]), ("cluster",toJson [1,1,1]), ("dyn",toJson dyn),
    ("args",toJson (args.map hex)), ("allocs",toJson allocs)]).compress

end Lachesis.Dispatch
