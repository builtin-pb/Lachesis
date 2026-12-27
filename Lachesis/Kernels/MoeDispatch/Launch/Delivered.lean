import Kernels.MoeDispatch.Launch.Vector
import Kernels.MoeDispatch.Launch.Records
import Kernels.MoeDispatch.Exchange.Record

/-! # An observed exit supplies all the local data events before it

This applies equally to completed calls and to earlier launches in a
partial history, where the return reader implies the producer exited.
-/

namespace Lachesis.Dispatch
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {i k r m a b n v x u : Nat} {d : Bool}
    (pa : P.Aligned) (ended : ∃ q k e, H.X.ev e = .own t q k .exit)
include pa ended

theorem History.Prefix.precedes_exit {rs : Actions} {z : Ev Location}
    (walk : P.toTrack.Walk 0 n (S.prog.env t).code.length k [] rs)
    (lt : i+1 < n)
    (line : i < P.cut → ownAt H.runs t i 0 b = some z) :
    ∃ e, H.X.ev e = .own t (t,i) 0 z := by
  obtain ⟨q,k,e,exit⟩ := ended
  obtain ⟨j,rfl,_⟩ := H.exit_pos exit
  have last := History.Prefix.exit_lower pa exit walk
  have before : i < j := by omega
  exact H.earlier exit (.inl before) (line (before.trans (pa.seen exit)))

theorem Expert.Plan.received_at (p : Expert.Plan P r m v d)
    (active : v < 8*m*widths.sum/16) (hb : b < 4) :
    ∃ e, H.X.ev e = .own t (t,entry t.1.val+10) 0
      (.acc ⟨heapBytes t.1.val r (At.payload C.capacity+16*v+4*b) 4,
        .read .weak .ret (p.received.own b)⟩) :=
  History.Prefix.precedes_exit pa ended p.walk (by rw [Expert.after,ite_eq_left active]; omega)
    (fun cut => History.Prefix.read4 cut (p.input active) hb)

theorem Expert.Plan.sent (p : Expert.Plan P r m v d) (hb : b < 4) :
    ∃ e, H.X.ev e = .own t (t,Expert.after (entry t.1.val) m v+5) 0
      (.acc ⟨heapBytes t.1.val (if d then r else 9)
        ((if d then At.contributions C.capacity+16*v else 16*v)+4*b) 4,
        .write .weak (p.y.get b % 2^32)⟩) :=
  History.Prefix.precedes_exit pa ended p.walk (by omega)
    (fun cut => History.Prefix.write4 cut p.output_write hb (by interval_cases b <;> rfl))

theorem Sanitize.Plan.sent (p : Sanitize.Plan P r m v) (live : v < 8*m)
    (unused : ¬ Sanitize.used v m p.count) (ha : a < 2) (hb : b < 4) :
    ∃ e, H.X.ev e = .own t (t,entry t.1.val+57+a) 0
      (.acc ⟨heapBytes t.1.val r (At.array C.capacity m 2+32*v+16*a+4*b) 4,
        .write .weak (2^32-1)⟩) :=
  History.Prefix.precedes_exit pa ended p.walk
    (by rw [Sanitize.last,ite_eq_left live,ite_eq_right unused]; omega)
    (fun cut => History.Prefix.write4 (z := 2^32-1) cut (p.padded live unused ha) hb
      (by interval_cases b <;> rfl))

theorem Stage.Plan.sent (p : Stage.Plan P r m x u d) (staged : d = false)
    (live : Stage.used x m p.count) (ha : a < if u < 128 then 4 else 3) (hb : b < 4) :
    ∃ e, H.X.ev e = .own t (t,Stage.readAt (Stage.after (entry t.1.val) x u) u a+2) 0
      (.acc ⟨heapBytes t.1.val r (At.contributions C.capacity+(x*rowBytes+16*u+4096*a)+4*b) 4,
        .write .weak ((p.vs a).get b % 2^32)⟩) := by
  refine History.Prefix.precedes_exit pa ended p.walk ?_
    (fun cut => History.Prefix.write4 cut (p.staged_write staged live ha) hb (by interval_cases b <;> rfl))
  simp only [Stage.last,staged,Bool.false_eq_true,ite_false,ite_eq_left live,Stage.readAt]
  split at ha <;> split <;> omega

end Lachesis.Dispatch
