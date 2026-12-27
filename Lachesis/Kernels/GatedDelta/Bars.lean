import Kernels.GatedDelta.MeetSync

/-! # The five CTA barriers

Barrier 0 counts all 384 threads. The two product warps join
both compute groups at 1. The inverse step uses six turns of 2 per
pair. Both compute groups finish at 3. The state group uses 4. -/

namespace Lachesis.GatedDelta
open Front Flow

inductive Bar
  | start | alloc | inverse | finish | state
  deriving DecidableEq

def Bar.id : Bar → Fin 16
  | .start => 0 | .alloc => 1 | .inverse => 2 | .finish => 3 | .state => 4

def Bar.count : Bar → Nat
  | .start => 0 | .alloc => 320 | .finish => 256 | _ => 128

def Bar.size (x : Bar) : Nat := if x.count = 0 then 384 else x.count

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def Tree.bar (t : Thread k) (pc : Nat) (x : Bar) (q : Tree) : Tree :=
  .ask (meeting t pc x.id.val false (ArgOk x.id.val)
    (fun u _ => barEvs (.bar t.1 x.id) (x.count,none) 0 x.size 1 true (u.own 2) (u.own 3))
    (fun _ _ => true) (fun _ _ => True)) fun _ _ => q

theorem Walk.bar (h : Setup k d) {b : Regs} {n pc m : Nat} {q : Tree} {x : Bar}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .bar (.imm x.id.val) (.imm x.count) .sync))
    (cont : Walk (env k d t) n (pc+1) (m+1) b q) :
    Walk (env k d t) (n+1) pc m b (Tree.bar t pc x q) := by
  refine fixedMeet h hp hc rfl ?_ cont
  · intro s hs u v
    have hid : s.barId (env k d t) (.imm x.id.val) = some x.id := by cases x <;> rfl
    have hsz : (env k d t).ctaSize = 384 := by
      change 32 * ((k.nthreads + 31) / 32) = 384
      rw [h.nthreads]
    have hw : weight (env k d t) = 1 := by unfold weight; rw [h.peers t]; split <;> rfl
    have hc : (env k d t).barCount (x.count % 2 ^ 32) true = some x.size := by
      cases x <;> simp [Env.barCount, hsz, Bar.count, Bar.size]
    have hk : x.count % 2 ^ 32 = x.count := by cases x <;> rfl
    change ((s.barId (env k d t) (.imm x.id.val)).bind fun id => (some x.count).bind fun cnt =>
      ((env k d t).barCount (cnt % 2 ^ 32) true).bind fun c => _) = _
    rw [hid, Option.bind_some, Option.bind_some, hc, Option.bind_some, hw, hk]
    rfl

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.bar
