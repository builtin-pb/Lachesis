import Kernels.GatedDelta.MeetStep

/-! # Warp memory ordering, Tensor Memory waits, and register budgets

Only the warp barrier uses release and acquire on the meeting itself.
Register redistribution contributes one update per warpgroup lane. -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded}

namespace Tree

def barWarp (t : Thread k) (pc : Nat) (q : Tree) : Tree :=
  .ask (meeting t pc 0 true (fun _ => true) (fun _ _ => []) (fun _ _ => true)
    (fun _ _ => True)) fun _ _ => q

def tcWait (t : Thread k) (pc : Nat) (flag : Bool) (q : Tree) : Tree :=
  .ask (meeting t pc 0 false (fun _ => true) (fun _ _ => [[.asyncWait (.tc flag)]])
    (fun _ _ => true) (fun _ _ => True)) fun _ _ => q

def regs (t : Thread k) (pc : Nat) (q : Tree) : Tree :=
  .ask (meeting t pc 0 false (fun _ => true)
    (fun u _ => [[.acc ⟨[.wg t.1 (wp t / 4)], .rmw .weak
      (.wg pc (32 * (wp t % 4) + ln t) (2^128 - 1)) none (u.own 2)⟩]])
    (fun _ _ => true) (fun _ _ => True)) fun _ _ => q

end Tree

namespace Walk
variable {t : Thread k} {pc m n : Nat} {b : Regs} {q : Tree}

theorem fixedMeet (h : Setup k d) {i : Instr Nat} {arg : Nat} {ord : Bool} {ok : Offers → Bool}
    {tail : Told → Pick → List (List (Ev Loc))}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,i))
    (hk : i.mask = some (.imm full))
    (step : ∀ s, At (fun _ => True) s pc m b → ∀ u v, Instr.step (env k d t) s u v i =
      meetStep (env k d t) s i arg ord u v (tail u v) (some s) (ok u.ins))
    (cont : Walk (env k d t) n (pc+1) (m+1) b q) :
    Walk (env k d t) (n+1) pc m b
      (.ask (Tree.meeting t pc arg ord ok tail (fun _ _ => true) (fun _ _ => True)) (fun _ _ => q)) := by
  refine meet h (after := fun s _ _ => some s) hp hc hk step (fun _ _ _ => rfl) ?_
  intro s _ _ z hs eq _
  obtain rfl := Option.some.inj eq
  exact ⟨_,hs,cont⟩

theorem barWarp (h : Setup k d) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.barWarp (.imm full))) (cont : Walk (env k d t) n (pc+1) (m+1) b q) :
    Walk (env k d t) (n+1) pc m b (Tree.barWarp t pc q) :=
  fixedMeet h hp hc rfl (fun _ _ _ _ => rfl) cont

theorem tcWait (h : Setup k d) {flag : Bool} (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.tcWait flag)) (cont : Walk (env k d t) n (pc+1) (m+1) b q) :
    Walk (env k d t) (n+1) pc m b (Tree.tcWait t pc flag q) :=
  fixedMeet h hp hc rfl (fun _ _ _ _ => rfl) cont

theorem regs (h : Setup k d) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.setmaxnreg)) (cont : Walk (env k d t) n (pc+1) (m+1) b q) :
    Walk (env k d t) (n+1) pc m b (Tree.regs t pc q) := by
  have mask : (env k d t).wgLanes = 2^128 - 1 := by
    change (((List.range 128).filter fun j => t.2.val / 128 * 128 + j < k.nthreads).map (2 ^ ·)).sum = _
    rw [List.filter_eq_self.2 fun i hi => ?_]
    · decide +kernel
    · have := h.tid t
      have := h.nthreads
      rw [List.mem_range] at hi
      rw [decide_eq_true_eq]
      omega
  have word : (env k d t).wg = some (.wg t.1 (wp t / 4)) := by
    change some (Loc.wg t.1 (t.2.val / wgThreads)) = _
    rw [show t.2.val / wgThreads = t.2.val / 32 / 4 by rw [Nat.div_div_eq_div_mul]]
  have lane : (env k d t).tid % wgThreads = 32 * (wp t % 4) + ln t := by
    change t.2.val % 128 = 32 * (t.2.val / 32 % 4) + t.2.val % 32
    omega
  refine fixedMeet h hp hc rfl ?_ cont
  intro s hs u v
  simp only [Instr.step,word,lane,mask,hs.pc,Option.bind_eq_bind,Option.bind_some]

end Walk
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.regs
