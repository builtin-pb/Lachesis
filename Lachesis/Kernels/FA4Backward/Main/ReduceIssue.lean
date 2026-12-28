import Kernels.FA4Backward.Main.ReduceSpill

/-! # Warp zero's bulk groups

One lane issues. All lanes of warp zero then commit, wait for all but
three source reads, and fence. The other warps skip the entire sequence.
The guarded section of the first strip already has the base address.
-/

namespace Lachesis.Backward.Main.Reduce
open Front Setup Script Lachesis.Flow Chunks

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i j pc d r : Nat} {f : List Act} {done : List Record → Prop}
  {log : List Record} {b : Regs} {p : Fragment}

def electedReg (j : Nat) := temp j + (if j = 0 then 10 else 8)
def pointer (j : Nat) := if j%4 = 0 then 2727 else 2734+j%4
def copyPC (j : Nat) := testPC j + (if j = 0 then 5 else 6)
def joinPC (j : Nat) := copyPC j + 4

structure Pump (j : Nat) : Prop where
  room : joinPC j < 3164
  bound : pointer j < 2846
  live : testReg j+1+(if j = 0 then 16 else 0) ≤ electedReg j
  choose : backward.line (testPC j) = (some (testReg j,true),.bra (joinPC j))
  elect : backward.line (testPC j+1) = (none,.elect (electedReg j) (electedReg j+1) (.imm full))
  invert : backward.line (testPC j+2) =
    (none,.alu (.not 1) (electedReg j+2) [.reg (electedReg j+1)])
  skip : backward.line (testPC j+3) =
    (some (electedReg j+2,true),.bra (copyPC j+1))
  commit : backward.line (copyPC j+1) = (none,.groupCommit true)
  read : backward.line (copyPC j+2) = (none,.asyncWait (.groupRead 3))
  proxy : backward.line (copyPC j+3) = (none,.fence (.proxy (.sp .shared)))

structure AddCopy (j : Nat) : Prop where
  next : testPC j+6 = copyPC j
  d : 2862 < electedReg j
  add : backward.line (testPC j+4) =
    (none,.alu (.add 64) (electedReg j+3) [.reg 2862,.imm (4096*j)])
  size : backward.line (testPC j+5) =
    (none,.alu .mov (electedReg j+4) [.imm 4096])
  copy : backward.line (testPC j+6) =
    (none,.cpReduce (.disp (electedReg j+3) 64 0) (.disp (pointer j) 32 0)
      (.reg (electedReg j+4)) Backward.add 4)

theorem pump (hj : j < 8) : Pump j := by
  interval_cases j <;>
    exact ⟨by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem addCopy (hj : j < 8) (pos : 0 < j) : AddCopy j := by
  interval_cases j <;> exact ⟨rfl,by decide,rfl,rfl,rfl⟩

def copy (D : Setup S) (t : S.Thread) (i j : Nat) : Act :=
  .cpReduce D t (source j) (dest D t i j) 1024

def issueActs (D : Setup S) (t : S.Thread) (i j : Nat) : List Act :=
  gate (warp t = 0) (picked D t (testPC j+1) [copy D t i j] ++
    [fixed commit,fixed (wait 3),fixed proxy])

def issueLog (D : Setup S) (t : S.Thread) (m i j : Nat) (u v : Told) (log : List Record) :=
  let l := sync t m (testPC j+1) 0 false u [] :: log
  let l' := if lane t = leader D t then bulk D t (source j) (dest D t i j) 1024 v :: l else l
  if warp t = 0 then proxy :: wait 3 :: commit :: l' else log

def afterIssue (t : S.Thread) (m : Nat) := if warp t = 0 then m+1 else m

theorem sharedPtr (D : Setup S) (t : S.Thread) (i : Nat) (p : Fragment) (hj : j < 8) :
    (carried D t i p j).lookup (pointer j) = some (base t+source j) ∧
    (carried D t i p j).lookup 2862 = some (rankBase D t i) := by
  interval_cases j <;> exact ⟨rfl,rfl⟩

theorem transfer (h : Active D t) (hi : i < work D t) (hj : j < 8)
    (cont : ∀ u, (script t done).Walk t (round 2) n (copyPC j+1) m (carried D t i p j) f
      (bulk D t (source j) (dest D t i j) 1024 u::log)) :
    (script t done).Walk t (round 2) (n+3) (testPC j+4) m (carried D t i p j)
      (copy D t i j::f) log := by
  have c := pump hj
  have live := (carried_live D t i p j).up c.live
  obtain ⟨lo,hi',fit,align⟩ := inside h hi hj
  obtain ⟨lim,al⟩ := src_ok j
  obtain ⟨ptr,addr⟩ := sharedPtr D t i p hj
  have src := ofInt_add (a:=base t+source j) (j:=0) (b:=base t+source j)
    (w:=32) (by omega) (h.shared_lt (by omega))
  have dst := ofInt_add (a:=dest D t i j) (j:=0) (b:=dest D t i j) (by omega) fit
  by_cases eq : j = 0
  · subst j
    refine Go.alu h.text rfl rfl rfl rfl rfl (w:=4096) rfl ?_
    refine h.cpReduce (x:=.accum .q) rfl rfl ?_ ?_ rfl lo hi' align lim al
      (by decide) (by decide) ?_
    · exact congrArg some dst
    · exact congrArg some src
    intro u
    exact Go.sel (live.drop (by decide : electedReg 0 ≤ 2866) 4096) ((cont u).mono (by omega))
  obtain ⟨next,d,add,size,copy⟩ := addCopy hj (by omega)
  have room : testPC j+6 < 3164 := by
    have := c.room
    unfold joinPC at this
    omega
  have at' : AluOp.apply (.add 64) [rankBase D t i,4096*j] = dest D t i j :=
    Nat.mod_eq_of_lt fit
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) add
    (ns:=[rankBase D t i,4096*j]) (by simp [vals,opd,addr]) rfl rfl at' ?_
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) size
    (ns:=[4096]) rfl rfl rfl (w:=4096) rfl ?_
  refine h.cpReduce (x:=.accum .q) (Nat.blt_eq.mpr room) copy ?_ ?_
    (by simp [opd]) lo hi' align lim al (by decide) (by decide) ?_
  · rw [opd,Post.lookup_low (by omega)]
    simp only [List.lookup_cons,beq_self_eq_true]
    exact congrArg some dst
  · have := c.bound
    rw [opd,Post.lookup_low (by omega),Post.lookup_low (by omega),ptr]
    exact congrArg some src
  intro u
  have go := cont u
  rw [← next] at go
  exact Go.sel (restore live (args:=[]) True.intro 2 rfl (by simp)) go

def selected (D : Setup S) (t : S.Thread) (m i j : Nat) (u v : Told) (log : List Record) :=
  let l := sync t m (testPC j+1) 0 false u [] :: log
  if lane t = leader D t then bulk D t (source j) (dest D t i j) 1024 v :: l else l

theorem choose (h : Active D t) (hi : i < work D t) (hj : j < 8)
    (cont : ∀ u v, (script t done).Walk t (round 2) n (copyPC j+1) (m+1) (carried D t i p j)
      f (selected D t m i j u v log)) :
    (script t done).Walk t (round 2) (n+6) (testPC j+1) m (carried D t i p j)
      (picked D t (testPC j+1) [copy D t i j]++f) log := by
  have c := pump hj
  have live := (carried_live D t i p j).up c.live
  have room : testPC j+3 < 3164 := by
    have := c.room
    unfold joinPC copyPC at this
    split at this <;> omega
  refine election h (Nat.blt_eq.mpr (by omega)) c.elect ?_
  intro u
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) c.invert
    (ns:=[ind (lane t = leader D t)]) (by simp [vals,opd]) rfl rfl ind_not ?_
  change (script t done).Walk t _ _ _ _ _ (gate (lane t = leader D t)
    [copy D t i j]++f) _
  by_cases ok : lane t = leader D t
  · rw [gate,ite_eq_left ok]
    refine Go.past h.text (Nat.blt_eq.mpr room) c.skip (w:=ind (¬lane t = leader D t))
      (by simp) (ind_zero (by simp [ok])) ?_
    refine Go.sel (elect_keep live (by omega) (by omega) (by omega)) ?_
    refine transfer h hi hj ?_
    intro v
    have end' := cont u v
    rw [selected,ite_eq_left ok] at end'
    exact end'
  rw [gate,ite_eq_right ok]
  refine Go.taken h.text (Nat.blt_eq.mpr room) c.skip (w:=ind (¬lane t = leader D t))
    (by simp) (by rw [ind_one ok]; decide) ?_
  have end' := cont u .all
  rw [selected,ite_eq_right ok] at end'
  exact Go.sel (elect_keep live (by omega) (by omega) (by omega)) (end'.mono (by omega))

theorem send (h : Active D t) (hi : i < work D t) (hj : j < 8)
    (cont : ∀ u v, (script t done).Walk t (round 2) n (joinPC j) (afterIssue t m)
      (carried D t i p j) f (issueLog D t m i j u v log)) :
    (script t done).Walk t (round 2) (n+10) (testPC j) m (carried D t i p j)
      (issueActs D t i j++f) log := by
  have c := pump hj
  have room := c.room
  unfold joinPC copyPC at room
  have lt : testPC j < 3164 := by split at room <;> omega
  have high : copyPC j+3 < 3164 := Nat.lt_trans (Nat.lt_succ_self _) c.room
  by_cases ok : warp t = 0
  · rw [issueActs,gate,ite_eq_left ok,List.append_assoc]
    refine Go.past h.text (Nat.blt_eq.mpr lt) c.choose (w:=ind (warp t ≠ 0))
      (by simp [carried]) (ind_zero (by simp [ok])) ?_
    refine choose h hi hj ?_
    intro u v
    refine h.groupCommit (Nat.blt_eq.mpr (by omega)) c.commit ?_
    refine h.groupRead (Nat.blt_eq.mpr (by omega)) c.read ?_
    refine plain h (Nat.blt_eq.mpr high) c.proxy ?_
    have end' := cont u v
    rw [issueLog,ite_eq_left ok,afterIssue,ite_eq_left ok] at end'
    exact end'
  rw [issueActs,gate,ite_eq_right ok]
  refine Go.taken h.text (Nat.blt_eq.mpr lt) c.choose (w:=ind (warp t ≠ 0))
    (by simp [carried]) (by simp [ok]) ?_
  have end' := cont .all .all
  rw [issueLog,ite_eq_right ok,afterIssue,ite_eq_right ok] at end'
  exact end'.mono (by omega)

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.send
