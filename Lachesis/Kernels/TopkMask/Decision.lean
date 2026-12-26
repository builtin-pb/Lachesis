import Kernels.TopkMask.Reset
import Kernels.TopkMask.RangeShared
import Kernels.TopkMask.RangeRows

/-! # The reset flag in shared memory

The branch at K930 is followed even on an arbitrary reply. Its
uniformity will follow later, from the word that crossed the barrier.
The new acquire fence is part of the leader's path to that barrier. -/

namespace Lachesis.TopkMask.Reset
open Front Flow

variable {S : Launches} {t : S.Thread} {state m phase : Nat} {bad : Record → Prop}

def flag (t : S.Thread) : List (Option Nat × Loc) :=
  (List.range 4).map fun b => (some t.1.val, .byte flagName (some (t.2.1.val, none)) b)

def check (t : S.Thread) : Route :=
  Bar.sync (S.prog.env t) Site.flag <| Script.ask 770 fun m v p =>
    let x := (v.own 0).loaded 4 (p.num 0)
    (Action.reads [flag t] v, m,
      if AluOp.apply (.setp .eq 32 true) [x,0] = 0 then clear t else leave)

theorem flag_place (H : History S) (hc : Call state t.1.val S.launches[t.1]) :
    (S.prog.env t).elems (.sp .shared) 4 1 1024 = some [flag t] := by
  rw [Env.elems_one]
  have h : (S.prog.env t).bytes (.sp .shared) 4 4 1024 = some (flag t) :=
    hc.flag_word (H.program t.1) t.2
  rw [h]; rfl

theorem check_go (H : History S) (hc : Call state t.1.val S.launches[t.1]) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) 21 Site.flag m
      [(16,t.2.2.val), (18,groupBase t state), (19,groupBase t state)] (check t) := by
  have h := H.ofText t
  refine Bar.go (pc := Site.flag) H rfl rfl ?_
  refine Action.load (pc := 770) (addr := 1024) h rfl rfl rfl (flag_place H hc) ?_
  intro v p
  let x := (v.own 0).loaded 4 (p.num 0)
  let eq0 := AluOp.apply (.setp .eq 32 true) [x,0]
  refine ⟨some 770, if eq0 = 0 then clear t else leave, Script.asked v p rfl, ?_⟩
  refine Go.alu (pc := 771) (ns := [x,0]) (w := eq0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.bra (pc := 772) (w := eq0) h rfl rfl rfl ?_ ?_
  · intro ne
    rw [ite_eq_right ne]
    exact Bar.exit h
  · intro yes
    rw [ite_eq_left yes]
    exact Go.sel (by exact ⟨rfl, rfl, rfl, trivial⟩) (clear_go H hc)

def announce (t : S.Thread) (target : Nat) : Route :=
  Script.put 761 ⟨[[.fence (.thread .acqRel .gpu)]], []⟩ <|
    Script.ask 763 fun m v p =>
      let old := (v.own 0).loaded 4 (p.num 0)
      let eq := AluOp.apply (.setp .eq 32 true) [AluOp.apply (.add 32) [old,1], target]
      let write := Action.writes .weak [flag t] [AluOp.apply .selp [1,0,eq]]
      (Action.add (stateWord t 3080) 1 (v.own 0) true, m, Script.put 767 write
        (Script.put 768 ⟨[[.fence (.thread .acquire .gpu)]], []⟩ (check t)))

def finish (t : S.Thread) (phase : Nat) : Route :=
  Bar.sync (S.prog.env t) Site.last
    (if t.2.2.val = 0 then announce t (3 * (phase+1)) else check t)

theorem finish_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (hs : phase ≤ 105) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) 34 Site.last m (resetRegs t state phase) (finish t phase) := by
  have h := H.ofText t
  have hu := lt_of_lt_of_eq t.2.2.isLt hc.nthreads
  refine Bar.go (pc := Site.last) H rfl rfl ?_
  refine Go.alu (pc := 757) (ns := [t.2.2.val,0]) h rfl rfl rfl rfl rfl (nonzero hu) ?_
  refine Go.bra (pc := 758) (w := ind (t.2.2.val ≠ 0)) h rfl rfl rfl ?_ ?_
  · intro hw
    have ne : t.2.2.val ≠ 0 := fun eq => hw (ind_zero (not_not.mpr eq))
    rw [ite_eq_right ne]
    exact Go.sel (by exact ⟨rfl, rfl, rfl, trivial⟩) ((check_go H hc).mono (by decide))
  · intro hw
    have hz : t.2.2.val = 0 := by
      by_contra ne
      rw [ind_one ne] at hw
      contradiction
    rw [ite_eq_left hz]
    let target := 3 * (phase + 1)
    have times : AluOp.apply (.mulLo 32) [phase+1,3] = target := by
      rw [a_mul, Nat.mod_eq_of_lt (by omega)]
      exact Nat.mul_comm ..
    obtain ⟨bnd, mem⟩ := H.state_at hc (o := 3080) (by decide) rfl
    have lt : groupBase t state + 3080 < 2^64 := by omega
    refine Go.alu (pc := 759) (ns := [phase+1,3]) h rfl rfl rfl rfl rfl times ?_
    refine Go.alu (pc := 760) (ns := [groupBase t state,3080]) h rfl rfl rfl rfl rfl
      ((a_add ..).trans (Nat.mod_eq_of_lt lt)) ?_
    refine Action.fence (pc := 761) (tag := some 761) h rfl rfl Script.puts ?_
    refine Go.alu (pc := 762) (ns := [1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
    refine Action.atom (pc := 763) (v := 1) h rfl rfl ?_ rfl mem ?_
    · change some (ofInt 64 (((groupBase t state + 3080 : Nat) : Int) + 0)) = _
      rw [Int.add_zero, ofInt_nat lt]
    intro v p
    let old := v.loaded 4 p
    let inc := AluOp.apply (.add 32) [old,1]
    let eq := AluOp.apply (.setp .eq 32 true) [inc,target]
    let val := AluOp.apply .selp [1,0,eq]
    refine ⟨some 763, Script.put 767 (Action.writes .weak [flag t] [val])
      (Script.put 768 ⟨[[.fence (.thread .acquire .gpu)]], []⟩ (check t)),
      Script.asked { Told.all with own := fun _ => v } { Pick.all with num := fun _ => p } rfl, ?_⟩
    refine Go.alu (pc := 764) (ns := [old,1]) (w := inc) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 765) (ns := [inc,target]) (w := eq) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 766) (ns := [1,0,eq]) (w := val) h rfl rfl rfl rfl rfl rfl ?_
    refine Action.store (pc := 767) (tag := some 767) (vs := [val])
      h rfl rfl rfl rfl (flag_place H hc) Script.puts ?_
    refine Action.fence (pc := 768) (tag := some 768) h rfl rfl Script.puts ?_
    exact Go.sel (by exact ⟨rfl, rfl, rfl, trivial⟩) (check_go H hc)

end Lachesis.TopkMask.Reset
#print axioms Lachesis.TopkMask.Reset.finish_go
