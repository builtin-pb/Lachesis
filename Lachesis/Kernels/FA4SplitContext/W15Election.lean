import Kernels.FA4SplitContext.W15ElectionAligned

/-! # Ruling out a refused scheduler election

The predicate that consumes the reply cannot lead to a later scan.
A pair of offers for one ordinal therefore has the same site even on
a prefix whose input values have yet to be determined. -/
namespace Lachesis.FA4SplitContext.W15
open Front Flow AllReduce Uniform
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a}

theorem Uniform.no_refusal {t : S.Thread} {i m : Nat} {ins : Offers}
    (ht : t.1.val=1) (hw : t.2.2.val/32=15) (prior : Earlier H t.2.1.val (m+1))
    (hr : (H.runs t)[i]? = some (refused ((S.prog.env t).meet full m) ⟨728,0⟩ ins)) :
    False := by
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨s,z,_,step,_⟩ := Dispatch.issues_at run hr
  let e := S.prog.env t
  let r := refused (e.meet full m) ⟨728,0⟩ ins
  have meet : Warp.MeetR r (e.meet full m) ⟨728,0⟩ ins := ⟨0,0,rfl⟩
  have pc : s.pc=728 := (met H ht step meet).2.symm
  have hit : ownAt H.runs t i 0 0 = some (.meet (e.meet full m) ⟨728,0⟩ ins) := by
    rw [ownAt,hr]; rfl
  have same := prior ht rfl hw (Nat.lt_succ_self m) hit
  have ok : MeetOk s ins := by
    simp only [MeetOk,Offers.all,List.all_eq_true]
    intro j _
    cases h : ins j with
    | none => rfl
    | some w => simp [same j w h,pc]
  let op : Instr Reg := .elect 637 638 (.imm full)
  have line : e.code[s.pc]? = some (none,op) := by
    rw [pc]; exact (Tile.text H ht).code rfl
  have act := elected (s:=s) H ht 637 638
  have valid := Combine.Control.real step ((act.can rfl).valid line rfl)
  obtain ⟨u,d,h⟩ := took line rfl valid
  rw [act] at h
  simp only [meetStep,show (Instr.elect 637 638 (.imm full) : Instr Reg).mask = some (.imm full) from rfl,
    show s.val (S.prog.env t) (.imm full) = some full from rfl,Option.bind_eq_bind,
    Option.bind_some,guard,show full % 2^32 = full from rfl,
    show full.testBit (S.prog.env t).lane = true from Prepare.allLanes _,
    ↓reduceIte,Option.pure_def,List.append_nil,Bool.and_true,
    Option.some.injEq,Prod.mk.injEq] at h
  cases ready : MeetOk s u.ins
  · rw [ready] at h
    have eq : refused (e.meet full s.meets) ⟨s.pc,0⟩ u.ins = r := h.1
    simp only [refused,r,StepOut.mk.injEq,List.cons.injEq,Ev.meet.injEq] at eq
    have copy : u.ins = ins := by tauto
    rw [copy,ok] at ready
    contradiction
  rw [ready] at h
  have size := congrArg (fun r : Dispatch.Record => r.own[0]?.map List.length) h.1
  change some 2 = some 1 at size
  contradiction

theorem election (all : ∀ t, H.Present t) : Election H := by
  intro t ht hw i m ins hr _
  exact no_refusal ht hw (aligned all) hr

end Lachesis.FA4SplitContext.W15
#print axioms Lachesis.FA4SplitContext.W15.election
