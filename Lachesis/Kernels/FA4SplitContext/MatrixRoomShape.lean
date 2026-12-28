import Kernels.FA4SplitContext.MatrixRoomLocation

/-! # Only the first operation after the warp agreement can request space -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Room
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {u : Told} {v : Pick} {x i j k m n d pc : Nat}
  {r : Record} {op : Instr Reg}
open Prepare

def ask (x d : Nat) (w : Val) : Ev Location :=
  .acc ⟨[word x],.rmw .weak (.alloc d 16) (some (.wait (.room 16))) w⟩

def Requests (x pc : Nat) (rest : List (List (Ev Location))) :=
  ∀ ⦃k j d w⦄, (rest[k]?).bind (·[j]?) = some (ask x d w) →
    pc = 1362 ∧ k = 0 ∧ j = 0 ∧ ∃ tail, rest = [ask x d w] :: tail

theorem Requests.fail {rest} (req : Requests x pc rest) : Requests x pc (rest ++ [[.fail]]) := by
  intro k j d w hit
  rcases lt_or_ge k rest.length with early|late
  · rw [List.getElem?_append_left early] at hit
    obtain ⟨a,b,c,tail,rfl⟩ := req hit
    exact ⟨a,b,c,_,rfl⟩
  rw [List.getElem?_append_right late] at hit
  obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp hit
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hs)
  cases List.mem_singleton.mp (List.mem_of_getElem? ha)

def sitePC (pc : Nat) := pc = 1362 ∨ pc = 2159 ∨ pc = 2162

inductive Kind (t : S.Thread) (x pc : Nat) (r : Record) : Prop where
  | clear (h : Clear x r)
  | grant {s : State} {arg : Nat} {u : Told} {rest : List (List (Ev Location))}
      (cta : x = t.2.1.val) (lead : (S.prog.env t).leads = true)
      (site : sitePC pc) (own : r.own = syncEvs (S.prog.env t) s full arg false u ++ rest)
      (unit : r.unit = []) (asks : Requests x pc rest)

theorem Kind.fail (h : Kind t x pc r) : Kind t x pc r.fail := by
  cases h with
  | clear q => exact .clear q.fail
  | @grant s arg told _ c l p o u a =>
    refine .grant (s:=s) (arg:=arg) (u:=told) c l p ?_ u a.fail
    rw [StepOut.fail,o,List.append_assoc]

theorem Kind.check {arg : Nat} {rest : List (List (Ev Location))}
    (mask : op.mask = some (.imm full)) (pc : sitePC s.pc)
    (step : meetStep (S.prog.env t) s op arg false u v rest (some s)
      (ArgOk arg u.ins) = some (r,z))
    (role : ((S.prog.env t).leads = true ∧ Requests t.2.1.val s.pc rest) ∨
      ∀ st ∈ rest, ∀ a, Ev.acc a ∈ st → word t.2.1.val ∉ a.fp) :
    Kind t t.2.1.val s.pc r := by
  simp only [meetStep,mask,show s.val (S.prog.env t) (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,show full % 2^32 = full from rfl,
    show full.testBit (S.prog.env t).lane = true from allLanes _,
    ↓reduceIte,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  rw [← step.1]
  cases good : MeetOk s u.ins && ArgOk arg u.ins
  · exact .clear (by simp [Clear,StepOut.fail,meetEv])
  rcases role with ⟨lead,asks⟩|clear
  · exact .grant rfl lead pc rfl rfl asks
  refine .clear ⟨?_,by simp⟩
  intro st hs b hb
  rcases List.mem_append.mp hs with early|late
  · simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at early
    rcases early with rfl|rfl <;> simp [meetEv] at hb <;> subst b <;> simp [word,History.meet]
  exact clear _ late _ hb

end Lachesis.FA4SplitContext.Tile.Matrix.Room
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Room.Kind.check
