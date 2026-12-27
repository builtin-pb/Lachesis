import Kernels.SparseAttention.HangAllocStep

/-! # The allocation word and the corresponding cell rectangle -/

namespace Lachesis.SparseAttention.Progress
open Front Warp Flow Shield

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {s z : State} {r : Rec} {m p i : Nat} {u : Told} {v : Pick} {a n : Src Nat}

private theorem leads (h : Setup k d) :
    (env k d t).leads = decide (ln t = 0) := by
  unfold Env.leads
  rw [h.lanes t, show (List.finRange 32).find? (fun k => full.testBit k.val) = some 0 by decide,
    Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Option.some.injEq]
  exact ⟨fun e => (congrArg Fin.val e).symm,fun e => Fin.ext e.symm⟩

private theorem side (h : Setup k d) : (env k d t).side = 0 := by
  unfold Env.side
  rw [no_pair h]
  rfl

theorem release (h : Setup k d) (hp : s.pc = 124)
    (hv : Instr.step (env k d t) s u v .relinquish = some (r,z)) :
    r = Tree.meetRecord t s.meets 124 0 false (ArgOk 0 u.ins)
      (if ln t = 0 then [[.acc ⟨[.alloc t.1 1],.rmw .weak (.relinquish 0) none (u.own 2)⟩]]
        else []) true u := by
  have hs : At (fun _ => True) s 124 s.meets [] := ⟨hp,rfl,by simp [Knows],trivial⟩
  refine (Walk.meet_result (i := .relinquish) (after := some s) (v := v) (z := z) h hs rfl rfl ?_).1

  rw [← hv]
  simp only [Instr.step,alloc_eq h,side h,tcStep,leads h,Env.peerWait,no_pair h,
    Option.isSome_none,Bool.and_false,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some]
  by_cases e : ln t = 0 <;> simp [e]

theorem deallocate (h : Setup k d) (hp : s.pc = 2150)
    (hv : Instr.step (env k d t) s u v (.dealloc a n) = some (r,z))
    (arg : argOf (env k d t) s (.dealloc a n) = some (Nat.pair 512 0)) :
    r = Tree.meetRecord t s.meets 2150 (Nat.pair 512 0) false (ArgOk (Nat.pair 512 0) u.ins)
      (if ln t = 0 then
        [[.acc ⟨[.alloc t.1 1],.rmw .weak (.dealloc 0 0 16) none (u.own 2)⟩,
          .acc ⟨rectangle t.1 0 128 512,.rmw .weak (.dealloc 0 0 16) none (u.own 3)⟩]]
        else []) true u := by
  have hs : At (fun _ => True) s 2150 s.meets [] := ⟨hp,rfl,by simp [Knows],trivial⟩
  simp only [argOf,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at arg
  obtain ⟨addr,ha,size,hn,eq⟩ := arg
  have ep := congrArg Nat.unpair eq
  rw [Nat.unpair_pair,Nat.unpair_pair] at ep
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ep

  have allCells : (env k d t).span 0 128 512 = some (rectangle t.1 0 128 512) :=
    locate_span k d t.1 t.2 le_rfl (by decide)
  refine (Walk.meet_result (i := .dealloc a n) (after := some s) (v := v) (z := z) h hs rfl rfl ?_).1
  rw [← hv]
  simp only [Instr.step,alloc_eq h,side h,tcStep,leads h,Env.peerWait,no_pair h,
    Option.isSome_none,Bool.and_false,Bool.false_eq_true,↓reduceIte,ha,hn,
    show nUnits 512 = some 16 from rfl,show unitCols * 16 = 512 from rfl,
    show tmemLanes = 128 from rfl,allCells,Option.bind_eq_bind,Option.bind_some]
  by_cases e : ln t = 0 <;> simp [e]

def shaped (t : Thread k) (m pc arg : Nat) (u : Told) (st : List (Ev Loc)) : Rec :=
  ⟨Tree.met t m pc arg false u ++ [st],[]⟩

theorem visible {pc arg : Nat} {st : List (Ev Loc)} {r' : Rec}
    (eq : r' = Tree.meetRecord t m pc arg false (ArgOk arg u.ins)
      (if ln t = 0 then [st] else []) true u)
    (hr : r = r' ∨ r = r'.fail) (hit : Contact r) :
    ln t = 0 ∧ (r = shaped t m pc arg u st ∨ r = (shaped t m pc arg u st).fail) := by
  subst r'
  unfold Tree.meetRecord at hr
  split at hr
  · split at hr
    · exact ⟨by assumption,hr⟩
    · rcases hr with rfl|rfl <;> exfalso <;> rcases hit with h|h
      all_goals first | (apply h; constructor <;> simp [Tree.met,StepOut.fail]) | simp [Tree.met,StepOut.fail] at h
  · rcases hr with rfl|rfl <;> exfalso <;> rcases hit with h|h
    all_goals first | (apply h; constructor <;> simp [StepOut.fail]) | simp [StepOut.fail] at h

def releaseRecord (t : Thread k) (u : Told) : Rec :=
  shaped t 4 124 0 u [.acc ⟨[.alloc t.1 1],.rmw .weak (.relinquish 0) none (u.own 2)⟩]

def returnRecord (t : Thread k) (m : Nat) (u : Told) : Rec :=
  shaped t m 2150 (Nat.pair 512 0) u
    [.acc ⟨[.alloc t.1 1],.rmw .weak (.dealloc 0 0 16) none (u.own 2)⟩,
      .acc ⟨rectangle t.1 0 128 512,.rmw .weak (.dealloc 0 0 16) none (u.own 3)⟩]

def grantRecord (t : Thread k) (u : Told) (v : Pick) : Rec :=
  ⟨Tree.met t 2 118 (Nat.pair 512 (adr 229648)) false u ++
    Tree.allocTail t 2 u v (rectangle t.1 0 128 512),[]⟩

inductive Charge (H : History k d) (t : Thread k) : Rec → Prop
  | grant (w : wp t = 2) (u : Told) (v : Pick)
      (legal : (Cond.room 16).eval (u.own 2) = some true → (u.own 2).fits (v.num 0) 16) :
      Charge H t (grantRecord t u v)
  | release {r : Rec} (w : wp t = 2) (u : Told)
      (record : r = releaseRecord t u ∨ r = (releaseRecord t u).fail) : Charge H t r
  | free {r : Rec} (w : wp t = 3) (m : Nat) (last : m+1 = (H.agenda t).length) (u : Told)
      (record : r = returnRecord t m u ∨ r = (returnRecord t m u).fail) : Charge H t r

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.deallocate
