import Kernels.SparseAttention.HangUncharged
import Kernels.SparseAttention.Execution
import Kernels.SparseAttention.Performed

/-! # The only synchronous touches of Tensor Memory

All ordinary load, store and barrier windows exclude Tensor Memory.
A transfer or matrix operation that can reach a cell does so through
its units. Thus a thread accessing a cell is at an allocator line. -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow Shield

namespace Grant

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}
    {i : Instr Reg} {u : Told} {v : Pick}

private def Separate (r : Rec) : Prop :=
  ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ c x y, Loc.cell c x y ∉ a.fp

private theorem Separate.nil : Separate ⟨[],[]⟩ := by simp [Separate]

private theorem Separate.fail (h : Separate r) : Separate r.fail := by
  intro st hs a ha
  rcases List.mem_append.mp (show st ∈ r.own ++ [[.fail]] from hs) with g|g
  · exact h st g a ha
  obtain rfl := List.mem_singleton.mp g
  simp at ha

private def regular : Instr Reg → Bool
  | .ld _ (.sp .tmem) .. | .st _ (.sp .tmem) ..
  | .arrive _ (.sp .tmem) .. | .mbTx _ _ (.sp .tmem) .. => false
  | _ => true

private noncomputable def chunk (a : Nat) : Bool :=
  (List.range 1000).all fun i => !Nat.blt (a+i) 3212 || regular (line (a+i)).2

private theorem lines {p : Nat} (hp : p < 3212) : regular (line p).2 = true := by
  have key (a : Nat) (check : chunk a = true) (lo : a ≤ p) (hi : p < a+1000) :
      regular (line p).2 = true := by
    have hit := List.all_eq_true.mp check (p-a) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le lo,Nat.blt_eq.mpr hp] at hit
    exact hit
  rcases show p < 1000 ∨ (1000 ≤ p ∧ p < 2000) ∨
      (2000 ≤ p ∧ p < 3000) ∨ 3000 ≤ p by omega with h|h|h|h
  exacts [key 0 (by decide +kernel) (by omega) h,key 1000 (by decide +kernel) h.1 h.2,
    key 2000 (by decide +kernel) h.1 h.2,key 3000 (by decide +kernel) h (by omega)]

private def omitCells (e : Env Reg Loc) : Env Reg Loc :=
  { e with locate := fun w a n => match w with
    | .sp .tmem => none
    | _ => e.locate w a n }

private theorem window {w : Win} {al n c x y : Nat}
    (hl : (omitCells (env k d t)).locate w al n = some (.cell c x y)) : False := by
  have ofVar {V : Vars} {i j al n : Nat} {sp : Space}
      (h : V.locate i j sp al n = some (.cell c x y)) : False := by
    unfold Vars.locate at h
    obtain ⟨_,_,he⟩ := List.exists_of_findSome?_eq_some h
    split at he <;> cases he
  have localAddr (h : (d.vars k.dyn).locateIn k.clusters t.1 t.2 w al n = some (.cell c x y))
      (no : w ≠ .sp .tmem) : False := by
    by_cases hg : w = .generic
    · subst w
      rw [Vars.locateIn_generic] at h
      split_ifs at h <;> exact ofVar h
    unfold Vars.locateIn at h
    split at h <;> (try split_ifs at h) <;> first | exact absurd rfl hg | exact absurd rfl no | exact ofVar h | cases h
  have alloc (h : k.allocLoc al n = some (.cell c x y)) : False := by
    obtain ⟨_,_,_,_,_,he⟩ := allocLoc_byte h
    cases he
  have no : w ≠ .sp .tmem := by rintro rfl; cases hl
  simp only [omitCells] at hl
  change k.locate d t.1 t.2 w al n = some (.cell c x y) at hl
  simp only [KLaunch.locate] at hl
  split at hl
  all_goals first
    | exact localAddr hl no
    | (split at hl
       · cases hl; exact localAddr ‹_› no
       · exact alloc hl)

private theorem ordinary (h : Setup k d)
    (step : Instr.step (omitCells (env k d t)) s u v i = some (r,z)) : Separate r := by
  let e := omitCells (env k d t)
  have away {wr : Bool} {c x y : Nat} (a : Warp.Placed e i wr (.cell c x y)) : False := by
    rcases a with ⟨w,al,n,addr,_⟩ | ⟨_,addr⟩ | ⟨_,addr⟩ | addr | addr
    · exact window (k := k) (d := d) (t := t) (w := w) (al := al) (n := n) addr
    · cases addr
    · cases addr
    · change (env k d t).alloc = _ at addr
      rw [alloc_eq h] at addr
      cases addr
    · cases addr
  obtain ⟨_,pre,sync,post,shape,main,left,right⟩ :=
    Warp.instr_fp (env := e) (show e.pair = none from no_pair h) step
  have beside {sy la : Bool} {a : Access Loc Empty .thread}
      (hb : Warp.Beside (Warp.Placed e i) e s (i.maskAt e s) sy la (.acc a)) :
      ∀ c x y, Loc.cell c x y ∉ a.fp := by
    intro c x y mem
    rcases hb with p|⟨_,_,p,_⟩
    · exact away (p _ mem)
    · rw [p] at mem
      cases List.mem_singleton.mp mem
  intro st hs a ha
  rw [shape] at hs
  rcases List.mem_append.mp hs with h1|h1
  · rcases List.mem_append.mp h1 with h2|h2
    · exact beside (left st h2 _ ha)
    rcases main with rfl|⟨_,_,_,rfl⟩
    · cases h2
    simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at h2
    rcases h2 with rfl|rfl <;> simp [meetEv] at ha <;> subst ha <;>
      change ∀ c x y, Loc.cell c x y ∉ [Loc.meet _ _ _ _] <;> simp
  · exact beside (right st h1 _ ha)

private theorem issue {n : Nat} {op : AsyncOp} {us : List (Access Loc Nat .unit)} {s' : State}
    (h : tcIssue (env k d t) s i n u v op us s' = some (r,z)) : Separate r := by
  simp only [tcIssue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨⟨r0,_⟩,hm,h,_⟩ := h
  obtain ⟨_,he,_⟩ := meetStep_read hm
  subst r
  rw [← he]
  intro st hs a ha
  cases h : (MeetOk s u.ins && ArgOk n u.ins) <;>
    simp [h,StepOut.fail,syncEvs] at hs
  · rcases hs with rfl|rfl|rfl <;> simp [meetEv] at ha
  rcases hs with rfl|rfl|rfl <;> simp [meetEv] at ha <;> subst ha <;>
    change ∀ c x y, Loc.cell c x y ∉ [Loc.meet _ _ _ _] <;> simp

private theorem onlyIssues {α : Type} {xs : List α} {op : AsyncOp} {tail}
    (h : r.own = (xs.map fun _ => .issue op) :: tail)
    (rest : ∀ st ∈ tail, st = [.fail]) : Separate r := by
  intro st hs a ha
  rw [h] at hs
  rcases List.mem_cons.mp hs with rfl|hs
  · simp at ha
  · rw [rest st hs] at ha; simp at ha

private theorem away (h : Setup k d) (step : Instr.step (env k d t) s u v i = some (r,z))
    (eq : Instr.step (omitCells (env k d t)) s u v i = Instr.step (env k d t) s u v i) :
    Separate r := ordinary h (eq.trans step)

set_option maxHeartbeats 1800000 in
private theorem separate_instr (h : Setup k d) (ok : mine i = true) (reg : regular i = true)
    (no : Progress.takes i = false)
    (step : Instr.step (env k d t) s u v i = some (r,z)) : Separate r := by
  cases i
  all_goals try first | (cases ok; done) | (cases no; done)
  case cpBulk =>
    obtain ⟨_,he,rest⟩ := (cpBulk_own step).1
    exact onlyIssues he rest
  case tcLd | tcSt =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    repeat' (have h := Exists.choose_spec step; clear h; obtain ⟨_,_,step⟩ := step)
    exact issue step
  case mma | tcCp | tryCancel | commit =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at step
    repeat' (have h := Exists.choose_spec step; clear h; obtain ⟨_,_,step⟩ := step)
    exact onlyIssues (congrArg StepOut.own step.1.symm) (by simp)
  all_goals refine away h step ?_
  case ld _ w _ _ _ | st _ w _ _ _ | arrive _ w _ _ _ _ | mbTx _ _ w _ _ =>
    cases w with
    | sp u => cases u <;> first | (cases reg; done) | rfl
    | _ => rfl
  all_goals rfl

private theorem separate (h : Setup k d) (hn : Next (env k d t) s r z)
    (no : Progress.takes (line s.pc).2 = false) : Separate r := by
  have valid {s' : State} {r : Rec} {z : State} (he : s'.pc = s.pc)
      (hv : Valid (env k d t) s' r z) : Separate r := by
    obtain ⟨g,i,hl,_⟩ := Warp.stepFacts hv
    obtain ⟨len,ht⟩ := line_at h hl
    have ok := lines_mine len
    have reg := lines len
    rw [ht] at ok reg
    rw [he] at ht
    unfold Valid at hv
    rw [hl] at hv
    rcases post_of_step hv with ⟨_,told,pick,hs⟩|⟨_,rfl,rfl⟩
    · rw [ht] at no
      exact separate_instr h (Bool.and_eq_true_iff.mp ok).1 reg no hs
    · exact .nil
  rcases hn with hn|hn
  · exact valid rfl hn
  cases hn with
  | error => exact Separate.nil.fail
  | @unset _ _ _ _ full _ _ _ _ does _ =>
    exact (valid (s' := {s with regs := full}) rfl does).fail

end Grant

namespace History

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i p c r z : Nat} {x : H.E} {y : Ev Loc}

theorem charged (hx : H.X.In x (.cell c r z)) (he : H.X.ev x = .own t (t,i) p y) :
    Progress.takes (line (H.st t i).pc).2 = true := by
  apply Bool.eq_true_of_not_eq_false
  intro no
  obtain ⟨_,j,eq,ha⟩ := H.own he
  cases eq
  obtain ⟨rec_,hr,hy⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp hy
  cases y <;> simp [Exec.In,Exec.fp,he,Ev.fp] at hx
  case meet =>
    obtain ⟨_,hm,hx'⟩ := H.got ha
    obtain ⟨_,eq⟩ := H.count hm hx'
    rw [eq] at hx
    cases hx
  exact Grant.separate H.setup ((H.st_tape t).next hr) no st (List.mem_of_getElem? hs)
    _ (List.mem_of_getElem? hy) c r z hx

end History
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.History.charged
