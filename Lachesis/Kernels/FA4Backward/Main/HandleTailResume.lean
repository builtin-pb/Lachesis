import Kernels.FA4Backward.Main.HandleFrontState
import Kernels.FA4Backward.Main.HandleTailMirror

/-! # Restarting the walk from the load

Every action in the issuer's front segment is distinguishable from
a parameter fetch and a silent instruction. Thus the same walk can
be replayed through its exact log, changing only the answer at 763.
The actual issues are retained, even after an erroneous return.
-/

namespace Lachesis.Backward.Main.Handle.Tail
open Front Setup Script Warp Lachesis.Flow
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
    {f : S.Thread → List Act} {finish : S.Thread → List Record → Prop}
    {n i j k : Nat} {acts g : List Act} {a : Act} {r : Record}
    {pos : Nat → Nat} {s z : State}

def Going (f : S.Thread → List Act) (finish : S.Thread → List Record → Prop)
    (t : S.Thread) (s : State) (acts : List Act) : Prop :=
  ∃ n log, Sim (S.prog.env t) (fun _ _ => True) ((schedule f finish t).plan t)
    n s (acts,log)

theorem Going.active (run : Going f finish t s acts)
    (pc : (S.prog.env t).code[s.pc]?.isSome) : ∃ r z, Valid (S.prog.env t) s r z := by
  obtain ⟨n,log,sim⟩ := run
  cases n with
  | zero => exact sim.elim
  | succ n =>
    rcases sim with ⟨⟨hx,_⟩,_⟩ | ⟨_,skip,_⟩ | ⟨yes,_⟩
    · rw [show (S.prog.env t).code[s.pc]? = none from hx] at pc
      cases pc
    · exact skip.elim
    exact yes

theorem Going.step (run : Going f finish t s acts) (step : Valid (S.prog.env t) s r z) :
    (Quiet t r ∧ (Fields.Heard t r → Going f finish t z acts)) ∨
    ∃ a rest, acts = a::rest ∧ (schedule f finish t).shape a s.meets r ∧
      (answer t a r → r.fails = false ∧ Going f finish t z rest) := by
  obtain ⟨n,log,sim⟩ := run
  cases n with
  | zero => exact sim.elim
  | succ n =>
    rcases sim with ⟨_,no⟩ | ⟨_,skip,_⟩ | ⟨_,advance⟩
    · exact (no _ _ step).elim
    · exact skip.elim
    rcases advance r z step trivial with ⟨tg,⟨as,bs⟩,did,next⟩ | ⟨tg,stop⟩
    · cases tg with
      | none =>
        obtain ⟨quiet,_,_,he⟩ := did
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact .inl ⟨quiet,fun _ => ⟨n,_,next⟩⟩
      | some a =>
        obtain ⟨eq,_,_,hs,_,pass⟩ := did
        exact .inr ⟨_,_,eq,hs,fun _ => ⟨pass,n,_,next⟩⟩
    cases tg with
    | none => exact .inl ⟨.inr stop.1,fun yes => (stop.2 yes).elim⟩
    | some a =>
      obtain ⟨⟨rest,eq⟩,hs,no⟩ := stop
      exact .inr ⟨a,rest,eq,hs,fun yes => (no yes).elim⟩

private def visibleAction (t : S.Thread) (a : Act) : Prop :=
  ∀ k r, shape t a k r → ¬Quiet t r

private theorem visible_check {p x : Nat} {body : Nat → Record → Prop} :
    visibleAction t (.check p x body) := by
  intro k r hs quiet
  obtain ⟨_,head⟩ := Checks.head hs.2
  exact quiet.noMeet head

private theorem visible_broadcast {p x : Nat} : visibleAction t (.broadcast p x) := by
  rintro k _ ⟨u,rfl⟩ quiet
  exact quiet.noMeet ⟨0,0,shuffle_head⟩

private theorem visible_fixed {q : Record} (no : ¬Quiet t q) : visibleAction t (fixed q) := by
  rintro k r ⟨rfl,_⟩; exact no

open Init in
private theorem seen (D : Setup S) (t : S.Thread) (hw : warp t = 12) :
    ∀ a ∈ front D t, visibleAction t a := by
  have first : visibleAction t (.localStep (· = Entry.start)) :=
    visible_fixed (by simp [Quiet,Fields.Fetch,Fields.read,Entry.start])
  have fence : visibleAction t (fixed initFence) :=
    visible_fixed (by simp [Quiet,Fields.Fetch,Fields.read,initFence])
  have seed' (i : Nat) (c : MbCount) : visibleAction t (fixed (seed t i c)) :=
    visible_fixed (by simp [Quiet,Fields.Fetch,Fields.read,seed])
  by_cases e : lane t = leader D t <;>
    simp [front,granted,prologue,headerActs,loader,Init.program,Init.init,Init.meeting,picked,Main.gate,hw,e,elect,together,firstAction,Act.alloc,
      Alloc.request,Act.barrier,or_imp,forall_and,first,fence,seed',visible_check,visible_broadcast]

private theorem atAction {l : List Act} (h : l[j]? = some a) :
    l.drop j = a :: l.drop (j+1) := by
  induction j generalizing l with
  | zero =>
    cases l with
    | nil => cases h
    | cons b l => cases h; rfl
  | succ j ih =>
    cases l with
    | nil => cases h
    | cons b l => exact ih (l:=l) h

private theorem replay (P : Paths D f finish) (h : Active D t) (hw : warp t = 12)
    (seq : f t = front D t ++ .handle :: g)
    (prev : Earlier H t (front D t) pos (front D t).length) (mono : StrictMono pos)
    (x : Tape (S.prog.env t) ((H.runs t).take n))
    (endAt : pos (front D t).length = n) (len : n ≤ (H.runs t).length)
    (present : H.Present t n) :
    Going f finish t (x.st n) (.handle::g) := by
  have progress (i : Nat) (hi : i ≤ n) :
      ∃ j ≤ (front D t).length, i ≤ pos j ∧ (∀ u < j, pos u < i) ∧
        Going f finish t (x.st i) ((f t).drop j) := by
    induction i with
    | zero =>
      obtain ⟨k,start⟩ := P.run h
      refine ⟨0,Nat.zero_le _,Nat.zero_le _,by simp,k,[],?_⟩
      rwa [x.start,List.drop_zero]
    | succ i ih =>
      have lt : i < n := hi
      obtain ⟨j,le,up,low,walk⟩ := ih lt.le
      obtain ⟨r,hr,step,_⟩ := prev.line x endAt len lt
      rcases up.eq_or_lt with atJ|prior
      · have small : j < (front D t).length :=
          mono.lt_iff_lt.mp (atJ.symm.trans_lt (lt.trans_eq endAt.symm))
        have label := List.getElem?_eq_getElem small
        have back : (f t)[j]? = some (front D t)[j] := by
          rwa [seq,List.getElem?_append_left small]
        obtain ⟨_,q,hq,hs,ok,_⟩ := prev.seen _ small _ label
        rw [← atJ,hr] at hq
        cases hq
        rw [atAction back] at walk
        rcases walk.step step with ⟨quiet,_⟩|⟨a,rs,eq,_,cont⟩
        · exact (seen D t hw _ (List.getElem_mem small) _ _ hs quiet).elim
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        refine ⟨j+1,small,atJ.trans_lt (mono (Nat.lt_succ_self j)),?_,(cont ok).2⟩
        intro u hu
        exact Nat.lt_succ_of_le ((mono.monotone (Nat.le_of_lt_succ hu)).trans_eq atJ.symm)
      have quiet : Quiet t r := by
        rcases prev.cover i (lt.trans_eq endAt.symm) _ hr with q|⟨u,_,e⟩
        · exact q
        have earlier := mono.lt_iff_lt.mp (e.trans_lt prior)
        exact ((low u earlier).ne e).elim
      rcases walk.step step with ⟨_,cont⟩|⟨a,rs,eq,hs,_⟩
      · exact ⟨j,le,prior,fun u hu => (low u hu).trans (Nat.lt_succ_self _),
          cont (Fields.heard H D hr (fun z => present.before lt z))⟩
      have atJ := congrArg (fun xs : List Act => xs[0]?) eq
      simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] at atJ
      rw [seq] at atJ
      rcases le.eq_or_lt with e|e
      · rw [e,List.getElem?_append_right le_rfl,Nat.sub_self] at atJ
        cases atJ
        obtain ⟨v,rfl⟩ := hs.1
        exact (visible v quiet).elim
      rw [List.getElem?_append_left e] at atJ
      exact (seen D t hw a (List.mem_of_getElem? atJ) _ _ hs.1 quiet).elim
  obtain ⟨j,le,up,_,walk⟩ := progress n le_rfl
  have eq : j = (front D t).length :=
    le.antisymm (mono.le_iff_le.mp (endAt.trans_le up))
  rwa [eq,seq,List.drop_left] at walk

private theorem adjusted (h : Active D t) (pc : s.pc = 763) (a : Addresses t s)
    (actual : Valid (S.prog.env t) s r z) :
    Valid (S.prog.env t) s (handleRead t (.num 0)) (correct z) ∧
    z.regs 38 = some 12 ∧ z.regs 654 ≠ none := by
  let op : Instr Reg := .ld .weak (.sp .shared) 4 [654] (.disp 32 32 288)
  have code : (S.prog.env t).code[s.pc]? = some (none,op) := by
    rw [pc,h.text.code rfl]
    rfl
  have addr : s.val (S.prog.env t) (.disp 32 32 288) = some (base t+288) :=
    h.shared_disp (p:=0) a.window rfl (by decide)
  have mem := h.shared_elems (p:=288) (k:=4) (n:=1)
    (by decide) (by decide) rfl rfl
  have form (u : Told) (v : Pick) :
      Instr.step (S.prog.env t) s u v op =
        some (handleRead t (u.own 0),(s.set 654 ((u.own 0).loaded 4 (v.num 0))).adv) := by
    simp only [op,Instr.step,loadStep,addr,Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.length_nil,mem]
    rfl
  obtain ⟨u,v,act⟩ := took code rfl actual
  rw [form] at act
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj act)
  refine ⟨?_,?_,?_⟩
  · unfold Valid
    rw [code]
    let zero := {u with own := fun _ => Val.num 0}
    refine ⟨zero,v,?_⟩
    change Instr.step _ s zero v op = _
    rw [form]
    have same (y : Nat) : correct (s.set 654 y).adv = (s.set 654 0).adv := by
      simp only [correct,TState.adv,TState.set]
      congr 1
      funext i
      split <;> simp_all only
    rw [same]
    rfl
  · exact a.role
  simp [TState.adv,TState.set]

theorem resume (P : Paths D f finish) (h : Active D t)
    (c : Cut D H t n) (hc : H.Covered t n)
    (seq : f t = front D t ++ .handle :: g) :
    ∃ y z : State, y.pc = 764 ∧ y.regs 38 = some 12 ∧ y.regs 654 ≠ none ∧
      Going f finish t (correct y) g ∧
      Issues (S.prog.env t) y ((H.runs t).drop (n+1)) z := by
  obtain ⟨x,y,z,v,step,tail⟩ := c.tape
  obtain ⟨pos,mono,endAt,prev⟩ := c.prior
  obtain ⟨w,read⟩ := c.read
  have len := (List.getElem?_eq_some_iff.mp read).1.le
  have present : H.Present t n := by
    obtain ⟨e,he⟩ := hc (k:=0) (j:=0)
      (y:=.acc ⟨sharedBytes (block t) 288 4,.read .weak .ret w⟩) (by rw [ownAt,read]; rfl)
    exact ⟨e,_,_,he⟩
  obtain ⟨pc,address⟩ := before_load h c.issuer prev mono x endAt len
  obtain ⟨after,_⟩ := Addresses.handle h address pc step rfl
  obtain ⟨zero,role,set⟩ := adjusted h pc address step
  have walk := replay P h c.issuer seq prev mono x endAt len present
  rcases walk.step zero with ⟨quiet,_⟩|⟨a,rest,eq,_,next⟩
  · exact (visible _ quiet).elim
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  exact ⟨y,z,after,role,set,(next rfl).2,tail⟩

end Lachesis.Backward.Main.Handle.Tail
#print axioms Lachesis.Backward.Main.Handle.Tail.resume
