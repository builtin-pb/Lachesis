import Tests.StrongWords
import Proofs.Kit.FaultSharing
import Proofs.Kit.Param
import Proofs.Kit.Exit
import Proofs.Kit.Walk
import Proofs.Kit.Loops

/-!
# An unreachable exit with locally possible answers

Repeat Poll but recheck x after the publication. The first x can be 1 and still
lead to a local exit, by letting the second load return 0, so no thread is
obstructed (`locally_clear`) and the program is not undefined (`clean`). Deleting
the poll exposes an ordinary failure (`after_deletion`). The comparison is compiler-only.
-/

namespace Lachesis.Recheck
open Runner Replay

set_option maxHeartbeats 2500000

private def text := include_str "../../litmus/memory/weak-poll-before-relaxed-publication-and-recheck.litmus"
private def file := (testOf text).toOption.get (by native_decide)
private def sample := file.root
def program := sample.prog file.R.d

private abbrev T := RTh sample
private abbrev L := RLoc sample
private abbrev S := TState Front.Reg
private abbrev Rec := StepOut L
private def t0 : T := ⟨0,by native_decide⟩
private def t1 : T := ⟨1,by native_decide⟩
private theorem two : ∀ t : T, t = t0 ∨ t = t1 := by native_decide
private def e := program.env t0
private def f := program.env t1
private def base (name : String) := ((file.R.V.vars.find? (·.name == name)).map (·.base)).getD 0
private def loc (name : String) (i : Nat) := sample.loc ((locsOf file.R.d 400 (domOf file)).idxOf (.byte name none i))
private def X := loc "x" 0
private def Y := loc "y" 0
private def Z := (List.range 4).map (loc "z")
private def ld (l : L) (v : Val) : Ev L := .acc ⟨[l],.read (.strong .relaxed .gpu) .ret v⟩
private def st (l : L) (n : Nat) : Ev L := .acc ⟨[l],.write (.strong .relaxed .gpu) n⟩
private def cond (n : Nat) : Cond := .cmp .ne 32 false n true
private def probe (n : Nat) (v : Val) : Ev L := .acc ⟨Z,.read .weak (.test (cond n)) v⟩
/-- The loop repeats on some word it can read. -/
private theorem back (n : Nat) : ∃ m, m < 2 ^ 32 ∧ (cond n).eval (.num m) = some false := by
  by_cases h : n % 2 ^ 32 = 0
  · exact ⟨1, by decide, by simp [cond,Cond.eval_cmp,Cmp.on,Cmp.test]; omega⟩
  · exact ⟨0, by decide, by simp [cond,Cond.eval_cmp,Cmp.on,Cmp.test]; omega⟩
private def poll (n : Nat) (v : Val) : Ev L := .acc ⟨Z,.read .weak (.wait (cond n)) v⟩
private def one (x : Ev L) : Rec := ⟨[[x]],[]⟩
private def spin (n : Nat) (a b : Val) : Rec := ⟨[[probe n a],[poll n b]],[]⟩
private def skip : Rec := ⟨[],[]⟩

variable {qs : List Rec} {s z : S}

private theorem peer (h : Run f f.start qs z) :
    ¬Prog.NoStep f z ∧ ∃ v n, Loaded 1 v n ∧ (n ≠ 0 → qs[0]? = some (one (ld Y v))) ∧
      qs <+: [one (ld Y v),one (st X (n % 256)),one .exit] :=
  StrongWords.forward (X := X) (Y := [Y]) (src := base "y") (dst := base "x") (k := 1) h (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

private def cmp : AluOp := .setp .ne 32 false
private theorem apart : (Src.reg 0 : Src Front.Reg).reg? ≠ some 1 := by decide
private def after (n k : Nat) := ((((e.start.set 0 n).adv.set 1 k).set 2 (cmp.apply [k,n])).adv)
private def guardAt (n k : Nat) := ((after n k).adv.set 3 (cmp.apply [n,0])).adv


variable {rs : T → List Rec} {E : Type} {G : Exec (ids T Nat Nat L) E}

private def Away (r : Rec) : Prop :=
  r.unit = [] ∧ ∀ a, Ev.acc a ∈ r.own.flatten → a.op.writes → ∀ l ∈ a.fp, l ∉ Z

private theorem outside : X ∉ Z ∧ Y ∉ Z ∧ X ≠ Y := by native_decide
private theorem zeros : ∀ l ∈ Z, program.init l = .num 0 ∧ (program.space l).bits = 8 := by native_decide


private def lines : List (Guard Front.Reg × Instr Front.Reg) :=
  [(none,.ld (.strong .relaxed .gpu) (.sp .global) 1 [0] (.imm (base "x"))),
   (none,.ld (.strong .relaxed .gpu) (.sp .global) 1 [0] (.imm (base "y"))),
   (none,.ld (.strong .relaxed .gpu) (.sp .global) 1 [4] (.imm (base "x"))),
   (none,.st (.strong .relaxed .gpu) (.sp .global) 1 (.imm (base "x")) [.reg 0]),
   (none,.st (.strong .relaxed .gpu) (.sp .global) 1 (.imm (base "y")) [.imm 1]),
   (none,.spin .weak (.sp .global) 4 1 (.imm (base "z")) [(cmp, 2, [.reg 1, .reg 0])] 2 true),
   (none,.alu cmp 3 [.reg 0,.imm 0]),(none,.alu cmp 5 [.reg 4,.imm 0]),
   (some (3,false),.bra 8),(some (5,true),.trap),(none,.exit)]

/-- No valid step of either thread can write z. -/
private theorem away (t : T) {r : Rec} (h : Valid (program.env t) s r z) : Away r := by
  have all : ∀ t, ∀ p ∈ (program.env t).code, p ∈ lines := by native_decide
  cases hc : (program.env t).code[s.pc]? with
  | none => simp [Valid,hc] at h
  | some p =>
    have inc := all t p (List.mem_of_getElem? hc)
    simp only [lines,List.mem_cons,List.not_mem_nil,or_false] at inc
    rcases inc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · obtain ⟨_,_,_,rfl,_⟩ := valid_ld hc h
      simp [Away,Op.writes]
    · obtain ⟨_,_,_,rfl,_⟩ := valid_ld hc h
      simp [Away,Op.writes]
    · obtain ⟨_,_,_,rfl,_⟩ := valid_ld hc h
      simp [Away,Op.writes]
    · obtain ⟨fp,rfl,hf,_⟩ := valid_st hc h
      obtain rfl := Option.some.inj (hf.symm.trans
        ((show ∀ u, (program.env u).bytes (.sp .global) 1 1 (base "x") = some [X] by native_decide) t))
      simp [Away,outside.1]
    · obtain ⟨fp,rfl,hf,_⟩ := valid_st hc h
      obtain rfl := Option.some.inj (hf.symm.trans
        ((show ∀ u, (program.env u).bytes (.sp .global) 1 1 (base "y") = some [Y] by native_decide) t))
      simp [Away,outside.2.1]
    · obtain ⟨_,_,hv⟩ := valid_line hc h
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at hv
      obtain ⟨_,_,_,_,_,_,_,_,h'⟩ := hv
      simp at h'
      obtain ⟨rfl,_⟩ := h'
      simp [Away,Op.writes]
    · obtain ⟨rfl,_⟩ := valid_alu hc h
      simp [Away]
    · obtain ⟨rfl,_⟩ := valid_alu hc h
      simp [Away]
    · unfold Valid at h
      rw [hc] at h
      rcases post_of_step h with ⟨_,_,_,hv⟩|⟨_,rfl,_⟩
      · simp [Instr.step] at hv
        obtain ⟨rfl,_⟩ := hv
        simp [Away]
      simp [Away]
    · unfold Valid at h
      rw [hc] at h
      rcases post_of_step h with ⟨_,_,_,hv⟩|⟨_,rfl,_⟩
      · simp [Instr.step] at hv
      simp [Away]
    · obtain ⟨rfl,_⟩ := valid_exit hc h
      simp [Away]

private theorem returned {t : T} {i : Nat} {a b : Val} {n : Nat} (h : ∀ u, ∀ r ∈ rs u, Away r)
    (hx : program.Executes rs G) (ha : G.Admitted) (wait : (rs t)[i]? = some (spin n a b)) :
    n % 2^32 = 0 := by
  have ho : ownAt rs t i 1 0 = some (poll n b) := by simp [ownAt,wait,spin]
  obtain ⟨r,hr⟩ := hx.own_event ho
  have read : G.Reads r := by rw [Exec.Reads,Exec.acc?,hr]; rfl
  have hi : ¬G.IsInit r := by simp [Exec.IsInit,hr]
  have hp : G.fp r = Z := by rw [Exec.fp,hr]; rfl
  have rv : G.rv r = b := by rw [Exec.rv,Exec.acc?,hr]; rfl
  obtain ⟨k,hk,zero⟩ := rv_of_inits ha read hp 0 (by
    intro w l rf
    obtain ⟨hw,_,mem,hl⟩ := ha.wf.rf_wf _ _ _ rf
    have inZ : l ∈ Z := by simpa [Exec.In,hp] using hl
    obtain ⟨_,_,_,hn,_⟩ := hx
    rcases Prog.name_cases hn (fun u _ r hm => (h u r (List.mem_of_getElem? hm)).1) w with
      ⟨d,_,ev⟩|⟨u,p,k,j,x,_,ho,ev⟩
    · exact ⟨_,_,ev⟩
    cases x with
    | acc c =>
      simp only [ownAt,Option.bind_eq_some_iff] at ho
      obtain ⟨q,hq,row,hrow,hj⟩ := ho
      have ha : Ev.acc c ∈ q.own.flatten := List.mem_flatten.mpr
        ⟨_,List.mem_of_getElem? hrow,List.mem_of_getElem? hj⟩
      have wr : c.op.writes := by
        rcases c with ⟨fp,o⟩
        cases o <;> simp [Exec.Writes,Exec.acc?,ev,Op.mapR,Op.writes] at hw ⊢
      rw [Exec.In,Exec.fp,ev] at mem
      exact ((h u q (List.mem_of_getElem? hq)).2 c ha wr l mem inZ).elim
    | _ => simp [Exec.Writes,Exec.acc?,ev] at hw) (by
    intro i l u w hl hw
    rw [hx.initial_value hw,(zeros l (List.mem_of_getElem? hl)).1]
    simp) (fun l hl => by rw [hx.space]; exact (zeros l hl).2)
  have lo : k % 2^32 = 0 := zero
  rw [rv] at hk
  have ok := ha.waitsSatisfied r ⟨.thread,.read .weak (.wait (cond n)) b⟩
    (by simp [Exec.acc?,hr,poll,Op.mapR]) rfl
  change (cond n).eval b == some true at ok
  rw [hk] at ok
  simp only [cond,Cond.eval_cmp,Cmp.on,Bool.false_eq_true,↓reduceIte,Cmp.test,lo] at ok
  have heq : (0 : Int) = Int.ofNat (n % 2^32) := by simpa using ok
  exact Int.ofNat_inj.mp heq.symm


/-- Change just the loop. The initial load and the comparison feeding the trap
stay, and the publication remains before that comparison. -/
private def deletion := (testOf (text.replace "  L:\n  ld.global.u32 %r1, [z];\n  setp.ne.u32 %p0, %r1, %r0;\n  @%p0 bra L;\n" "")).toOption.get (by native_decide)

/-- The deletion, as the search launches it in a run that fails, each thread's steps up to a line that fails. -/
def deletedRun :=
  let x := (deletion.sample "undefined" (full := true)).get (by native_decide) |>.2
  { x with steps := x.steps.map (List.takeWhile Sum.isLeft) }
def deleted := deletedRun.prog deletion.R.d

theorem after_deletion : deleted.OrdinaryFailure :=
  Cert.Witness.ordinary_of (w := deletedRun.witness) (t := ⟨0,by native_decide⟩) (by native_decide)

#print axioms after_deletion

private theorem fwd : Prog.Forward e ∧ Prog.Forward f := by native_decide

/-- Once the second load is reached it can return zero in the thread relation. -/
private theorem reload (pc : s.pc = 5) : program.CanExit t0 s := by
  let u := (s.set 4 0).adv
  let v := (u.set 5 0).adv
  have lx : e.bytes (.sp .global) 1 1 (base "x") = some [X] := by native_decide
  have lc : e.code[s.pc]? = some (none,.ld (.strong .relaxed .gpu) (.sp .global) 1 [4] (.imm (base "x"))) :=
    by rw [pc]; native_decide
  have load : Valid e s (one (ld X (.num 0))) u :=
    ld_steps lc rfl lx (.num 0) 0
  have cc : e.code[u.pc]? = some (none,.alu (.setp .ne 32 false) 5 [.reg 4,.imm 0]) :=
    by change e.code[s.pc+1]? = _; rw [pc]; native_decide
  have set : Forced e u skip v := predicate cc (x := 0) rfl rfl
  have tc : e.code[v.pc]? = some (some (5,true),.trap) :=
    by change e.code[s.pc+2]? = _; rw [pc]; native_decide
  have pass : Forced e v skip v.adv := by
    apply fixed (told := .all) (pick := .all) tc
    simp [step,Guard.eval,TState.val,TState.set,TState.adv,u,v,skip]
  have ec : e.code[v.adv.pc]? = some (none,.exit) :=
    by change e.code[s.pc+3]? = _; rw [pc]; native_decide
  let y := {v.adv with pc := e.code.length}
  have out : Valid e v.adv (one .exit) y := valid_of (told := .all) (pick := .all) ec rfl
  exact ⟨[_,_,_,_],y,⟨u,load,v,set.1,v.adv,pass.1,y,out,rfl⟩,by simp [Exited,y,e]⟩

/-- From an arbitrary poll result, there is a local exit. When the original x
was zero the path to exit is the only one. -/
private theorem resume (n k : Nat) : program.CanExit t0 (after n k) ∧
    (n % 2^32 = 0 → ∀ xs z, Run e (after n k) xs z → ¬Prog.NoStep e z) := by
  have sc : e.code[(after n k).pc]? = some (none,.st (.strong .relaxed .gpu)
      (.sp .global) 1 (.imm (base "y")) [.imm 1]) := by change e.code[e.entry+2]? = _; native_decide
  have ly : e.bytes (.sp .global) 1 1 (base "y") = some [Y] := by native_decide
  have pub : Forced e (after n k) (one (st Y 1)) (after n k).adv := by
    apply fixed (told := .all) (pick := .all) sc
    simp [step,Guard.eval,Instr.step,Env.elems_one,TState.val,ly,one,st]
  have ca : e.code[(after n k).adv.pc]? = some (none,.alu cmp 3 [.reg 0,.imm 0]) :=
    by change e.code[e.entry+3]? = _; native_decide
  have cmpStep : Forced e (after n k).adv skip (guardAt n k) :=
    predicate ca (x := n) rfl rfl
  let g := guardAt n k
  have br : e.code[g.pc]? = some (some (3,false),.bra 8) :=
    by change e.code[e.entry+4]? = _; native_decide
  have reg : g.regs 3 = some (cmp.apply [n,0]) := rfl
  by_cases zero : n % 2^32 = 0
  · let v := {g with pc := 8}
    have branch : Forced e g skip v := by
      apply fixed (told := .all) (pick := .all) br
      have eq : cmp.apply [n,0] = 0 := by simp only [cmp,AluOp.apply,Cmp.on,Cmp.test,zero]; rfl
      simp [step,Guard.eval,TState.val,reg,eq,Instr.step,v,skip]
    let y := {v with pc := e.code.length}
    have last : e.code[v.pc]? = some (none,.exit) := by change e.code[8]? = _; native_decide
    have done : Forced e v (one .exit) y := fixed (told := .all) (pick := .all) last rfl
    have ex : Exited e y := by simp [Exited,y]
    have path : RunBy (Forced e) (after n k) [one (st Y 1),skip,skip,one .exit] y :=
      ⟨_,pub,_,cmpStep,_,branch,_,done,rfl⟩
    exact ⟨⟨[_,_,_,_],y,⟨_,pub.1,_,cmpStep.1,_,branch.1,_,done.1,rfl⟩,ex⟩,
      fun _ _ _ h => (end_path path ex h).1⟩
  have branch : Forced e g skip g.adv := by
    apply fixed (told := .all) (pick := .all) br
    have eq : cmp.apply [n,0] = 1 := by simp [cmp,AluOp.apply,Cmp.on,Cmp.test]; omega
    simp [step,Guard.eval,TState.val,reg,eq,skip]
  obtain ⟨xs,y,rest,done⟩ := reload (show g.adv.pc = 5 by change e.entry + 5 = 5; native_decide)
  exact ⟨⟨_::_::_::xs,y,⟨_,pub.1,_,cmpStep.1,_,branch.1,rest⟩,done⟩,fun yes => (zero yes).elim⟩

private theorem after_load (n : Nat) : program.CanExit t0 (e.start.set 0 n).adv := by
  have pc : e.code[(e.start.set 0 n).adv.pc]? = some (none,.spin .weak (.sp .global)
      4 1 (.imm (base "z")) [(cmp, 2, [.reg 1, .reg 0])] 2 true) := by change e.code[e.entry+1]? = _; native_decide
  have bz : e.bytes (.sp .global) 4 4 (base "z") = some Z := by native_decide
  have hv : Valid e (e.start.set 0 n).adv (spin n (.num 0) (.num 0)) (after n 0) :=
    valid_of (told := .all) (pick := .all (back n).choose) pc (by
      have rep := (back n).choose_spec
      generalize (back n).choose = m at rep ⊢
      simp [Instr.step,Cond.loop_cmp,iter_cmp,apart,TState.val,TState.set,TState.adv,bz,Val.loaded,spin,probe,poll,cond,after,cmp] at rep ⊢
      simp [rep.1,rep.2])
  exact Prog.canExit_iff.mpr (.inr ⟨_,_,hv,(resume n 0).1⟩)

/-- If there were an obstruction it would have to follow a successful poll
with x nonzero. That requires a source for z which the issued records lack. -/
theorem locally_clear : ¬program.Obstructed := by
  rintro ⟨pre,⟨t,s,h,no⟩,rs,hb,hi,E,G,hx,ha⟩
  replace no := no.resolve_right fun ⟨r,m,bad⟩ => by
    cases (Run.quiet ((by native_decide : ∀ t, ∀ gi ∈ (program.env t).code, gi.2.quiet = true) t) h r m).symm.trans bad
  have all : ∀ u, ∀ r ∈ rs u, Away r := by
    intro u
    refine Prog.all_records (hi.1 u).choose_spec ?_
    rintro a q b (hv | hf)
    · exact away u hv
    rcases hf.record with rfl|⟨_,_,_,hv,rfl⟩
    · simp [Away,StepOut.fail]
    · simpa [Away,StepOut.fail] using away u hv
  rcases two t with rfl|rfl
  case inr => exact no (Prog.Forward.exit fwd.2 (fun _ _ hr => (peer hr).1) h)
  have hc : e.code[e.start.pc]? = some (none,.ld (.strong .relaxed .gpu)
    (.sp .global) 1 [0] (.imm (base "x"))) := by native_decide
  have lx : e.bytes (.sp .global) 1 1 (base "x") = some [X] := by native_decide
  obtain ⟨_,xs,_,eq,_⟩ := hb t0
  cases hp : pre t0 with
  | nil =>
    rw [hp] at h
    have es : s = e.start := h
    subst s
    have hv : Valid e e.start (one (ld X (.num 0))) (e.start.set 0 0).adv :=
      ld_steps hc rfl lx (.num 0) 0
    exact no (Prog.canExit_iff.mpr (.inr ⟨_,_,hv,after_load 0⟩))
  | cons r qs =>
    rw [hp] at h eq
    obtain ⟨_,hv,h⟩ := h
    obtain ⟨fp,v,n,rfl,hfp,_,rfl⟩ := valid_ld hc hv
    rcases qs with _|⟨q,qs⟩
    · exact no ((show s = (e.start.set 0 n).adv from h).symm ▸ after_load n)
    have pc : e.code[(e.start.set 0 n).adv.pc]? = some (none,.spin .weak (.sp .global)
        4 1 (.imm (base "z")) [(cmp, 2, [.reg 1, .reg 0])] 2 true) := by change e.code[e.entry+1]? = _; native_decide
    have bz : e.bytes (.sp .global) 4 4 (base "z") = some Z := by native_decide
    obtain ⟨_,hv,run⟩ := h
    obtain ⟨told,_,hv⟩ := valid_line pc hv
    simp [Instr.step,cmp,Cond.loop_cmp,iter_cmp,apart,TState.val,TState.set,TState.adv,bz,Option.bind_eq_some_iff] at hv
    obtain ⟨_,rfl,rfl⟩ := hv
    have zero := returned all hx ha (t := t0) (i := 1) (n := n) (a := told.own 0) (b := told.own 1) (by rw [eq]; rfl)
    obtain ⟨ys,z,more,hz⟩ := Prog.Forward.failure fwd.1 no
    exact (resume n _).2 zero _ _ (Run.append run more) hz

theorem clean : ¬program.Undefined := fun h => locally_clear h.obstructed

#print axioms locally_clear
#print axioms clean

end Lachesis.Recheck
