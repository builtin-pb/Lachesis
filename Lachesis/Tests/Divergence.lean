import Proofs.Kit.Silent
import Tests.Poll

/-!
# A publication hidden by a branch that never returns

Use Poll's two bodies with just the poll replaced. One loop is a predicated self-branch.
The other takes an unconditional self-branch on the same condition. All 20 ptxas
builds in the original litmus deleted the first. All kept the second and put the
strong store before the first use of the original load. The comparisons below
change only those instructions. No GPU run.
-/

namespace Lachesis.Divergence

open Runner Cert Audit Replay

set_option maxHeartbeats 2600000

private def text := include_str "../../litmus/memory/weak-poll-before-relaxed-publication-and-trap.litmus"
private def loop := "  L:\n  ld.global.u32 %r1, [z];\n  setp.ne.u32 %p0, %r1, %r0;\n  @%p0 bra L;\n"
private def publish := "  st.relaxed.gpu.global.u8 [y], 1;\n"
private def self := "  setp.ne.u32 %p0, %r0, 0;\n  L:\n  @%p0 bra L;\n"
private def around := "  setp.eq.u32 %p0, %r0, 0;\n  @%p0 bra NEXT;\n  L:\n  bra L;\n  NEXT:\n"
private def files (body : String) := testOf (text.replace (loop ++ publish) body)
private def movedFile := (files (publish ++ around)).toOption.get (by native_decide)
private def movedRoot := movedFile.root
def moved := movedRoot.prog movedFile.R.d
private def left : RTh movedRoot := ⟨0,by native_decide⟩

/-- Reuse the byte choices of Poll's failing run of the deletion (`Poll.deletedRun`), numbered as the moved program's
launch numbers its locations, and its steps up to the publication. Verify them against the moved code. -/
private def witness :=
  let x := Poll.deletedRun
  let name := fun (n : Name Nat Nat) => match n with | .init l => .init (x.keep.getD l 0) | n => n
  let w := ({ x with
    La := movedRoot.La, keep := movedRoot.keep
    rf := x.rf.map fun (a,l,b) => (name a,x.keep.getD l 0,name b)
    co := x.co.map fun (a,b) => (name a,name b)
    sc := x.sc.map fun (a,b) => (name a,name b) } : Found.Run Front.Reg).witness
  ({ w with steps := fun t => if t = left then (w.steps t).take 2 ++
      [.inl (.all,.all),.inl (.all,.all)] else w.steps t } :
    Witness (RTh movedRoot) (RLoc movedRoot) Front.Reg)

theorem moved_unsafe : ¬moved.Safe := by
  have h : witness.base moved = true := by native_decide
  obtain ⟨ran,hr,hx⟩ := Witness.base_of h
  have ha := (witness.ext h).admitted (admitted_of _ (by native_decide))
  have steps : ∀ t, (witness.steps t).all Sum.isLeft = true := by native_decide
  have run t := (run_runs ran t).imp fun _ h => And.intro h.1 (run_left (steps t) h.1)
  obtain ⟨s,he,path⟩ := run left
  have stop : (runIn (witness.tab moved) left).any
      (fun (rs,u) => !rs.isEmpty && u.pc == 4) = true := by native_decide
  simp [he] at stop
  obtain ⟨ne,pc⟩ := stop
  refine Prog.unsafe_of_stutter ⟨fun t => (run t).imp fun _ h => h.2,hr.2⟩ hx ha ne path (m := 0) (u := s) rfl ?_
  have c : (moved.env left).code[s.pc]? = some (none,.bra 4) := by rw [pc]; native_decide
  refine valid_of (told := .all) (pick := .all) c ?_
  simp [Instr.step,←pc]

#print axioms moved_unsafe

section Deterministic

variable {A : Type} {d : Env Nat A} {s z u : TState Nat} {v : StepOut A}
  {qs : List (StepOut A)}

/-- The other path is silent for any number of steps, including zero. -/
private theorem forever (loop : Forced d u ⟨[],[]⟩ u) {k}
    (path : RunBy (Forced d) s (List.replicate k ⟨[],[]⟩) u)
    (run : Run d s qs z) : ¬Prog.NoStep d z ∧ ∀ r ∈ qs, r = ⟨[],[]⟩ := by
  induction qs generalizing k s with
  | nil =>
    have eq : z = s := run
    subst z
    refine ⟨fun no => ?_,by simp⟩
    cases k with
    | zero => obtain rfl := show u = s from path; exact no.2 _ _ loop.1
    | succ k => rw [List.replicate_succ] at path; exact no.2 _ _ path.choose_spec.1.1
  | cons r qs ih =>
    obtain ⟨_,hv,run⟩ := run
    cases k with
    | zero =>
      obtain rfl := show u = s from path
      obtain ⟨rfl,rfl⟩ := loop.2 _ _ hv
      exact (ih (k := 0) rfl run).imp_right fun h => List.forall_mem_cons.mpr ⟨rfl,h⟩
    | succ k =>
      rw [List.replicate_succ] at path
      obtain ⟨_,h,path⟩ := path
      obtain ⟨rfl,rfl⟩ := h.2 _ _ hv
      exact (ih path run).imp_right fun h => List.forall_mem_cons.mpr ⟨rfl,h⟩

end Deterministic

private def file (b : Bool) := (files ((if b then around else self) ++ publish)).toOption.get
  (by cases b <;> native_decide)
private def sample (b) := (file b).root
/-- With `b = true` the branch goes around the loop. With `false` the branch itself loops. -/
def program (b) := (sample b).prog (file b).R.d
private abbrev T (b) := RTh (sample b)
private abbrev L (b) := RLoc (sample b)
private abbrev S := TState Front.Reg
private abbrev Rec (b) := StepOut (L b)
private def t0 (b) : T b := ⟨0,by cases b <;> native_decide⟩
private def t1 (b) : T b := ⟨1,by cases b <;> native_decide⟩
private theorem two : ∀ b, ∀ t : T b, t = t0 b ∨ t = t1 b := by native_decide
private def e (b) := (program b).env (t0 b)
private def f (b) := (program b).env (t1 b)
private def base (b) (name : String) := (((file b).R.V.vars.find? (·.name == name)).map (·.base)).getD 0
private def loc (b) (name : String) := (sample b).loc ((locsOf (file b).R.d 400 (domOf (file b))).idxOf (.byte name none 0))
private def X (b) := loc b "x"
private def Y (b) := loc b "y"
private def next (b : Bool) := if b then 4 else 3
private def cmp (b : Bool) : Cmp := if b then .eq else .ne
private def target (b : Bool) := if b then 4 else 2

variable {b : Bool} {qs : List (Rec b)} {z : S}

private def ld (l : L b) (v : Val) : Ev (L b) := .acc ⟨[l],.read (.strong .relaxed .gpu) .ret v⟩
private def st (l : L b) (n : Nat) : Ev (L b) := .acc ⟨[l],.write (.strong .relaxed .gpu) n⟩
private def one (x : Ev (L b)) : Rec b := ⟨[[x]],[]⟩
private def skip : Rec b := ⟨[],[]⟩

set_option synthInstance.maxSize 500 in
private theorem body : ∀ b,
    (e b).start.pc = 0 ∧
    (e b).code[0]? = some (none,.ld (.strong .relaxed .gpu) (.sp .global) 1 [0] (.imm (base b "x"))) ∧
    (e b).code[1]? = some (none,.alu (.setp (cmp b) 32 false) 1 [.reg 0,.imm 0]) ∧
    (e b).code[2]? = some (some (1,true),.bra (target b)) ∧
    (e b).code[next b]? = some (none,.st (.strong .relaxed .gpu) (.sp .global) 1 (.imm (base b "y")) [.imm 1]) ∧
    (e b).code[next b + 1]? = some (none,.alu (.setp .ne 32 false) 2 [.reg 0,.imm 0]) ∧
    (e b).code[next b + 2]? = some (some (2,true),.trap) ∧
    (e b).code[next b + 3]? = some (none,.exit) ∧
    (e b).bytes (.sp .global) 1 1 (base b "x") = some [X b] ∧
    (e b).bytes (.sp .global) 1 1 (base b "y") = some [Y b] := by native_decide

private theorem peer (h : Run (f b) (f b).start qs z) :
    ¬Prog.NoStep (f b) z ∧ ∃ v n, Loaded 1 v n ∧ (n ≠ 0 → qs[0]? = some (one (ld (Y b) v))) ∧
      qs <+: [one (ld (Y b) v),one (st (X b) (n % 256)),one .exit] := by
  refine StrongWords.forward (X := X b) (Y := [Y b]) (src := base b "y") (dst := base b "x")
    (k := 1) h ?_ ?_ ?_ ?_ ?_ <;> cases b <;> native_decide

private theorem path (h : Run (e b) (e b).start qs z) :
    ¬Prog.NoStep (e b) z ∧ ∃ v n, Loaded 1 v n ∧
      (qs <+: [one (ld (X b) v),skip,skip,one (st (Y b) 1),skip,skip,one .exit] ∨
        n ≠ 0 ∧ qs[0]? = some (one (ld (X b) v)) ∧
          ∀ r ∈ qs, r = one (ld (X b) v) ∨ r = skip) := by
  obtain ⟨entry,lc,cmpc,brc,store,again,trap,exit,hx,hy⟩ := body b
  nth_rw 1 [←entry] at lc
  rcases qs with _|⟨r,qs⟩
  · have he : z = (e b).start := h
    subst z
    have hv : Valid (e b) (e b).start (one (ld (X b) (.num 0))) ((e b).start.set 0 0).adv :=
      ld_steps lc rfl hx (.num 0) 0
    exact ⟨fun no => no.2 _ _ hv,.num 0,0,rfl,.inl List.nil_prefix⟩
  obtain ⟨_,hv,h⟩ := h
  obtain ⟨fp,v,n,rfl,hfp,load,rfl⟩ := valid_ld lc hv
  obtain rfl := Option.some.inj (hfp.symm.trans hx)
  let a := ((e b).start.set 0 n).adv
  let p := AluOp.apply (.setp (cmp b) 32 false) [n,0]
  let u := (a.set 1 p).adv
  have ha : a.pc = 1 := by change (e b).start.pc + 1 = 1; rw [entry]
  have hu : u.pc = 2 := by change a.pc + 1 = 2; rw [ha]
  nth_rw 1 [←ha] at cmpc
  rw [←hu] at brc
  have test : Forced (e b) a skip u := predicate cmpc (x := n) rfl rfl
  by_cases zero : n % 2^32 = 0
  · let w := {u with pc := next b}
    have branch : Forced (e b) u skip w := by
      refine fixed (told := .all) (pick := .all) brc ?_
      have val : u.val (e b) (.reg 1) = some b.toNat := by
        change some p = _
        cases b <;> simp only [p,cmp,AluOp.apply,Cmp.on,Cmp.test,zero] <;> rfl
      cases b <;> simp [step,Guard.eval,val,Instr.step,skip,w,TState.adv,hu,next,target]
    have pub : Forced (e b) w (one (st (Y b) 1)) w.adv := by
      refine fixed (told := .all) (pick := .all) store ?_
      simp [step,Guard.eval,Instr.step,TState.val,Env.elems_one,hy,one,st]
    let q := (w.adv.set 2 0).adv
    have last : Forced (e b) w.adv skip q :=
      predicate again (x := n) rfl (by simp only [AluOp.apply,Cmp.on,Cmp.test,zero]; rfl)
    have pass : Forced (e b) q skip q.adv := fixed (told := .all) (pick := .all) trap rfl
    have out : Forced (e b) q.adv (one .exit) {q.adv with pc := (e b).code.length} := fixed (told := .all) (pick := .all) exit rfl
    have det : RunBy (Forced (e b)) a [skip,skip,one (st (Y b) 1),skip,skip,one .exit]
        {q.adv with pc := (e b).code.length} := ⟨_,test,_,branch,_,pub,_,last,_,pass,_,out,rfl⟩
    obtain ⟨no,pre⟩ := end_path det (by simp [Exited]) h
    exact ⟨no,v,n,load,.inl ((List.prefix_cons_inj _).mpr pre)⟩
  have nz : n ≠ 0 := by omega
  have silent : ¬Prog.NoStep (e b) z ∧ ∀ r ∈ qs, r = skip := by
    cases b
    · have eq : p = 1 := by simp [p,cmp,AluOp.apply,Cmp.on,Cmp.test]; omega
      have stay : Forced (e false) u skip u := by
        refine fixed (told := .all) (pick := .all) brc ?_
        have val : u.val (e false) (.reg 1) = some 1 := congrArg some eq
        simp [step,Guard.eval,val,Instr.step,skip,target,←hu]
      exact forever stay (k := 1) ⟨_,test,rfl⟩ h
    · let w := u.adv
      have eq : p = 0 := by simp [p,cmp,AluOp.apply,Cmp.on,Cmp.test]; omega
      have go : Forced (e true) u skip w := by
        refine fixed (told := .all) (pick := .all) brc ?_
        have val : u.val (e true) (.reg 1) = some 0 := congrArg some eq
        simp [step,Guard.eval,val,skip,w]
      have here : w.pc = 3 := by change u.pc + 1 = 3; rw [hu]
      have c : (e true).code[w.pc]? = some (none,.bra 3) := by rw [here]; native_decide
      have stay : Forced (e true) w skip w := by
        refine fixed (told := .all) (pick := .all) c ?_
        simp [step,Guard.eval,Instr.step,skip,←here]
      exact forever stay (k := 2) ⟨_,test,_,go,rfl⟩ h
  refine ⟨silent.1,v,n,load,.inr ⟨nz,rfl,?_⟩⟩
  exact List.forall_mem_cons.mpr ⟨.inl rfl,fun r hr => .inr (silent.2 r hr)⟩

theorem no_stuck (b) (rs) : ¬(program b).Stuck rs := by
  rintro ⟨t,s,h,no⟩
  replace no := no.noStep h ((by native_decide : ∀ b, ∀ t : T b, ∀ gi ∈ ((program b).env t).code, gi.2.quiet = true) b t)
  rcases two b t with rfl|rfl
  · exact (path h).1 no
  · exact (peer h).1 no

theorem safe (b) : (program b).Safe := by
  refine StrongWords.safe_of_bound [[X b],[Y b]] 7 (by cases b <;> native_decide)
    (by cases b <;> native_decide) ?_ ?_ ?_
  · intro t qs z run r hr
    rcases two b t with rfl|rfl
    · obtain ⟨_,v,n,_,pre|⟨_,_,all⟩⟩ := path run
      · have mem := pre.subset hr
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [StrongWords.Good,one,skip]
        · exact .load (by simp) _
        · exact .store (by simp) _
        · exact .exit
      rcases all _ hr with rfl|rfl <;> simp [StrongWords.Good,one,skip]
      exact .load (by simp) _
    obtain ⟨_,_,_,_,_,pre⟩ := peer run
    have mem := pre.subset hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> simp [StrongWords.Good,one]
    · exact .load (by simp) _
    · exact .store (by simp) _
    · exact .exit
  · intro rs hr E G hx ha t
    obtain ⟨_,y,m,copy,first,pre⟩ := peer (hr.1 (t1 b)).choose_spec
    rcases two b t with rfl|rfl
    case inr => exact pre.length_le.trans (by decide : 3 ≤ 7)
    obtain ⟨_,v,n,load,pref|⟨nz,head,quiet⟩⟩ := path (hr.1 (t0 b)).choose_spec
    · exact pref.length_le
    exfalso
    apply nz
    refine StrongWords.forwarded_zero (X := X b) (Y := [Y b]) (t0 := t0 b) (t1 := t1 b)
      hx ha load (by simp [ownAt,head,one,ld]; rfl) copy (fun nm => by simp [ownAt,first nm,one,ld]; rfl)
      ?_ (by cases b <;> native_decide) (by cases b <;> native_decide)
      (by cases b <;> native_decide) (by cases b <;> native_decide)
    intro t r mem
    rcases two b t with rfl|rfl
    · rcases quiet r mem with rfl|rfl <;> simp [one,skip]
      exact .inl rfl
    have hm := pre.subset mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl <;> simp [one]
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
  · intro bad
    obtain ⟨rs,bad,_⟩ := bad.first
    exact no_stuck b rs bad

#print axioms safe

end Lachesis.Divergence
