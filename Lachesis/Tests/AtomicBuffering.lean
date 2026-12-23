import Proofs.Kit.Exit
import Proofs.Kit.FaultReach
import Proofs.Kit.Walk
import Proofs.Kit.Param

/-!
# A buffered atomic read and the unique last CTA

Both reads in the T157 variant are RMWs. In the election, reaching the trap requires
two atomic additions to return the same nonzero old count. We need only the first
part of atomicity, that an RMW follows each of its sources in coherence order, to
show the election clean (`Election.clean`). The buffered variant has no ordinary
failure, only a fault cycle through its effects past failures (`Buffered.cycle`).
-/

namespace Lachesis.AtomicBuffering

open Runner Replay

set_option maxHeartbeats 1200000

private def lb := (testOf (include_str
  "../../litmus/memory/lb-relaxed-gpu-atom-feeds-misaligned-shared-store-two-ctas.litmus")).toOption.get
  (by native_decide)
private def ballot := (testOf (include_str
  "../../litmus/memory/last-cta-two-adds-one-winner.litmus")).toOption.get (by native_decide)
private def sample := ballot.root
def election := sample.prog ballot.R.d
/-- The buffered variant, as the search launches it in a run that fails. -/
private def hit := (lb.sample "undefined").get (by native_decide)
def buffered := hit.2.prog lb.R.d

theorem issued : buffered.Undefined := lb.certified hit (by native_decide)

#print axioms issued

private abbrev S := TState Front.Reg
private def one {L : Type} (ev : Ev L) : StepOut L := ⟨[[ev]],[]⟩
private def silent {L : Type} : StepOut L := ⟨[],[]⟩
private def add {L : Type} (fp : List L) (n : Nat) (v : Val) : Ev L :=
  .acc ⟨fp,.rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [n] 4) (some .ret) v⟩

section Local

variable {L : Type} {s z : S} {rs : List (StepOut L)} {e : Env Front.Reg L} {p n : Nat} {fp : List L}

private def atom (p n : Nat) : Instr Front.Reg :=
  .atom (.strong (.relaxed,.relaxed) .gpu) (.sp .global) 4 (.alu (.add 32)) 0 (.imm p) [.imm n]

private theorem ready
    (hc : e.code[e.start.pc]? = some (none, atom p n))
    (hb : e.bytes (.sp .global) 4 4 p = some fp)
    (hn : n < 2^32) :
    Valid e e.start (one (add fp n (.num 0))) (e.start.set 0 0).adv := by
  unfold atom at hc
  refine valid_of (c := (.num 0,0)) hc rfl ?_
  simp [Instr.step, TState.val, hb, AtomOp.arity, AluOp.arity, Loaded, one, add]
  exact hn

private theorem first {r : StepOut L}
    (hc : e.code[e.start.pc]? = some (none, atom p n))
    (hb : e.bytes (.sp .global) 4 4 p = some fp)
    (hn : n < 2^32) (h : Valid e e.start r s) :
    ∃ v m, Loaded 4 v m ∧ r = one (add fp n v) ∧ s = (e.start.set 0 m).adv := by
  unfold atom at hc
  obtain ⟨⟨v,m⟩,h⟩ := valid_line hc h
  simp [Instr.step, Option.bind_eq_some_iff, TState.val, hb, AtomOp.arity, AluOp.arity, Nat.mod_eq_of_lt (show n < 4294967296 from hn)] at h
  exact ⟨v,m,h.1,h.2.1.symm,h.2.2.symm⟩

private theorem done {next : S → StepOut L → S → Prop}
    (g : RunBy next s rs z) (ok : ∀ {s r u}, next s r u → Valid e s r u ∨ Prog.NoStep e s)
    (h : Exited e s) : rs = [] ∧ ¬Prog.NoStep e z := by
  rcases rs with _|⟨r,rs⟩
  · have he : z = s := g
    subst z
    exact ⟨rfl,fun no => no.1 h⟩
  obtain ⟨u,hv,_⟩ := g
  rcases ok hv with hv|hn
  · unfold Valid at hv; rw [h] at hv; exact hv.elim
  · exact (hn.1 h).elim

private theorem finish {next : S → StepOut L → S → Prop}
    (g : RunBy next s rs z) (ok : ∀ {s r u}, next s r u → Valid e s r u ∨ Prog.NoStep e s)
    (hc : e.code[s.pc]? = some (none, .exit)) (hf : s.fault = false) :
    ¬Prog.NoStep e z ∧ ∀ r ∈ rs, r = one .exit := by
  have exit : Valid e s (one .exit) { s with pc := e.code.length } := valid_of (c := ()) hc hf rfl
  rcases rs with _|⟨r,rs⟩
  · have he : z = s := g
    subst z
    exact ⟨fun no => no.2 _ _ exit, by simp⟩
  obtain ⟨u,hv,g⟩ := g
  obtain ⟨rfl,rfl⟩ := valid_exit hc ((ok hv).resolve_right fun no => no.2 _ _ exit)
  obtain ⟨rfl,nz⟩ := done g ok (by simp [Exited])
  exact ⟨nz, by simp [one]⟩

/-- Peel a guard on a deterministic line. -/
private theorem unique {g : Guard Front.Reg} {i : Instr Front.Reg} {c : Choice i}
    {r a : StepOut L} {u : S} (hc : e.code[s.pc]? = some (g,i)) (hu : ∀ d : Choice i, d = c)
    (hs : step e s g i c = some (a,u)) (hv : Valid e s r z) : r = a ∧ z = u := by
  unfold Valid at hv
  rw [hc] at hv
  obtain ⟨d,hd⟩ := hv
  rw [hu d,hs] at hd
  cases hd
  exact ⟨rfl,rfl⟩

private theorem keep {g : Guard Front.Reg} {i : Instr Front.Reg} {c : Choice i}
    {a : StepOut L} {u : S} (h : Run e s rs z) (no : Prog.NoStep e z)
    (hc : e.code[s.pc]? = some (g,i)) (hu : ∀ d : Choice i, d = c)
    (hs : step e s g i c = some (a,u)) : ∃ rest, rs = a :: rest ∧ Run e u rest z := by
  have hv : Valid e s a u := by unfold Valid; rw [hc]; exact ⟨c,hs⟩
  obtain ⟨r,y,q,rfl,hr,ht⟩ := take_step h no hv
  obtain ⟨rfl,rfl⟩ := unique hc hu hs hr
  exact ⟨q,rfl,ht⟩

end Local

namespace Election

private abbrev T := RTh sample
private abbrev L := RLoc sample
private abbrev Rec := StepOut L
private def t0 : T := ⟨0, by native_decide⟩
private def t1 : T := ⟨1, by native_decide⟩
private def a := election.env t0
private def b := election.env t1
private def byte (word : String) (i : Nat) :=
  sample.loc ((locsOf ballot.R.d 400 (domOf ballot)).idxOf (.byte word none i))
private def x := (List.range 4).map (byte "x")
private def y := byte "y" 0
private def addr (word : String) := ((ballot.R.V.vars.find? (·.name == word)).map (·.base)).getD 0
private def flag (v : Val) : Ev L := .acc ⟨[y],.read (.strong .relaxed .gpu) .ret v⟩
private def publish : Ev L := .acc ⟨[y],.write (.strong .relaxed .gpu) 1⟩
private def eqOne : AluOp := .setp .eq 32 false
private def won (e : Env Front.Reg L) (n : Nat) := ((e.start.set 0 n).adv.set 1 (eqOne.apply [n,1])).adv
private def check (n m : Nat) := (((won a n).adv.set 2 m).adv.set 3 (eqOne.apply [m,1])).adv

private theorem threads : ∀ t, t = t0 ∨ t = t1 := by native_decide

variable {rs : List Rec} {s z : S}

private theorem accused (h : Run a a.start rs z) (no : Prog.NoStep a z) :
    z.pc = 5 ∧ z.fault = false ∧ ∃ v n u m, Loaded 4 v n ∧ n ≠ 0 ∧ Loaded 1 u m ∧ m ≠ 0 ∧
      rs = [one (add x 1 v), silent, silent, one (flag u), silent] := by
  have ac : a.code[a.start.pc]? = some (none, atom (addr "x") 1) := by native_decide
  have ax : a.bytes (.sp .global) 4 4 (addr "x") = some x := by native_decide
  obtain ⟨_,_,_,rfl,hv,h⟩ := take_step h no (ready ac ax (by decide))
  obtain ⟨v,n,hx,rfl,rfl⟩ := first ac ax (by decide) hv
  have nz : n ≠ 0 := by
    rintro rfl
    have fw : walk a (a.start.set 0 0).adv 3 = some ([silent,one .exit],none) := by native_decide
    cases ((walk_of fw h).2 no).2
  obtain ⟨qs,rfl,g1⟩ := calc_step h no
    (show a.code[a.entry+1]? = some (none,.alu eqOne 1 [.reg 0,.imm 1]) by native_decide)
  change Run a (won a n) qs z at g1
  have ec : a.code[(won a n).pc]? = some (some (1,false),.exit) := by
    change a.code[a.entry+2]? = _
    native_decide
  let g : Guard Front.Reg := some (1,false)
  have skip : g.eval a (won a n) = some false := by
    have hs : ∃ w, g.eval a (won a n) = some w := ⟨_,rfl⟩
    rcases hs with ⟨_|_,hg⟩
    · exact hg
    have doExit : step a (won a n) g .exit () =
        some (one .exit,{won a n with pc := a.code.length}) := by
      simp [step,hg,Instr.step,one,show (won a n).fault = false from rfl]
    obtain ⟨_,_,h'⟩ := keep g1 no ec (fun _ => rfl) doExit
    exact ((done h' (fun hv => .inl hv) (by simp [Exited])).2 no).elim
  have doSkip : step a (won a n) g .exit () = some (silent,(won a n).adv) := by
    simp [step,skip,silent,show (won a n).fault = false from rfl]
  obtain ⟨_,rfl,g2⟩ := keep g1 no ec (fun _ => rfl) doSkip
  have lc : a.code[(won a n).adv.pc]? =
      some (none,.ld (.strong .relaxed .gpu) (.sp .global) 1 [2] (.imm (addr "y"))) := by
    change a.code[a.entry+3]? = _
    native_decide
  have ay : a.bytes (.sp .global) 1 1 (addr "y") = some [y] := by native_decide
  have can : Valid a (won a n).adv (one (flag (.num 0))) ((won a n).adv.set 2 0).adv := by
    refine valid_of (c := [(.num 0,0)]) lc rfl ?_
    simp [Instr.step,loadStep,Env.elems_one,TState.val,ay,Loaded,one,flag]
  obtain ⟨_,_,_,rfl,hl,g3⟩ := take_step g2 no can
  obtain ⟨fp,u,m,rfl,hy,hu,rfl⟩ := valid_ld lc hl
  have hf : fp = [y] := Option.some.inj (hy.symm.trans ay)
  subst fp
  obtain ⟨last,rfl,g4⟩ := calc_step g3 no
    (show a.code[a.entry+4]? = some (none,.alu eqOne 3 [.reg 2,.imm 1]) by native_decide)
  change Run a (check n m) last z at g4
  have tc : a.code[(check n m).pc]? = some (some (3,true),.trap) := by
    change a.code[a.entry+5]? = _
    native_decide
  let guard : Guard Front.Reg := some (3,true)
  have must : guard.eval a (check n m) ≠ some false := by
    intro disabled
    have off : step a (check n m) guard .trap () = some (silent,(check n m).adv) := by
      simp [step,disabled,silent,show (check n m).fault = false from rfl]
    obtain ⟨_,_,h'⟩ := keep g4 no tc (fun _ => rfl) off
    have fin : a.code[(check n m).adv.pc]? = some (none,.exit) := by
      change a.code[a.entry+6]? = _
      native_decide
    exact (finish h' (fun hv => .inl hv) fin rfl).1 no
  have mz : m ≠ 0 := by rintro rfl; exact must rfl
  have stop : ∀ r s, ¬Valid a (check n m) r s := by
    intro r s hv
    unfold Valid at hv
    rw [tc] at hv
    rcases post_of_step hv with ⟨_,_,h⟩|⟨hh,_⟩
    · contradiction
    exact must hh
  generalize ht : check n m = init at g4 stop
  have empty : ∀ qs, Run a init qs z → qs = [] ∧ z = init := by
    rintro (_|⟨r,qs⟩) hh
    · exact ⟨rfl,hh⟩
    obtain ⟨_,hv,_⟩ := hh
    exact (stop _ _ hv).elim
  obtain ⟨rfl,hend⟩ := empty _ g4
  rw [hend,←ht]
  exact ⟨show a.entry+5 = 5 by native_decide,rfl,v,n,u,m,hx,nz,hu,mz,rfl⟩

private theorem advancing : Prog.Forward a ∧ Prog.Forward b := by native_decide

/-- A zero answer from the flag lets the reading thread exit from any such local state. -/
private theorem zero_flag (pc : s.pc = 3) (ok : s.fault = false) : election.CanExit t0 s := by
  let u := (s.set 2 0).adv
  let v := (u.set 3 0).adv
  have ay : a.bytes (.sp .global) 1 1 (addr "y") = some [y] := by native_decide
  have load : Valid a s (one (flag (.num 0))) u := by
    have lc : a.code[s.pc]? = some (none,.ld (.strong .relaxed .gpu) (.sp .global) 1 [2] (.imm (addr "y"))) :=
      by rw [pc]; native_decide
    refine valid_of (c := [(.num 0,0)]) lc ok ?_
    simp [Instr.step,loadStep,Env.elems_one,TState.val,ay,Loaded,one,flag,u]
  have set : Valid a u silent v := by
    have cc : a.code[u.pc]? = some (none,.alu eqOne 3 [.reg 2,.imm 1]) := by
      change a.code[s.pc+1]? = _
      rw [pc]; native_decide
    refine valid_of (c := 0) cc ok ?_
    simp [Instr.step,TState.val,TState.set,TState.adv,AluOp.gives,AluOp.unspec,AluOp.arity,eqOne,v,u,silent]
    rfl
  have off : Valid a v silent v.adv := by
    have tc : a.code[v.pc]? = some (some (3,true),.trap) := by
      change a.code[s.pc+2]? = _
      rw [pc]; native_decide
    unfold Valid; rw [tc]
    refine ⟨(),?_⟩
    simp [step,Guard.eval,TState.val,v,u,TState.adv,TState.set,ok,silent]
  have ec : a.code[v.adv.pc]? = some (none,.exit) := by
    change a.code[s.pc+3]? = _
    rw [pc]; native_decide
  let z := {v.adv with pc := a.code.length}
  have last : Valid a v.adv (one .exit) z := valid_of (c := ()) ec ok rfl
  exact ⟨[one (flag (.num 0)),silent,silent,one .exit],z,
    ⟨u,load,v,set,v.adv,off,z,last,rfl⟩,by simp [Exited,z,a]⟩

/-- In a path with no possible exit the two nonzero inputs have both been read.
The obstruction can be one step earlier than a missing step. -/
private theorem stopped (h : Run a a.start rs z) (no : ¬election.CanExit t0 z) :
    z.fault = false ∧ (z.pc = 4 ∨ z.pc = 5) ∧
    ∃ v n u m, Loaded 4 v n ∧ n ≠ 0 ∧ Loaded 1 u m ∧ m ≠ 0 ∧
      ∃ rest, rs = [one (add x 1 v),silent,silent,one (flag u)] ++ rest ∧ ∀ r ∈ rest, r = silent := by
  obtain ⟨xs,w,more,bad⟩ := Prog.Forward.failure advancing.1 no
  obtain ⟨pc,ok,v,n,u,m,lv,nz,lu,mz,shape⟩ := accused (h.append more) bad
  have start : a.start.pc = 0 := by native_decide
  have len := congrArg List.length shape
  simp at len
  have ⟨good,hi⟩ := Prog.Forward.length advancing.1 more ok
  have lo := (Prog.Forward.length advancing.1 h good).2
  have tight : z.pc + xs.length = w.pc := by omega
  have passed : 3 < z.pc := by
    by_contra! le
    obtain ⟨_,s,run,at3,ready⟩ := Prog.Forward.visits advancing.1 more ok tight le (by omega : 3 ≤ w.pc)
    obtain ⟨ys,p,hp,endp⟩ := zero_flag at3 ready
    exact no ⟨_,p,run.append hp,endp⟩
  refine ⟨good,by omega,v,n,u,m,lv,nz,lu,mz,?_⟩
  have eq := congrArg (List.take rs.length) shape
  simp only [List.take_left] at eq
  rcases (show rs.length = 4 ∨ rs.length = 5 by omega) with len|len
  · refine ⟨[],?_,by simp⟩
    rw [len] at eq
    exact eq
  · refine ⟨[silent],?_,by simp⟩
    rw [len] at eq
    exact eq

private theorem late_event (s : S) (i : Rec) (u : S) (hp : s.pc = 4 ∨ s.pc = 5) (hv : Valid a s i u) :
    i = silent ∧ u.pc = s.pc + 1 ∧ u.fault = s.fault := by
  rcases hp with hp|hp
  · have sc : a.code[s.pc]? = some (none,.alu eqOne 3 [.reg 2,.imm 1]) := by rw [hp]; native_decide
    obtain ⟨rfl,_,rfl⟩ := valid_alu sc hv
    exact ⟨rfl,rfl,rfl⟩
  have sc : a.code[s.pc]? = some (some (3,true),.trap) := by rw [hp]; native_decide
  unfold Valid at hv
  rw [sc] at hv
  rcases post_of_step hv with ⟨_,_,h⟩|⟨_,rfl,rfl⟩
  · contradiction
  exact ⟨rfl,rfl,rfl⟩

private theorem rest {s : S} (ok : s.fault = false) (hp : s.pc = 4 ∨ s.pc = 5 ∨ s.pc = 6)
    (h : RunBy (fun x i y => Valid a x i y ∨ ¬election.CanExit t0 x ∧ i = silent ∧ Prog.Past a x y) s rs z) :
    ∀ r ∈ rs, r = silent ∨ r = one .exit := by
  induction rs generalizing s with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨u,hv,h⟩ := h
    by_cases pc : s.pc = 6
    · have sc : a.code[s.pc]? = some (none,.exit) := by rw [pc]; native_decide
      let v := {s with pc := a.code.length}
      have he : Exited a v := by simp [Exited,v]
      have can : election.CanExit t0 s :=
        ⟨[one .exit],v,⟨_,valid_of (c := ()) sc ok rfl,rfl⟩,he⟩
      obtain ⟨rfl,rfl⟩ := valid_exit sc (hv.resolve_right fun stop => stop.1 can)
      rcases rs with _|⟨_,_⟩
      · simp [one]
      obtain ⟨_,step,_⟩ := h
      rcases step with valid|bad
      · unfold Valid at valid; rw [show a.code[_]? = _ from he] at valid; exact valid.elim
      exact (bad.1 ⟨[],v,rfl,he⟩).elim
    have range : s.pc = 4 ∨ s.pc = 5 := by omega
    have step : r = silent ∧ u.pc = s.pc + 1 ∧ u.fault = false := by
      rcases hv with hv | ⟨_,hr,eq,pc',_⟩
      · simpa [ok] using late_event s r u range hv
      refine ⟨hr,?_,by rw [eq]; rfl⟩
      rcases pc' with yes|⟨v,i,w,same,valid,after⟩
      · exact yes
      exact after.trans ((late_event v i w (same.symm ▸ range) valid).2.1.trans (by rw [same]))
    intro q mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact .inl step.1
    exact ih step.2.2 (by omega) h q mem

/-- Every prefix of the second CTA progresses. A publication implies a nonzero return. -/
private theorem other (h : Run b b.start rs z) :
    ¬Prog.NoStep b z ∧ ∃ v n, Loaded 4 v n ∧
      (rs = [] ∨ ∃ tail, rs = one (add x 1 v) :: tail ∧
        ∀ r ∈ tail, r = silent ∨ r = one .exit ∨ (r = one publish ∧ n ≠ 0)) := by
  have ac : b.code[b.start.pc]? = some (none,atom (addr "x") 1) := by native_decide
  have ax : b.bytes (.sp .global) 4 4 (addr "x") = some x := by native_decide
  rcases rs with _|⟨r,rs⟩
  · have he : z = b.start := h
    subst z
    exact ⟨fun no => no.2 _ _ (ready ac ax (by decide)), .num 0,0,rfl,.inl rfl⟩
  obtain ⟨_,hv,h⟩ := h
  obtain ⟨v,n,hx,rfl,rfl⟩ := first ac ax (by decide) hv
  suffices ¬Prog.NoStep b z ∧ ∀ r ∈ rs, r = silent ∨ r = one .exit ∨ (r = one publish ∧ n ≠ 0) from
    ⟨this.1,v,n,hx,.inr ⟨rs,rfl,this.2⟩⟩
  by_cases zero : n = 0
  · subst n
    have fw : walk b (b.start.set 0 0).adv 4 = some ([silent,silent,one .exit],none) := by native_decide
    obtain ⟨hp,hz⟩ := walk_of fw h
    exact ⟨(fun h => by cases (hz h).2),fun r hr => by simpa using hp.subset hr⟩
  have cc : b.code[(b.start.set 0 n).adv.pc]? = some (none,.alu eqOne 1 [.reg 0,.imm 1]) := by
    change b.code[b.entry+1]? = _
    native_decide
  rcases rs with _|⟨r,rs⟩
  · have he : z = (b.start.set 0 n).adv := h
    subst z
    have can : Valid b (b.start.set 0 n).adv silent (won b n) := by
      refine valid_of (c := eqOne.apply [n,1]) cc rfl ?_
      simp [Instr.step,TState.val,TState.set,TState.adv,AluOp.gives,AluOp.unspec,
        AluOp.arity,eqOne,won,silent]
    exact ⟨fun no => no.2 _ _ can,by simp⟩
  obtain ⟨_,hv,h⟩ := h
  obtain ⟨rfl,_,rfl⟩ := valid_alu cc hv
  change Run b (won b n) rs z at h
  let ins : Instr Front.Reg := .st (.strong .relaxed .gpu) (.sp .global) 1 (.imm (addr "y")) [.imm 1]
  let q : Guard Front.Reg := some (1,true)
  have sc : b.code[(won b n).pc]? = some (q,ins) := by
    change b.code[b.entry+2]? = _
    native_decide
  have gate : ∃ w, q.eval b (won b n) = some w := ⟨_,rfl⟩
  obtain ⟨w,hw⟩ := gate
  let ev : Rec := if w then one publish else silent
  have bys : b.bytes (.sp .global) 1 1 (addr "y") = some [y] := by native_decide
  have store : step b (won b n) q ins () = some (ev,(won b n).adv) := by
    cases w <;> simp [ev,step,hw,show (won b n).fault = false from rfl,ins,Instr.step,
      Env.elems_one,TState.val,bys,silent,one,publish]
  rcases rs with _|⟨r,rs⟩
  · have he : z = won b n := h
    subst z
    have hv : Valid b (won b n) ev (won b n).adv := by unfold Valid; rw [sc]; exact ⟨(),store⟩
    exact ⟨fun no => no.2 _ _ hv,by simp [silent]⟩
  obtain ⟨_,hv,h⟩ := h
  obtain ⟨rfl,rfl⟩ := unique sc (fun _ => rfl) store hv
  have ec : b.code[(won b n).adv.pc]? = some (none,.exit) := by
    change b.code[b.entry+3]? = _
    native_decide
  obtain ⟨hn,only⟩ := finish h (fun hv => .inl hv) ec rfl
  refine ⟨hn,fun r hr => ?_⟩
  rcases List.mem_cons.mp hr with rfl|hr
  · exact .inl rfl
  rcases List.mem_cons.mp hr with he|hr
  · rw [he]
    cases w <;> simp [ev,zero]
  exact .inr (.inl (only _ hr))

variable {issued : T → List Rec} {E : Type} {G : Exec (ids T Nat Nat L) E}

/-- A nonzero old value needs some byte from a noninitial write. -/
private theorem supplied (he : election.Executes issued G) (ha : G.Admitted)
    {r : E} (hr : G.Reads r) (hi : ¬G.IsInit r) {fp : List L} (hfp : G.fp r = fp)
    (hf : ∀ l ∈ fp, election.init l = .num 0 ∧ (election.space l).bits = 8)
    {m : Nat} (h : Loaded fp.length (G.rv r) m) (nz : m ≠ 0) :
    ∃ w l, G.rf w l r ∧ ¬G.IsInit w := by
  by_contra! none
  obtain ⟨n,hn,eq⟩ := rv_of_inits ha hr hfp 0 none (by
    intro i l v w hl hw
    rw [he.initial_value hw,(hf l (List.mem_of_getElem? hl)).1]
    simp) (fun l hl => by rw [he.space]; exact (hf l hl).2)
  rw [hn] at h
  have hm : m = n % 2 ^ (8 * fp.length) := h
  rw [pow_mul] at hm
  exact nz (hm.trans (eq.trans (by simp)))

private theorem single {i k j : Nat} {x z : Ev L} {t : T} (h : (issued t)[i]? = some (one x))
    (ho : ownAt issued t i k j = some z) : k = 0 ∧ j = 0 ∧ z = x := by
  cases k <;> cases j <;> simp [ownAt,h,one] at ho ⊢
  exact ho.symm

private theorem unique_winner (he : election.Executes issued G) (ha : G.Admitted)
    {v u v' : Val} {n m n' : Nat} (lv : Loaded 4 v n) (nz : n ≠ 0) (lu : Loaded 1 u m) (mz : m ≠ 0)
    (lv' : Loaded 4 v' n') (a0 : ownAt issued t0 0 0 0 = some (add x 1 v))
    (a3 : ownAt issued t0 3 0 0 = some (flag u))
    (units : ∀ t (i : Nat) (r : Rec), (issued t)[i]? = some r → r.unit = [])
    (all : ∀ t i k j e, ownAt issued t i k j = some e →
      (t = t0 ∧ i = 0 ∧ k = 0 ∧ j = 0 ∧ e = add x 1 v) ∨
      (t = t1 ∧ i = 0 ∧ k = 0 ∧ j = 0 ∧ e = add x 1 v') ∨
      e = flag u ∨ e = .exit ∨ (e = publish ∧ n' ≠ 0)) : False := by
  obtain ⟨name,inj,cov,ev,_⟩ := id he
  obtain ⟨r0,n0⟩ := cov (.own t0 0 0 0) (by simp [Prog.evAt,a0])
  have ix := Prog.ev_own ev n0 a0
  obtain ⟨r3,iy⟩ := he.own_event a3
  have xa : ∀ l ∈ x, election.init l = .num 0 ∧ (election.space l).bits = 8 := by native_decide
  have ya : ∀ l ∈ [y], election.init l = .num 0 ∧ (election.space l).bits = 8 := by native_decide
  have disj : y ∉ x := by native_decide
  have old : G.rv r0 = v := by rw [Exec.rv,Exec.acc?,ix]; rfl
  have got : G.rv r3 = u := by rw [Exec.rv,Exec.acc?,iy]; rfl
  have rx : G.Reads r0 := by rw [Exec.Reads,Exec.acc?,ix]; rfl
  have wx : G.Writes r0 := by rw [Exec.Writes,Exec.acc?,ix]; rfl
  have fx : G.fp r0 = x := by rw [Exec.fp,ix]; rfl
  have fy : G.fp r3 = [y] := by rw [Exec.fp,iy]; rfl
  have sz : x.length = 4 := by native_decide
  obtain ⟨w,l,rf,ni⟩ := supplied he ha (by rw [Exec.Reads,Exec.acc?,iy]; rfl)
    (by simp [Exec.IsInit,iy]) fy ya (by rw [got]; exact lu) mz
  have nz' : n' ≠ 0 := by
    obtain ⟨wr,_,win,rin⟩ := ha.wf.rf_wf _ _ _ rf
    have ly : l = y := by simpa [Exec.In,fy] using rin
    subst l
    rcases Prog.name_cases ev units w with ⟨l,_,hw⟩|⟨t,i,k,j,e,_,ho,hw⟩
    · exact (ni ⟨_,_,hw⟩).elim
    rcases all t i k j e ho with ⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩|rfl|rfl|⟨_,hn⟩
    · exact (disj (by rw [Exec.In,Exec.fp,hw] at win; exact win)).elim
    · exact (disj (by rw [Exec.In,Exec.fp,hw] at win; exact win)).elim
    · simp [Exec.Writes,Exec.acc?,hw,flag,Op.mapR,Op.writes] at wr
    · simp [Exec.Writes,Exec.acc?,hw] at wr
    · exact hn
  have source : ∀ r, G.fp r = x → G.Reads r → G.Writes r → ¬G.IsInit r → ∀ p,
      Loaded 4 (G.rv r) p → p ≠ 0 → ∃ w, G.co w r ∧
        (w = r0 ∨ (name w = .own t1 0 0 0 ∧ G.ev w = .own t1 (t1,0) 0 (add x 1 v'))) := by
    intro r fr rr wr ir p ld ne
    obtain ⟨w,l,rf,ni⟩ := supplied he ha rr ir fr xa (by rw [sz]; exact ld) ne
    obtain ⟨write,_,wl,rl⟩ := ha.wf.rf_wf _ _ _ rf
    have lx : l ∈ x := by simpa [Exec.In,fr] using rl
    refine ⟨w,(ha.rmw_source rf wr).1,?_⟩
    rcases Prog.name_cases ev units w with ⟨l,_,hw⟩|⟨t,i,k,j,e,hat,ho,hw⟩
    · exact (ni ⟨_,_,hw⟩).elim
    rcases all t i k j e ho with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|rfl|rfl|⟨rfl,_⟩
    · exact .inl (inj (hat.trans n0.symm))
    · exact .inr ⟨hat,hw⟩
    · simp [Exec.Writes,Exec.acc?,hw,flag,Op.mapR,Op.writes] at write
    · simp [Exec.Writes,Exec.acc?,hw] at write
    · have ly : l = y := by simpa [Exec.In,Exec.fp,hw,publish,Ev.fp] using wl
      exact (disj (ly ▸ lx)).elim
  obtain ⟨r1,before,hr⟩ := source r0 fx rx wx (by simp [Exec.IsInit,ix]) n (old.symm ▸ lv) nz
  rcases hr with rfl|⟨n1,h1⟩
  · exact ha.wf.co_irrefl _ before
  obtain ⟨r,after,hr⟩ := source r1 (by rw [Exec.fp,h1]; rfl) (by rw [Exec.Reads,Exec.acc?,h1]; rfl)
    (by rw [Exec.Writes,Exec.acc?,h1]; rfl) (by simp [Exec.IsInit,h1]) n'
    (by rw [Exec.rv,Exec.acc?,h1]; exact lv') nz'
  rcases hr with rfl|⟨hn,_⟩
  · exact ha.co_cycle before after
  exact ha.wf.co_irrefl r1 (inj (hn.trans n1.symm) ▸ after)

/-- The election keeps a unique last CTA even where a thread with no local exit issues effects past it. -/
theorem clean_exit : ¬election.Obstructed := by
  rintro ⟨pre,⟨t,z,h,no⟩,issued,hp,_,_,E,G,he,ha⟩
  have done : ∀ xs u, Run b b.start xs u → election.CanExit t1 u :=
    fun _ _ r => Prog.Forward.exit advancing.2 (fun _ _ run => (other run).1) r
  rcases threads t with rfl|rfl
  case inr => exact no (done _ _ h)
  obtain ⟨_,_,v,n,u,m,lv,nz,lu,mz,last,shape,final⟩ := stopped h no
  obtain ⟨s,tail,run,eq,crossed⟩ := hp t0
  have suffix : ∀ r ∈ last ++ tail, r = silent ∨ r = one .exit := by
    intro r mem
    rcases List.mem_append.mp mem with before|after
    · exact .inl (final r before)
    rcases crossed with rfl|⟨hno,w,hl⟩
    · simp at after
    obtain ⟨ok,range,_⟩ := stopped run hno
    exact rest ok (by omega) hl r after
  rw [shape,List.append_assoc] at eq
  obtain ⟨q,more,g,eq',alt⟩ := hp t1
  obtain ⟨_,v',n',lv',other⟩ := other g
  obtain rfl := alt.resolve_right (fun h => h.1 (done _ q g))
  rw [List.append_nil] at eq'
  have zero : ownAt issued t0 0 0 0 = some (add x 1 v) := by simp [ownAt,eq,one]
  have three : ownAt issued t0 3 0 0 = some (flag u) := by simp [ownAt,eq,one]
  have records : ∀ t i r, (issued t)[i]? = some r →
      (t = t0 ∧ i = 0 ∧ r = one (add x 1 v)) ∨
      (t = t1 ∧ i = 0 ∧ r = one (add x 1 v')) ∨
      r = one (flag u) ∨ r = silent ∨ r = one .exit ∨ (r = one publish ∧ n' ≠ 0) := by
    intro t i r hr
    rcases threads t with rfl|rfl
    · rw [eq] at hr
      cases i with
      | zero =>
        left; simpa using (Option.some.inj hr).symm
      | succ i =>
        change ([silent,silent,one (flag u)] ++ (last ++ tail))[i]? = some r at hr
        rcases List.mem_append.mp (List.mem_of_getElem? hr) with hr|hr
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
          rcases hr with rfl|rfl|rfl <;> simp
        rcases suffix r hr with rfl|rfl <;> simp
    · rw [eq'] at hr
      rcases other with none|⟨xs,more,sub⟩
      · simp [none] at hr
      rw [more] at hr
      cases i with
      | zero =>
        right; left; simpa using (Option.some.inj hr).symm
      | succ i =>
        change xs[i]? = some r at hr
        exact .inr (.inr (.inr (sub r (List.mem_of_getElem? hr))))
  refine unique_winner he ha lv nz lu mz lv' zero three ?_ ?_
  · intro t i r hr
    rcases records t i r hr with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|rfl|rfl|rfl|⟨rfl,_⟩ <;> rfl
  intro t i k j e ho
  have hx := ho
  simp only [ownAt,Option.bind_eq_some_iff] at hx
  obtain ⟨r,hr,_,hk,_⟩ := hx
  rcases records t i r hr with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|rfl|rfl|rfl|⟨rfl,hn⟩
  · obtain ⟨rfl,rfl,rfl⟩ := single hr ho
    exact .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
  · obtain ⟨rfl,rfl,rfl⟩ := single hr ho
    exact .inr (.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)
  · exact .inr (.inr (.inl (single hr ho).2.2))
  · simp [silent] at hk
  · exact .inr (.inr (.inr (.inl (single hr ho).2.2)))
  · exact .inr (.inr (.inr (.inr ⟨(single hr ho).2.2,hn⟩)))

theorem clean : ¬election.Undefined := fun bad => clean_exit bad.obstructed

#print axioms clean_exit
#print axioms clean

end Election
/-! ## Without the early store neither RMW could return a nonzero byte. -/

namespace Buffered

private abbrev root := hit.2
private abbrev T := RTh root
private abbrev L := RLoc root
private abbrev Rec := StepOut L
private def t0 : T := ⟨0,by native_decide⟩
private def t1 : T := ⟨1,by native_decide⟩
private def a := buffered.env t0
private def b := buffered.env t1
private def word (s : String) := (List.range 4).map fun i =>
  root.loc ((locsOf lb.R.d 400 (domOf lb)).idxOf (.byte s none i))
private def x := word "x"
private def y := word "y"
private def addr (word : String) := ((lb.R.V.vars.find? (·.name == word)).map (·.base)).getD 0
private def store (fp : List L) (n : Nat) : Ev L :=
  .acc ⟨fp,.write (.strong .relaxed .gpu) (n % 2^32)⟩

variable {e : Env Front.Reg L} {s z : S} {rs : List Rec}

private theorem send {p d n : Nat} {fp : List L} (g : Run e s rs z)
    (hc : e.code[s.pc]? = some (none,.st (.strong .relaxed .gpu) (.sp .global) 4 (.imm p) [.reg d]))
    (ec : e.code[s.adv.pc]? = some (none,.exit))
    (hb : e.bytes (.sp .global) 4 4 p = some fp) (reg : s.regs d = some n) (hf : s.fault = false) :
    ¬Prog.NoStep e z ∧ ∀ r ∈ rs, r = one (store fp n) ∨ r = one .exit := by
  rcases rs with _|⟨r,rs⟩
  · have he : z = s := g
    subst z
    have valid : Valid e s (one (store fp n)) s.adv := by
      refine valid_of (c := ()) hc hf ?_
      simp [Instr.step,TState.val,reg,Env.elems_one,hb,store,one]
    exact ⟨fun h => h.2 _ _ valid,by simp⟩
  obtain ⟨u,hv,g⟩ := g
  obtain ⟨f,rfl,eq,rfl⟩ := valid_st hc hv
  obtain rfl := Option.some.inj (eq.symm.trans hb)
  rw [num_reg reg]
  obtain ⟨hn,only⟩ := finish g (fun h => .inl h) ec hf
  exact ⟨hn, fun r hr => (List.mem_cons.mp hr).imp_right (only r)⟩

private theorem peer (g : Run b b.start rs z) :
    ¬Prog.NoStep b z ∧ ∃ u m, Loaded 4 u m ∧
      (rs = [] ∧ m = 0 ∨ ∃ tail, rs = one (add y 0 u) :: tail ∧
        ∀ r ∈ tail, r = one (store x m) ∨ r = one .exit) := by
  have hc : b.code[b.start.pc]? = some (none, atom (addr "y") 0) := by native_decide
  have hb : b.bytes (.sp .global) 4 4 (addr "y") = some y := by native_decide
  rcases rs with _|⟨r,rs⟩
  · have hz : z = b.start := g
    subst z
    exact ⟨fun h => h.2 _ _ (ready hc hb (by decide)), .num 0,0,rfl,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨_,hv,g⟩ := g
  obtain ⟨u,m,load,rfl,rfl⟩ := first hc hb (by decide) hv
  obtain ⟨hz,only⟩ := send (p := addr "x") (d := 0) (fp := x) (n := m) g
    (by change b.code[b.entry+1]? = _; native_decide)
    (by change b.code[b.entry+2]? = _; native_decide) (by native_decide) rfl rfl
  exact ⟨hz,u,m,load,.inr ⟨rs,rfl,only⟩⟩

private theorem blocked (g : Run a a.start rs z) (hz : Prog.NoStep a z) :
    ∃ v n, Loaded 4 v n ∧ n ≠ 0 ∧ rs = [one (add x 0 v), silent, silent, silent] := by
  have hc : a.code[a.start.pc]? = some (none,atom (addr "x") 0) := by native_decide
  have hb : a.bytes (.sp .global) 4 4 (addr "x") = some x := by native_decide
  obtain ⟨_,_,_,rfl,hv,g0⟩ := take_step g hz (ready hc hb (by decide))
  obtain ⟨v,n,load,rfl,rfl⟩ := first hc hb (by decide) hv
  have nz : n ≠ 0 := by
    rintro rfl
    exact progress_of (show progress a (a.start.set 0 0).adv 10 = true by native_decide) g0 hz
  obtain ⟨_,rfl,g1⟩ := calc_step g0 hz
    (show a.code[a.entry+1]? = some (none,.alu .mov 1 [.shared Front.sharedBase]) by native_decide)
  obtain ⟨_,rfl,g2⟩ := calc_step g1 hz
    (show a.code[a.entry+2]? = some (none,.alu (.add 32) 2 [.reg 1,.reg 0]) by native_decide)
  obtain ⟨tail,rfl,g3⟩ := calc_step g2 hz
    (show a.code[a.entry+3]? = some (none,.alu .mov 3 [.imm 0]) by native_decide)
  rcases tail with _|⟨r,tail⟩
  · exact ⟨v,n,load,nz,rfl⟩
  obtain ⟨_,hv,g4⟩ := g3
  have hs : a.code[a.entry+4]? = some (none,.st .weak (.sp .shared) 4 (.disp 2 32 0) [.reg 3]) := by native_decide
  obtain ⟨_,_,_,rfl⟩ := valid_st hs hv
  obtain ⟨_,rfl,g5⟩ := calc_step g4 hz
    (show a.code[a.entry+5]? = some (none,.alu .mov 4 [.imm 1]) by native_decide)
  exact ((send (p := addr "y") (d := 4) (fp := y) (n := 1) g5
    (by change a.code[a.entry+6]? = _; native_decide)
    (by change a.code[a.entry+7]? = _; native_decide) (by native_decide) rfl rfl).1 hz).elim

variable {runs : T → List Rec} {E : Type} {G : Exec (ids T Nat Nat L) E}

/-- All bytes supplied to the read are zero, whether by an initial value or by a copy. -/
private theorem zero (hx : buffered.Executes runs G) (ha : G.Admitted) {r : E} {t : T}
    {fp : List L} {v : Val} (he : G.ev r = .own t (t,0) 0 (add fp 0 v))
    (sz : fp.length = 4) (sp : ∀ l ∈ fp, (buffered.space l).bits = 8)
    (src : ∀ w l, G.rf w l r → G.wv w = .num 0) {n : Nat} (load : Loaded 4 v n) : n = 0 := by
  have hr : G.Reads r := by rw [Exec.Reads,Exec.acc?,he]; rfl
  have hi : ¬G.IsInit r := by simp [Exec.IsInit,he]
  have eq : G.fp r = fp := by rw [Exec.fp,he]; rfl
  have val : G.rv r = v := by rw [Exec.rv,Exec.acc?,he]; rfl
  rcases ha.wf.rv_wf r hr with ⟨ho,a,l,rf,hv⟩ | ⟨⟨m,hm,_⟩,bytes⟩
  · rw [hv,src a l rf] at ho; cases ho
  rw [←val,hm] at load
  have mod := mod_of_bytes m 0 4 (by
    intro i le
    rw [←sz] at le
    obtain ⟨w,rf⟩ := ha.wf.rf_total r fp[i] hr (by simp [Exec.In,eq])
    have mem : fp[i] ∈ G.fp w := (ha.wf.rf_wf _ _ _ rf).2.2.1
    obtain ⟨j,leq,hj⟩ := List.getElem_of_mem mem
    have pos : (G.fp w)[j]? = some fp[i] := by rw [List.getElem?_eq_getElem leq,hj]
    have hs : (G.space fp[i]).bits = 8 := by rw [hx.space]; exact sp _ (List.getElem_mem _)
    have hb := (bytes w fp[i] rf).2 i j 0 (by rw [eq]; exact List.getElem?_eq_getElem le) pos
      (by rw [src w _ rf,hs,part_eight]; simp)
    rw [hs,hm,part_eight] at hb
    simpa using Option.some.inj hb)
  exact (show n = m % 256^4 from load).trans (mod.trans (by simp))

/-- The atomics are both value-returning. Keeping their complete memory semantics
and stopping at the failure loses the only possible source of a nonzero copy. -/
theorem ordinary : ¬buffered.OrdinaryFailure := by
  rintro ⟨runs,hr,⟨t,z,g,hz⟩,E,G,hx,ha⟩
  have threads : ∀ t, t = t0 ∨ t = t1 := by native_decide
  rcases threads t with rfl|rfl
  case inr => exact (peer g).1 hz
  obtain ⟨v,n,load,nz,h0⟩ := blocked g hz
  obtain ⟨_,u,m,copy,h1⟩ := peer (hr.1 t1).choose_spec
  obtain ⟨name,inj,cov,ev,_⟩ := id hx
  have units : ∀ t (i : Nat) (r : Rec), (runs t)[i]? = some r → r.unit = [] := by
    intro t i r h
    have mem := List.mem_of_getElem? h
    rcases threads t with rfl|rfl
    · simp [h0] at mem
      rcases mem with rfl|rfl <;> rfl
    rcases h1 with ⟨e,_⟩|⟨tail,e,only⟩
    · simp [e] at mem
    rw [e] at mem
    rcases List.mem_cons.mp mem with rfl|hm
    · rfl
    rcases only r hm with rfl|rfl <;> rfl
  have src (w : E) (hw : G.Writes w) :
      (∃ l, G.ev w = .init l (buffered.init l)) ∨
      (name w = .own t0 0 0 0 ∧ G.fp w = x) ∨
      (name w = .own t1 0 0 0 ∧ G.fp w = y) ∨
      (G.fp w = x ∧ G.wv w = .num (m % 2^32)) := by
    rcases Prog.name_cases ev units w with ⟨l,_,hi⟩|⟨t,i,k,j,f,hw',ho,he⟩
    · exact .inl ⟨l,hi⟩
    simp only [ownAt,Option.bind_eq_some_iff] at ho
    obtain ⟨r,hr,s,hs,hj⟩ := ho
    have atom {t' : T} {fp : List L} {v : Val} (ht : t = t') (hi : i = 0)
        (heq : r = one (add fp 0 v)) : name w = .own t' 0 0 0 ∧ G.fp w = fp := by
      subst t' i r
      cases k <;> cases j <;> simp [one] at hs
      all_goals subst s; simp at hj
      subst f
      exact ⟨hw',by rw [Exec.fp,he]; rfl⟩
    rcases threads t with rfl|rfl
    · rw [h0] at hr
      cases i with
      | zero =>
        exact .inr (.inl (atom rfl rfl (Option.some.inj hr).symm))
      | succ i =>
        have hm : r ∈ [silent,silent,silent] := List.mem_of_getElem? hr
        simp at hm
        subst r; simp [silent] at hs
    rcases h1 with ⟨e,_⟩|⟨tail,e,only⟩
    · simp [e] at hr
    rw [e] at hr
    cases i with
    | zero => exact .inr (.inr (.inl (atom rfl rfl (Option.some.inj hr).symm)))
    | succ i =>
      change tail[i]? = some r at hr
      rcases only r (List.mem_of_getElem? hr) with rfl|rfl <;> cases k <;> simp [one] at hs
      all_goals subst s; cases j <;> simp at hj
      all_goals subst f
      · exact .inr (.inr (.inr ⟨by rw [Exec.fp,he]; rfl, by rw [Exec.wv,Exec.acc?,he]; rfl⟩))
      · simp [Exec.Writes,Exec.acc?,he] at hw
  have sep : ∀ l ∈ x, l ∉ y := by native_decide
  have ini : ∀ l ∈ x ++ y, buffered.init l = .num 0 := by native_decide
  have m0 : m = 0 := by
    rcases h1 with ⟨_,zero⟩|⟨tail,shape,_⟩
    · exact zero
    have sy : ownAt runs t1 0 0 0 = some (add y 0 u) := by simp [ownAt,shape,one]
    obtain ⟨r,nr⟩ := cov (.own t1 0 0 0) (by simp [Prog.evAt,sy])
    have he := Prog.ev_own ev nr sy
    refine zero hx ha he (by native_decide) (by native_decide) ?_ copy
    intro w l rf
    obtain ⟨hw,_,wl,rl⟩ := ha.wf.rf_wf _ _ _ rf
    have ly : l ∈ y := by rw [Exec.In,Exec.fp,he] at rl; exact rl
    rcases src w hw with ⟨a,hw'⟩|⟨_,fp⟩|⟨same,_⟩|⟨fp,_⟩
    · have eq : l = a := by simpa [Exec.In,Exec.fp,hw'] using wl
      subst a
      rw [Exec.wv,hw']; exact ini _ (List.mem_append_right _ ly)
    · exact (sep _ (by simpa [Exec.In,fp] using wl) ly).elim
    · exact (ha.rf_self (inj (same.trans nr.symm) ▸ rf) (by simp [Exec.IsInit,he])).elim
    exact (sep _ (by simpa [Exec.In,fp] using wl) ly).elim
  have sx : ownAt runs t0 0 0 0 = some (add x 0 v) := by simp [ownAt,h0,one]
  obtain ⟨r,nr⟩ := cov (.own t0 0 0 0) (by simp [Prog.evAt,sx])
  have he := Prog.ev_own ev nr sx
  refine nz (zero hx ha he (by native_decide) (by native_decide) ?_ load)
  intro w l rf
  obtain ⟨hw,_,wl,rl⟩ := ha.wf.rf_wf _ _ _ rf
  have lx : l ∈ x := by rw [Exec.In,Exec.fp,he] at rl; exact rl
  rcases src w hw with ⟨a,hw'⟩|⟨same,_⟩|⟨_,fp⟩|⟨_,val⟩
  · have eq : l = a := by simpa [Exec.In,Exec.fp,hw'] using wl
    subst a
    rw [Exec.wv,hw']; exact ini _ (List.mem_append_left _ lx)
  · exact (ha.rf_self (inj (same.trans nr.symm) ▸ rf) (by simp [Exec.IsInit,he])).elim
  · exact (sep _ lx (by simpa [Exec.In,fp] using wl)).elim
  simpa [m0] using val

theorem cycle : buffered.FaultCycle := issued.ordinary_or_cycle.resolve_left ordinary

#print axioms ordinary
#print axioms cycle

end Buffered

end Lachesis.AtomicBuffering
