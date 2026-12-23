import Proofs.Kit.Walk
import Proofs.Kit.Events

/-!
# Two pairs of ordered reads of monotone flags

A trap requires both pairs to go backwards. Two reads of a monotone flag in program
order never do (`monotone`), so the program is not undefined (`clean`).
-/

namespace Lachesis.FlagChain

open Runner Replay

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

private def file := (testOf (include_str
  "../../litmus/memory/relaxed-monotone-flags-second-pair-after-first-inversion.litmus")).toOption.get
  (by native_decide)
private def sample := file.root
def program := sample.prog file.R.d

private abbrev T := RTh sample
private abbrev L := RLoc sample
private abbrev Rec := StepOut L
private abbrev S := TState Front.Reg
private def t0 : T := ⟨0, by native_decide⟩
private def t1 : T := ⟨1, by native_decide⟩
private def a := program.env t0
private def word (b : Bool) := if b then "z" else "x"
private def byte (b : Bool) := sample.loc ((locsOf file.R.d 400 (domOf file)).idxOf (.byte (word b) none 0))
private def addr (b : Bool) := ((file.R.V.vars.find? (·.name == word b)).map (·.base)).getD 0
private def load (b : Bool) (d : Nat) : Instr Front.Reg :=
  .ld (.strong .relaxed .gpu) (.sp .global) 1 [d] (.imm (addr b))
private def store (b : Bool) : Instr Front.Reg :=
  .st (.strong .relaxed .gpu) (.sp .global) 1 (.imm (addr b)) [.imm 1]
private def ld (l : L) (v : Val) : Ev L := .acc ⟨[l],.read (.strong .relaxed .gpu) .ret v⟩
private def st (l : L) : Ev L := .acc ⟨[l],.write (.strong .relaxed .gpu) 1⟩
private def one (x : Ev L) : Rec := ⟨[[x]],[]⟩
private def gt : AluOp := .setp .gt 32 false

private def Falls (rs : List Rec) (b : Bool) (i : Nat) : Prop :=
  ∃ v n u m, Loaded 1 v n ∧ Loaded 1 u m ∧ gt.apply [n,m] ≠ 0 ∧
    rs[i]? = some (one (ld (byte b) v)) ∧ rs[i+1]? = some (one (ld (byte b) u))

private inductive Good : Rec → Prop
  | silent : Good ⟨[],[]⟩
  | quit : Good (one .exit)
  | read (l v) : Good (one (ld l v))
  | write (l) : Good (one (st l))

private def simple (t : T) (g : Guard Front.Reg) (i : Instr Front.Reg) : Bool :=
  match i with
  | .ld .. | .st .. => decide (∃ b, ((g,i) = (none,store b) ∨ ∃ d : Fin 6, (g,i) = (none,load b d.val)) ∧
      (program.env t).bytes (.sp .global) 1 1 (addr b) = some [byte b])
  | .alu .. | .exit | .trap => true
  | _ => false

private theorem good {t : T} {s z : S} {r : Rec} (h : Valid (program.env t) s r z) : Good r := by
  have body : ∀ t, ((program.env t).code.all fun x => simple t x.1 x.2) = true := by native_decide
  have h0 := h
  unfold Valid at h
  split at h
  next g i hc =>
    have hi : simple t g i = true := List.all_eq_true.mp (body t) _ (List.mem_of_getElem? hc)
    rcases post_of_step h with ⟨_,c,hv⟩ | ⟨_,rfl,_⟩
    · cases i <;> try contradiction
      case ld =>
        simp only [simple,decide_eq_true_eq] at hi
        obtain ⟨b,hb,hu⟩ := hi
        obtain ⟨d,hd⟩ := hb.resolve_left (by simp [store])
        rw [hd] at hc
        obtain ⟨fp,v,n,rfl,hfp,_⟩ := valid_ld hc h0
        have : fp = [byte b] := Option.some.inj (hfp.symm.trans hu)
        subst fp
        exact .read _ _
      case st =>
        simp only [simple,decide_eq_true_eq] at hi
        obtain ⟨b,hb,hu⟩ := hi
        rw [hb.resolve_right (by simp [load])] at hc
        obtain ⟨fp,rfl,hfp,_⟩ := valid_st hc h0
        have : fp = [byte b] := Option.some.inj (hfp.symm.trans hu)
        subst fp
        exact .write _
      case alu =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨_,_,_,_,h⟩ := hv
        cases h
        exact .silent
      case exit => cases hv; exact .quit
    · exact .silent
  next => contradiction

private theorem all_good {t : T} {s z : S} {rs : List Rec} {next : S → Rec → S → Prop}
    (h : RunBy next s rs z) (ok : ∀ {s r z}, next s r z → Valid (program.env t) s r z ∨ r = ⟨[],[]⟩) :
    ∀ r ∈ rs, Good r := by
  induction rs generalizing s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨v,hv,hr⟩ := h
    intro r hm
    rcases List.mem_cons.mp hm with rfl|hm
    · rcases ok hv with hv|eq
      · exact good hv
      · rw [eq]; exact .silent
    · exact ih hr _ hm

variable {E : Type} {runs : T → List Rec} {G : Exec (ids T Nat Nat L) E}

/-- All noninitial memory events at a flag are morally strong with one another.
The only write value at such an event is one. -/
private theorem property (hx : program.Executes runs G) (all : ∀ t, ∀ r ∈ runs t, Good r) {e : E} {l : L}
    (ni : ¬G.IsInit e) (hl : G.In e l) :
    G.fp e = [l] ∧ G.scope? e = some .gpu ∧ G.proxy e = .generic ∧ (G.Writes e → G.wv e = .num 1) := by
  obtain ⟨name,_,_,hn,_⟩ := hx
  have units : ∀ t (i : Nat) (r : Rec), (runs t)[i]? = some r → r.unit = [] := by
    intro t i r h
    cases all t r (List.mem_of_getElem? h) <;> rfl
  rcases Prog.name_cases hn units e with ⟨l,_,hv⟩|⟨t,i,k,j,x,_,ho,hv⟩
  · exact (ni ⟨_,_,hv⟩).elim
  simp only [ownAt,Option.bind_eq_some_iff] at ho
  obtain ⟨r,hr,es,hs,hj⟩ := ho
  have mem : x ∈ r.own.flatten := List.mem_flatten.mpr ⟨es,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  cases all t _ (List.mem_of_getElem? hr) <;> simp [one] at mem
  all_goals subst x; simp [Exec.In,Exec.fp,hv,Ev.fp,ld,st] at hl
  all_goals subst l; simp [Exec.fp,Exec.scope?,Exec.proxy,Exec.acc?,Exec.Writes,Exec.wv,hv,ld,st,
    Ev.fp,Op.scope?,Op.mapR,Op.writes]

private theorem monotone (hx : program.Executes runs G) (ha : G.Admitted)
    (all : ∀ t, ∀ r ∈ runs t, Good r) (b : Bool) (i : Nat) : ¬Falls (runs t0) b i := by
  rintro ⟨v,n,u,m,hn,hm,dec,h₁,h₂⟩
  obtain ⟨x,hx'⟩ := hx.own_event (t := t0) (i := i) (k := 0) (j := 0) (x := ld (byte b) v)
    (by simp [ownAt,h₁,one])
  obtain ⟨y,hy'⟩ := hx.own_event (t := t0) (i := i+1) (k := 0) (j := 0) (x := ld (byte b) u)
    (by simp [ownAt,h₂,one])
  let S := fun r => G.IsMemOp r ∧ ¬G.IsInit r ∧ G.In r (byte b)
  have read {r : E} {p : Nat} {v : Val} (hr : G.ev r = .own t0 (t0,p) 0 (ld (byte b) v)) :
      S r ∧ ¬G.Writes r := by
    refine ⟨⟨.inl ?_,by simp [Exec.IsInit,hr],?_⟩,?_⟩
    · rw [Exec.Reads,Exec.acc?,hr]; rfl
    · rw [Exec.In,Exec.fp,hr]; exact List.mem_cons_self
    · simp [Exec.Writes,Exec.acc?,hr,ld,Op.mapR,Op.writes]
  have src {r : E} {p n : Nat} {v : Val} (hr : G.ev r = .own t0 (t0,p) 0 (ld (byte b) v))
      (val : Loaded 1 v n) :
      (n = 0 ∧ ∃ w, G.rf w (byte b) r ∧ G.IsInit w) ∨ (n = 1 ∧ ∃ w, G.rf w (byte b) r ∧ S w) := by
    obtain ⟨⟨rd,ni,atB⟩,nw⟩ := read hr
    have rr := rd.resolve_right nw
    obtain ⟨w,rf⟩ := ha.wf.rf_total r _ rr atB
    obtain ⟨wr,_,wl,_⟩ := ha.wf.rf_wf _ _ _ rf
    have fr : G.fp r = [byte b] := by rw [Exec.fp,hr]; rfl
    have bits : ∀ b, program.init (byte b) = .num 0 ∧ (program.space (byte b)).bits = 8 := by native_decide
    have same (j : Nat) (lt : j < 256) (eq : G.wv w = .num j) (fp : G.fp w = [byte b]) : n = j := by
      have h := ha.rv_eq rr (w := w) (by simpa [Exec.In,fr] using rf) (fp.trans fr.symm)
        (.inr ⟨j,8,eq,by simpa [fr,hx.space] using (bits b).2,by rw [fr]; exact lt⟩)
      have hv : G.rv r = v := by rw [Exec.rv,Exec.acc?,hr]; rfl
      rw [hv,eq] at h
      rw [h] at val
      exact Eq.trans val (Nat.mod_eq_of_lt lt)
    by_cases init : G.IsInit w
    · left
      refine ⟨?_,w,rf,init⟩
      obtain ⟨l,k,h⟩ := init
      have he : byte b = l := by simpa [Exec.In,Exec.fp,h] using wl
      subst l
      exact same _ (by decide) (by rw [Exec.wv,h,hx.initial_value h,(bits b).1]) (by rw [Exec.fp,h])
    · obtain ⟨fp,_,_,ans⟩ := property hx all init wl
      exact .inr ⟨same _ (by decide) (ans wr) fp,w,rf,.inr wr,init,wl⟩
  obtain ⟨sx,_⟩ := read hx'
  obtain ⟨sy,ny⟩ := read hy'
  rcases src hx' hn with ⟨rfl,_⟩|⟨rfl,w,wx,sw⟩ <;> rcases src hy' hm with ⟨rfl,v,vf,vi⟩|⟨rfl,_⟩ <;>
    try exact dec rfl
  have ms : ∀ a b, S a → S b → G.MorallyStrong a b := by
    intro e f he hf
    obtain ⟨fe,se,pe,_⟩ := property hx all he.2.1 he.2.2
    obtain ⟨ff,sf,pf,_⟩ := property hx all hf.2.1 hf.2.2
    refine ⟨.inr ?_,pe.trans pf.symm,fun _ _ => ?_⟩
    · simp [se,sf,Exec.ScopeIncludes]
    · exact ⟨by simp [Exec.SameFp,Exec.In,fe,ff],by simp⟩
  obtain ⟨ww,_,hw,_⟩ := ha.wf.rf_wf _ _ _ wx
  obtain ⟨_,_,hv,_⟩ := ha.wf.rf_wf _ _ _ vf
  have co := ha.wf.co_init v w vi ww ⟨_,hv,hw⟩ (fun h => sw.2.1 (h ▸ vi))
  have po : G.po x y := by
    obtain ⟨_,_,_,_,ro,_⟩ := hx
    exact ⟨_,_,_,_,_,_,_,hx',hy',.inl (by rw [ro]; exact ⟨rfl,Nat.lt_succ_self _⟩)⟩
  apply ha.scPerLoc {e | S e} (fun a b => .inl (ms a b a.property b.property)) ⟨w,sw⟩
  exact .tail (b := ⟨y,sy⟩) (.tail (b := ⟨x,sx⟩) (.single (.inr (.inl ⟨_,wx⟩))) (.inl po))
    (.inr (.inr (.inr ⟨_,_,vf,hw,fun (h : y = w) => ny (h.symm ▸ ww),co⟩)))

variable {s z : S} {rs : List Rec}

private theorem proceed (h : Run a s rs z) {n : Nat} (why : n < rs.length ∨ Prog.NoStep a z) {r u}
    (can : Valid a s r u) :
    ∃ y q qs, rs = q :: qs ∧ Valid a s q y ∧ Run a y qs z := by
  cases rs with
  | nil =>
    have hz : z = s := h
    have no := why.resolve_left (by simp)
    exact (no.2 _ _ (hz.symm ▸ can)).elim
  | cons r rs =>
    obtain ⟨u,hv,hr⟩ := h
    exact ⟨u,r,rs,rfl,hv,hr⟩

private theorem fetch (h : Run a s rs z) {i : Nat} (why : i < rs.length ∨ Prog.NoStep a z)
    {b : Bool} {d : Nat} (hc : a.code[s.pc]? = some (none,load b d)) (hf : s.fault = false := by rfl) :
    ∃ v n qs, Loaded 1 v n ∧ rs = one (ld (byte b) v) :: qs ∧ Run a (s.set d n).adv qs z := by
  have hb : ∀ b, a.bytes (.sp .global) 1 1 (addr b) = some [byte b] := by native_decide
  have can : Valid a s (one (ld (byte b) (.num 0))) (s.set d 0).adv := by
    unfold load at hc
    refine valid_of (c := [(.num 0,0)]) hc hf ?_
    simp [Instr.step,loadStep,Env.elems_one,TState.val,hb,Loaded,one,ld]
  obtain ⟨_,_,qs,rfl,hv,hr⟩ := proceed h why can
  obtain ⟨fp,v,n,rfl,hfp,hn,rfl⟩ := valid_ld hc hv
  have : fp = [byte b] := Option.some.inj (hfp.symm.trans (hb b))
  subst fp
  exact ⟨v,n,qs,hn,rfl,hr⟩

private def after (n m : Nat) :=
  (((a.start.set 0 n).adv.set 1 m).adv.set 2 (gt.apply [n,m])).adv
private theorem first (h : Run a a.start rs z) (why : 4 < rs.length ∨ Prog.NoStep a z) :
    Falls rs false 0 := by
  obtain ⟨v,n,_,hn,rfl,h1⟩ := fetch h why
    (show a.code[a.entry]? = some (none,load false 0) by native_decide)
  simp only [List.length_cons,Nat.succ_lt_succ_iff] at why
  obtain ⟨u,m,_,hm,rfl,h2⟩ := fetch h1 why
    (show a.code[a.entry + 1]? = some (none,load false 1) by native_decide)
  have ac : a.code[a.entry + 2]? = some (none,.alu gt 2 [.reg 0,.reg 1]) := by native_decide
  have inc : Valid a ((a.start.set 0 n).adv.set 1 m).adv ⟨[],[]⟩ (after n m) :=
    valid_of (c := gt.apply [n,m]) ac rfl (by
      have read : [.reg 0,.reg 1].mapM (((a.start.set 0 n).adv.set 1 m).adv.val a) = some [n,m] := rfl
      rw [Instr.step,read]
      simp [AluOp.gives,show gt.unspec [n,m] = none from rfl,show gt.arity = 2 from rfl,after])
  simp only [List.length_cons,Nat.succ_lt_succ_iff] at why
  obtain ⟨_,_,rest,rfl,hv,h3⟩ := proceed h2 why inc
  simp only [List.length_cons,Nat.succ_lt_succ_iff] at why
  obtain ⟨rfl,_,rfl⟩ := valid_alu ac hv
  change Run a (after n m) rest z at h3
  have ec : a.code[(after n m).pc]? = some (some (2,false),.exit) := by
    change a.code[a.entry + 3]? = _
    native_decide
  have ec' : Guard.eval a (after n m) (some (2,false)) = some ((gt.apply [n,m] != 0) == false) := rfl
  have go {r u} (hs : step a (after n m) (some (2,false)) .exit () = some (r,u)) :
      ∃ qs, rest = r :: qs ∧ Run a u qs z := by
    obtain ⟨_,_,qs,heq,hv,g⟩ := proceed h3 why (show Valid a (after n m) r u by
      unfold Valid; rw [ec]; exact ⟨(),hs⟩)
    unfold Valid at hv
    rw [ec] at hv
    obtain ⟨⟨⟩,he⟩ := hv
    rw [hs] at he
    cases he
    exact ⟨_,heq,g⟩
  by_cases eq : gt.apply [n,m] = 0
  · obtain ⟨_,rfl,g⟩ := go (r := one .exit) (u := {after n m with pc := a.code.length})
      (by simp [step,ec',eq,show (after n m).fault = false from rfl,Instr.step,one])
    obtain ⟨rfl,rfl⟩ := run_exited g (by simp [Exited])
    exact (why.resolve_left (by simp)).1 (by simp [Exited]) |>.elim
  obtain ⟨_,rfl,_⟩ := go (r := ⟨[],[]⟩) (u := (after n m).adv)
    (by simp [step,ec',eq,show (after n m).fault = false from rfl])
  exact ⟨v,n,u,m,hn,hm,eq,rfl,rfl⟩

private theorem fault_at_zero (hs : program.Stuck runs) : Falls (runs t0) false 0 := by
  obtain ⟨t,s,h,no⟩ := hs
  have cases' : ∀ t, t = t0 ∨ t = t1 := by native_decide
  rcases cases' t with eq|eq <;> subst t
  · exact first h (.inr no)
  have hp : progress (program.env t1) (program.env t1).start 3 := by native_decide
  exact (progress_of hp h no).elim

theorem clean : ¬program.Undefined := by
  rintro ⟨pre,hs,issued,all,_,_,E,G,hx,ha⟩
  have goods : ∀ t, ∀ r ∈ issued t, Good r := by
    intro t
    obtain ⟨s,tail,h,eq,h'⟩ := all t
    rw [eq]
    intro r hr
    rcases List.mem_append.mp hr with hpre|htail
    · exact all_good h (fun v => .inl v) _ hpre
    rcases h' with rfl|⟨_,z,g⟩
    · contradiction
    exact all_good g (fun v => v.imp_right fun v => v.2.1) _ htail
  obtain ⟨_,_,_,eq,_⟩ := all t0
  obtain ⟨v,n,u,m,hn,hm,gt',hv,hu⟩ := fault_at_zero hs
  apply monotone hx ha goods false 0
  refine ⟨_,_,_,_,hn,hm,gt',?_,?_⟩
  · rw [eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).choose,hv]
  · rw [eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hu).choose,hu]

#print axioms clean

end Lachesis.FlagChain
