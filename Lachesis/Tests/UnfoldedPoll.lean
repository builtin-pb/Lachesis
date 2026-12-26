import Tests.StrongWords
import Proofs.Kit.Step
import Proofs.Kit.FaultReach
import Proofs.Kit.Walk
import Proofs.Kit.Param

/-!
# The same weak poll without loop recognition

An internal label keeps the three instructions separate. The SASS is identical on
sm_103a with ptxas 13.3. Here safety includes a uniform bound on *all* admitted
prefixes, even arbitrarily many trips around the branch being considered.
-/

namespace Lachesis.UnfoldedPoll
open Runner Replay

set_option maxHeartbeats 2500000

private def text := include_str "../../litmus/memory/weak-poll-before-relaxed-publication-and-trap.litmus"
private def file := (testOf (text.replace "  setp.ne.u32 %p0," "  CHECK:\n  setp.ne.u32 %p0,")).toOption.get (by native_decide)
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
private def probe (v : Val) : Ev L := .acc ⟨Z,.read .weak .ret v⟩

private def one (x : Ev L) : Rec := ⟨[[x]],[]⟩

private def skip : Rec := ⟨[],[]⟩

variable {qs : List Rec} {s z : S}

private theorem peer (h : Run f f.start qs z) :
    ¬Prog.NoStep f z ∧ ∃ v n, Loaded 1 v n ∧ (n ≠ 0 → qs[0]? = some (one (ld Y v))) ∧
      qs <+: [one (ld Y v),one (st X (n % 256)),one .exit] :=
  StrongWords.forward (X := X) (Y := [Y]) (src := base "y") (dst := base "x") (k := 1) h (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

private def cmp : AluOp := .setp .ne 32 false
private def fetch := Instr.ld (.strong .relaxed .gpu) (.sp .global) 1 [0] (.imm (base "x"))
private def checkZ := Instr.ld .weak (.sp .global) 4 [1] (.imm (base "z"))
private def put := Instr.st (.strong .relaxed .gpu) (.sp .global) 1 (.imm (base "y")) [.imm 1] (R := Nat)

private theorem code : e.code = [(none,fetch),(none,checkZ),(none,.alu cmp 2 [.reg 1,.reg 0]),
      (some (2,true),.bra 1),(none,put),(none,.alu cmp 3 [.reg 0,.imm 0]),
      (some (3,true),.trap),(none,.exit),(none,.exit),
      (none,.ld (.strong .relaxed .gpu) (.sp .global) 1 [0] (.imm (base "y"))),
      (none,.st (.strong .relaxed .gpu) (.sp .global) 1 (.imm (base "x")) [.reg 0]),
      (none,.exit),(none,.exit)] := by native_decide
private theorem entry : e.start.pc = 0 := by native_decide
private theorem lx : e.bytes (.sp .global) 1 1 (base "x") = some [X] := by native_decide
private theorem ly : e.bytes (.sp .global) 1 1 (base "y") = some [Y] := by native_decide
private theorem lz : e.bytes (.sp .global) 4 4 (base "z") = some Z := by native_decide

private inductive Record : Rec → Prop
  | readX (v) : Record (one (ld X v))
  | readZ (v) : Record (one (probe v))
  | readY (v) : Record (one (ld Y v))
  | writeX (n : Nat) : Record (one (st X (n % 256)))
  | writeY : Record (one (st Y 1))
  | exit : Record (one .exit)
  | silent : Record skip

private theorem record {r : Rec} (hv : Valid e s r z) : Record r := by
  match hc : s.pc with
  | 0 =>
    obtain ⟨l,v,_,rfl,h,_⟩ := valid_ld (show e.code[s.pc]? = some (none,fetch) by rw [code,hc]; rfl) hv
    obtain rfl := Option.some.inj (h.symm.trans lx)
    exact .readX v
  | 1 =>
    obtain ⟨l,v,_,rfl,h,_⟩ := valid_ld (show e.code[s.pc]? = some (none,checkZ) by rw [code,hc]; rfl) hv
    obtain rfl := Option.some.inj (h.symm.trans lz)
    exact .readZ v
  | 2 =>
    obtain ⟨rfl,_⟩ := valid_alu_gives
      (show e.code[s.pc]? = some (none,.alu cmp 2 [.reg 1,.reg 0]) by rw [code,hc]; rfl) hv
    exact .silent
  | 3 =>
    unfold Valid at hv
    rw [code,hc] at hv
    rcases post_of_step (g := some (2,true)) (i := .bra 1) hv with ⟨_,_,_,h⟩|⟨_,rfl,_⟩
    · simp [Instr.step] at h
      exact h.1 ▸ Record.silent
    exact .silent
  | 4 =>
    obtain ⟨l,rfl,h,_⟩ := valid_st (show e.code[s.pc]? = some (none,put) by rw [code,hc]; rfl) hv
    obtain rfl := Option.some.inj (h.symm.trans ly)
    exact .writeY
  | 5 =>
    obtain ⟨rfl,_⟩ := valid_alu_gives
      (show e.code[s.pc]? = some (none,.alu cmp 3 [.reg 0,.imm 0]) by rw [code,hc]; rfl) hv
    exact .silent
  | 6 =>
    unfold Valid at hv
    rw [code,hc] at hv
    rcases post_of_step (g := some (3,true)) (i := .trap) hv with ⟨_,_,_,h⟩|⟨_,rfl,_⟩
    · simp [Instr.step] at h
    exact .silent
  | 7 =>
    obtain ⟨rfl,_⟩ := valid_exit (show e.code[s.pc]? = some (none,.exit) by rw [code,hc]; rfl) hv
    exact .exit
  | 9 =>
    obtain ⟨l,v,_,rfl,h,_⟩ := valid_ld (show e.code[s.pc]? = some (none,
      .ld (.strong .relaxed .gpu) (.sp .global) 1 [0] (.imm (base "y"))) by rw [code,hc]; rfl) hv
    obtain rfl := Option.some.inj (h.symm.trans ly)
    exact .readY v
  | 10 =>
    obtain ⟨l,rfl,h,_⟩ := valid_st (show e.code[s.pc]? = some (none,
      .st (.strong .relaxed .gpu) (.sp .global) 1 (.imm (base "x")) [.reg 0]) by rw [code,hc]; rfl) hv
    obtain rfl := Option.some.inj (h.symm.trans lx)
    exact .writeX (s.num e (.reg 0))
  | 8 | 11 | 12 =>
    obtain ⟨rfl,_⟩ := valid_exit (show e.code[s.pc]? = some (none,.exit) by rw [code,hc]; rfl) hv
    exact .exit
  | _+13 => unfold Valid at hv; simp [code,hc] at hv

private theorem records {next : S → Rec → S → Prop}
    (ok : ∀ a r b, next a r b → Record r) (h : RunBy next s qs z) : ∀ r ∈ qs, Record r := by
  induction qs generalizing s with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨u,hv,h⟩ := h
    exact List.forall_mem_cons.mpr ⟨ok _ _ _ hv,ih h⟩

private def other (y : Val) (m : Nat) := [one (ld Y y),one (st X (m % 256)),one .exit]
private def Layout (rs : T → List Rec) :=
  (∀ r ∈ rs t0, Record r) ∧ ∃ y m, Loaded 1 y m ∧
    (m ≠ 0 → (rs t1)[0]? = some (one (ld Y y))) ∧ rs t1 <+: other y m

variable {rs : T → List Rec} {E : Type} {G : Exec (ids T Nat Nat L) E}

private theorem layout (hr : program.Runs rs) : Layout rs := by
  obtain ⟨_,pr⟩ := peer (hr.1 t1).choose_spec
  exact ⟨records (next := Valid e) (fun _ _ _ => record) (hr.1 t0).choose_spec,pr⟩

private theorem Layout.site (h : Layout rs) (hx : program.Executes rs G) (x : E) :
    (∃ l, G.ev x = .init l (program.init l)) ∨
      ∃ t i v, G.ev x = .own t (t,i) 0 v ∧ one v ∈ rs t ∧ Record (one v) := by
  have sites : ∀ t, ∀ r ∈ rs t, Record r := by
    intro t r hr
    rcases two t with rfl|rfl
    · exact h.1 r hr
    obtain ⟨_,_,_,_,pref⟩ := h.2
    have mem := pref.subset hr
    simp only [other,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .readY _
    · exact .writeX _
    · exact .exit
  have units : ∀ t (i : Nat) (r : Rec), (rs t)[i]? = some r → r.unit = [] := by
    intro t i r hr
    cases sites t r (List.mem_of_getElem? hr) <;> rfl
  obtain ⟨_,_,_,hn,_⟩ := hx
  rcases Prog.name_cases hn units x with ⟨l,_,he⟩|⟨t,i,k,j,v,_,ho,he⟩
  · exact .inl ⟨_,he⟩
  simp only [ownAt,Option.bind_eq_some_iff] at ho
  obtain ⟨r,hm,stg,hs,hj⟩ := ho
  have mem := List.mem_of_getElem? hm
  have eq {a : Ev L} (ha : r = one a) : k = 0 ∧ v = a := by
    rw [ha] at hs
    cases k <;> simp [one] at hs
    subst stg
    cases j <;> simp at hj
    exact ⟨rfl,hj.symm⟩
  have hr := sites t r mem
  have shape : k = 0 ∧ r = one v := by
    cases hr
    all_goals first
      | obtain ⟨rfl,rfl⟩ := eq rfl; exact ⟨rfl,rfl⟩
      | simp [skip] at hs
  obtain ⟨rfl,rfl⟩ := shape
  exact .inr ⟨t,i,v,he,mem,hr⟩

private theorem outside : X ∉ Z ∧ Y ∉ Z ∧ X ≠ Y := by native_decide
private theorem zeros : ∀ l ∈ Z, program.init l = .num 0 ∧ (program.space l).bits = 8 := by native_decide

private theorem Layout.writes (h : Layout rs) (hx : program.Executes rs G) {w : E}
    (hw : G.Writes w) {l : L} (hi : G.In w l) :
    G.ev w = .init l (program.init l) ∨ ∃ t i n, G.ev w = .own t (t,i) 0 (st l n) ∧
      one (st l n) ∈ rs t ∧ n < 256 ∧ (l = X ∨ l = Y) := by
  rcases h.site hx w with ⟨a,ha⟩|⟨t,i,v,he,mem,hr⟩
  · simp [Exec.In,Exec.fp,ha] at hi
    exact .inl (hi.symm ▸ ha)
  cases hr <;> simp [Exec.Writes,Exec.acc?,Exec.In,Exec.fp,he,Op.mapR,Op.writes,st,ld,probe,Ev.fp] at hw hi
  · subst l; exact .inr ⟨_,_,_,he,mem,Nat.mod_lt _ (by decide),.inl rfl⟩
  · subst l; exact .inr ⟨_,_,_,he,mem,by decide,.inr rfl⟩

private theorem probe_zero {v k} (h : Layout rs) (hx : program.Executes rs G)
    (ha : G.Admitted) (mem : one (probe v) ∈ rs t0) (load : Loaded 4 v k) : k = 0 := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨r,hr⟩ := hx.own_event (show ownAt rs t0 i 0 0 = some (probe v) by simp [ownAt,hi,one])
  have read : G.Reads r := by rw [Exec.Reads,Exec.acc?,hr]; rfl
  have ni : ¬G.IsInit r := by simp [Exec.IsInit,hr]
  have hp : G.fp r = Z := by rw [Exec.fp,hr]; rfl
  have rv : G.rv r = v := by rw [Exec.rv,Exec.acc?,hr]; rfl
  obtain ⟨j,hj,zero⟩ := rv_of_inits ha read hp 0 (by
    intro w l rf
    obtain ⟨hw,_,mem,hl⟩ := ha.wf.rf_wf _ _ _ rf
    have hz : l ∈ Z := by simpa [Exec.In,hp] using hl
    rcases h.writes hx hw mem with init|⟨_,_,_,_,_,_,rfl|rfl⟩
    · exact ⟨_,_,init⟩
    · exact (outside.1 hz).elim
    · exact (outside.2.1 hz).elim) (by
    intro i l u w hl hw
    rw [hx.initial_value hw,(zeros l (List.mem_of_getElem? hl)).1]
    simp) (fun l hl => by rw [hx.space]; exact (zeros l hl).2)
  rw [rv] at hj
  rw [hj] at load
  exact (show k = j % 2^32 from load).trans zero

private theorem source {t l v n} (h : Layout rs) (hx : program.Executes rs G)
    (ha : G.Admitted) (first : (rs t)[0]? = some (one (ld l v))) (load : Loaded 1 v n)
    (hl : program.init l = .num 0 ∧ (program.space l).bits = 8) (nz : n ≠ 0) :
    n < 256 ∧ ∃ u, one (st l n) ∈ rs u := by
  obtain ⟨r,hr⟩ := hx.own_event (show ownAt rs t 0 0 0 = some (ld l v) by simp [ownAt,first,one])
  have read : G.Reads r := by rw [Exec.Reads,Exec.acc?,hr]; rfl
  have ni : ¬G.IsInit r := by simp [Exec.IsInit,hr]
  have fp : G.fp r = [l] := by rw [Exec.fp,hr]; rfl
  have bits : (G.space l).bits = 8 := by rw [hx.space,hl.2]
  obtain ⟨w,rf⟩ := ha.wf.rf_total r l read (by simp [Exec.In,fp])
  obtain ⟨wr,_,mem,_⟩ := ha.wf.rf_wf _ _ _ rf
  have val {m} (hw : G.fp w = [l]) (wm : G.wv w = .num m) (size : m < 256) : n = m := by
    have eh := ha.rv_eq read (w := w) (by simpa [Exec.In,fp] using rf) (hw.trans fp.symm)
      (.inr ⟨m,8,wm,by simp [fp,bits],by rw [fp]; exact size⟩)
    have rv : G.rv r = v := by rw [Exec.rv,Exec.acc?,hr]; rfl
    rw [rv,wm] at eh
    rw [eh] at load
    exact (show n = m % 256 from load).trans (Nat.mod_eq_of_lt size)
  rcases h.writes hx wr mem with init|⟨u,i,m,he,hm,size,_⟩
  · apply False.elim
    apply nz
    exact val (by rw [Exec.fp,init]) (by rw [Exec.wv,init,hl.1]) (by decide)
  obtain rfl := val (by rw [Exec.fp,he]; rfl) (by rw [Exec.wv,Exec.acc?,he]; rfl) size
  exact ⟨size,u,hm⟩

private def Zeros (qs : List Rec) := ∀ v k, one (probe v) ∈ qs → Loaded 4 v k → k = 0
private def Quiet (qs : List Rec) := ∀ l n, one (st l n) ∉ qs

private theorem check {r} (hv : Valid e s r z) (pc : s.pc = 1)
    (hz : ∀ v k, one (probe v) = r → Loaded 4 v k → k = 0) :
    z = (s.set 1 0).adv ∧ ∃ v, r = one (probe v) := by
  obtain ⟨l,v,k,rfl,h,load,rfl⟩ := valid_ld (show e.code[s.pc]? = some (none,checkZ) by rw [code,pc]; rfl) hv
  obtain rfl := Option.some.inj (h.symm.trans lz)
  obtain rfl := hz v k rfl load
  exact ⟨rfl,v,rfl⟩

private theorem can_check (pc : s.pc = 1) : ¬Prog.NoStep e s := by
  intro no
  exact no.2 (one (probe (.num 0))) (s.set 1 0).adv
    (ld_steps (show e.code[s.pc]? = some (none,checkZ) by rw [code,pc]; rfl) rfl lz (.num 0) 0)

/-- No trip around the raw loop can publish, or fail, on nonzero x. -/
private theorem nonzero {n} (nz : n ≠ 0) (lt : n < 256)
    (h : Run e s qs z) (pc : s.pc = 1) (reg : s.regs 0 = some n)
    (zero : Zeros qs) : Quiet qs ∧ ¬Exited e z ∧ ¬Prog.NoStep e z := by
  generalize len : qs.length = d
  induction d using Nat.strong_induction_on generalizing s qs
  rename_i d ih
  rcases qs with _|⟨r,qs⟩
  · have eq : z = s := h
    subst z
    exact ⟨by simp [Quiet],by simp [Exited,code,pc],can_check pc⟩
  obtain ⟨_,hv,h⟩ := h
  obtain ⟨rfl,v,rfl⟩ := check hv pc (fun v k he => zero v k (List.mem_cons.mpr (.inl he)))
  let a := (s.set 1 0).adv
  have c : e.code[a.pc]? = some (none,.alu cmp 2 [.reg 1,.reg 0]) := by
    change e.code[s.pc+1]? = _
    rw [code,pc]; rfl
  have ans : cmp.apply [0,n] = 1 := by
    simp [cmp,AluOp.apply,Cmp.on,Cmp.test]
    omega
  let b := (a.set 2 1).adv
  have nums : [Src.reg 1,Src.reg 0].map (a.num e) = [0,n] := by
    simp [a,TState.num,TState.val,TState.adv,TState.set,reg]
  rcases qs with _|⟨r,qs⟩
  · have eq : z = a := h
    subst z
    refine ⟨by simp [Quiet,one,probe,st],by unfold Exited; change ¬ e.code[a.pc]? = none; rw [c]; simp,fun no => no.2 skip b (valid_of (told := .all) (pick := .all 1) c ?_)⟩
    have gives : cmp.gives [0,n] 1 = true := by
      have det : cmp.unspec [0,n] = none := rfl
      simp [AluOp.gives,det,ans]
    simp [Instr.step,gives,skip,b,a,show cmp.arity = 2 from rfl,TState.set,TState.adv,TState.val,reg]
  obtain ⟨u,hv,h⟩ := h
  obtain ⟨rfl,_,hu⟩ := valid_alu c hv
  rw [nums,ans] at hu
  subst u
  have cb : e.code[b.pc]? = some (some (2,true),.bra 1) := by
    change e.code[s.pc+1+1]? = _
    rw [code,pc]; rfl
  have stepB told pick : step e b told pick (some (2,true)) (.bra 1) = some (skip,{b with pc := 1}) := by
    simp [step,Guard.eval,TState.val,Instr.step,skip,b,a,TState.set,TState.adv]
  rcases qs with _|⟨r,qs⟩
  · have eq : z = b := h
    subst z
    refine ⟨by simp [Quiet,one,probe,st],by unfold Exited; change ¬ e.code[b.pc]? = none; rw [cb]; simp,fun no => no.2 skip {b with pc := 1} ?_⟩
    unfold Valid; rw [cb]; exact ⟨.all,.all,stepB _ _⟩
  obtain ⟨u,hv,h⟩ := h
  unfold Valid at hv
  rw [cb] at hv
  obtain ⟨_,_,hv⟩ := hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hv.symm.trans (stepB _ _)))
  have dec : qs.length < d := by simp at len; omega
  obtain ⟨quiet,no⟩ := ih _ dec h rfl (by simp [b,a,TState.set,TState.adv,reg])
    (fun v k mem => zero v k (by simp [mem])) rfl
  refine ⟨fun l k mem => ?_,no⟩
  simp only [List.mem_cons] at mem
  rcases mem with h|h|h|h
  all_goals first | exact quiet l k h | simp [one,probe,skip,st] at h

private theorem prefix_progress (h : Layout rs) (hx : program.Executes rs G)
    (ha : G.Admitted) (run : Run e e.start qs z) (pre : qs <+: rs t0) :
    ¬Prog.NoStep e z ∧ (qs = rs t0 → qs.length ≤ 8) := by
  have fc : e.code[e.start.pc]? = some (none,fetch) := by rw [code,entry]; rfl
  rcases qs with _|⟨r,qs⟩
  · have eq : z = e.start := run
    subst z
    have hv : Valid e e.start (one (ld X (.num 0))) (e.start.set 0 0).adv :=
      ld_steps fc rfl lx (.num 0) 0
    exact ⟨fun no => no.2 _ _ hv,fun _ => by decide⟩
  obtain ⟨_,hv,run⟩ := run
  obtain ⟨fp,v,n,rfl,hfp,load,rfl⟩ := valid_ld fc hv
  obtain rfl := Option.some.inj (hfp.symm.trans lx)
  have zero : Zeros qs := fun v k mem => probe_zero h hx ha (pre.subset (List.mem_cons_of_mem _ mem))
  have pc : (e.start.set 0 n).adv.pc = 1 := by change e.start.pc+1 = 1; rw [entry]
  by_cases nz : n = 0
  · subst n
    rcases qs with _|⟨r,qs⟩
    · have eq : z = (e.start.set 0 0).adv := run
      subst z
      exact ⟨can_check pc,fun _ => by simp⟩
    obtain ⟨_,hv,run⟩ := run
    obtain ⟨rfl,_⟩ := check hv pc (fun v k he => zero v k (List.mem_cons.mpr (.inl he)))
    have done : walk e ((e.start.set 0 0).adv.set 1 0).adv 6 =
        some ([skip,skip,one (st Y 1),skip,skip,one .exit],none) := by native_decide
    obtain ⟨bound,no⟩ := walk_of done run
    refine ⟨fun hz => (by cases (no hz).2),fun _ => ?_⟩
    have len : qs.length ≤ 6 := bound.length_le
    simp; omega
  have first : (rs t0)[0]? = some (one (ld X v)) := by
    obtain ⟨_,hpre⟩ := pre
    rw [←hpre]; rfl
  obtain ⟨lt,t,stx⟩ := source h hx ha first load (by native_decide) nz
  obtain ⟨quiet,_,no⟩ := nonzero nz lt run pc rfl zero
  refine ⟨no,fun eq => False.elim ?_⟩
  have silent : Quiet (rs t0) := by rw [←eq]; intro l m; simpa [one,ld,st] using quiet l m
  rcases two t with rfl|rfl
  · exact silent _ _ stx
  obtain ⟨y,m,ym,fst,pref⟩ := h.2
  have mem := pref.subset stx
  simp [other,one,ld,st] at mem
  have mn : m ≠ 0 := by intro bad; subst m; exact nz mem
  obtain ⟨_,u,sty⟩ := source h hx ha (fst mn) ym (by native_decide) mn
  rcases two u with rfl|rfl
  · exact silent _ _ sty
  have bad := pref.subset sty
  simp [other,one,ld,st,Ne.symm outside.2.2] at bad

/-- The registers later lines read, line by line. -/
private def Known (s : S) : Prop := match s.pc with
  | 0 | 7 | 8 | 13 => True
  | 1 | 4 | 5 => (s.regs 0).isSome
  | 2 => (s.regs 0).isSome ∧ (s.regs 1).isSome
  | 3 => (s.regs 0).isSome ∧ (s.regs 2).isSome
  | 6 => (s.regs 3).isSome
  | _ => False

private theorem known {r : Rec} (hA : Known s) (hv : Valid e s r z) : Known z := by
  match hc : s.pc with
  | 0 =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := valid_ld (show e.code[s.pc]? = some (none,fetch) by rw [code,hc]; rfl) hv
    simp [Known,TState.set,TState.adv,hc]
  | 1 =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := valid_ld (show e.code[s.pc]? = some (none,checkZ) by rw [code,hc]; rfl) hv
    simpa [Known,TState.set,TState.adv,hc] using hA
  | 2 =>
    obtain ⟨_,_,rfl⟩ := valid_alu
      (show e.code[s.pc]? = some (none,.alu cmp 2 [.reg 1,.reg 0]) by rw [code,hc]; rfl) hv
    simp [Known,hc] at hA
    simp [Known,TState.set,TState.adv,hc,hA]
  | 3 =>
    unfold Valid at hv
    rw [code,hc] at hv
    simp [Known,hc] at hA
    rcases post_of_step (g := some (2,true)) (i := .bra 1) hv with ⟨_,_,_,h⟩|⟨_,_,rfl⟩
    · simp [Instr.step] at h
      obtain ⟨_,rfl⟩ := h
      simp [Known,hA]
    · simp [Known,TState.adv,hc,hA]
  | 4 =>
    obtain ⟨_,_,_,rfl⟩ := valid_st (show e.code[s.pc]? = some (none,put) by rw [code,hc]; rfl) hv
    simpa [Known,TState.adv,hc] using hA
  | 5 =>
    obtain ⟨_,_,rfl⟩ := valid_alu
      (show e.code[s.pc]? = some (none,.alu cmp 3 [.reg 0,.imm 0]) by rw [code,hc]; rfl) hv
    simp [Known,TState.set,TState.adv,hc]
  | 6 =>
    unfold Valid at hv
    rw [code,hc] at hv
    rcases post_of_step (g := some (3,true)) (i := .trap) hv with ⟨_,_,_,h⟩|⟨_,_,rfl⟩
    · simp [Instr.step] at h
    simp [Known,TState.adv,hc]
  | 7 | 8 =>
    obtain ⟨_,rfl⟩ := valid_exit (show e.code[s.pc]? = some (none,.exit) by rw [code,hc]; rfl) hv
    simp [Known,code]
  | 13 => unfold Valid at hv; simp [code,hc] at hv
  | 9 | 10 | 11 | 12 | _+14 => simp [Known,hc] at hA

/-- The one line where the thread can stop is the trap. -/
private theorem stops (h : Run e e.start qs z) (no : Prog.NoStep e z) : z.pc = 6 := by
  have hA : Known z := by
    have start : Known e.start := by simp [Known,entry]
    generalize e.start = s at h start
    induction qs generalizing s with
    | nil => exact (show z = s from h) ▸ start
    | cons r qs ih => obtain ⟨u,hv,h⟩ := h; exact ih u h (known start hv)
  clear h
  by_contra ne
  obtain ⟨hx,no⟩ := no
  suffices ∃ r u, Valid e z r u from let ⟨r,u,h⟩ := this; no r u h
  match hc : z.pc with
  | 0 =>
    exact ⟨_,_,ld_steps (show e.code[z.pc]? = some (none,fetch) by rw [code,hc]; rfl) rfl lx (.num 0) 0⟩
  | 1 => exact (can_check hc ⟨hx,no⟩).elim
  | 2 =>
    simp only [Known,hc,Option.isSome_iff_exists] at hA
    obtain ⟨⟨n,h0⟩,m,h1⟩ := hA
    exact ⟨_,_,valid_of (told := .all) (pick := .all (cmp.apply [m,n]))
      (show e.code[z.pc]? = some (none,.alu cmp 2 [.reg 1,.reg 0]) by rw [code,hc]; rfl)
      (by simp [Instr.step,TState.val,h0,h1,AluOp.gives,show cmp.unspec [m,n] = none from rfl,show cmp.arity = 2 from rfl]
          exact ⟨rfl,rfl⟩)⟩
  | 3 =>
    simp only [Known,hc,Option.isSome_iff_exists] at hA
    obtain ⟨_,n,h2⟩ := hA
    unfold Valid; rw [code,hc]
    by_cases on : n = 0
    · exact ⟨skip,z.adv,.all,.all,by simp [step,Guard.eval,TState.val,h2,on,skip]⟩
    · exact ⟨skip,{z with pc := 1},.all,.all,by simp [step,Guard.eval,TState.val,h2,on,Instr.step,skip]⟩
  | 4 =>
    exact ⟨_,_,valid_of (told := .all) (pick := .all) (show e.code[z.pc]? = some (none,put) by rw [code,hc]; rfl)
      (by simp [put,Instr.step,Env.elems_one,TState.val,ly]; exact ⟨rfl,rfl⟩)⟩
  | 5 =>
    obtain ⟨n,h0⟩ := Option.isSome_iff_exists.mp (by simpa [Known,hc] using hA)
    exact ⟨_,_,(predicate (show e.code[z.pc]? = some (none,.alu cmp 3 [.reg 0,.imm 0]) by rw [code,hc]; rfl)
      h0 rfl).1⟩
  | 6 => exact (ne hc).elim
  | 7 | 8 => exact ⟨_,_,valid_of (told := .all) (pick := .all) (show e.code[z.pc]? = some (none,.exit) by rw [code,hc]; rfl) rfl⟩
  | 13 => simp [Exited,code,hc] at hx
  | 9 | 10 | 11 | 12 | _+14 => simp [Known,hc] at hA

theorem no_failure : ¬program.Undefined := by
  intro bad
  have quiet : ∀ t, ∀ gi ∈ (program.env t).code, gi.2.quiet = true := by native_decide
  obtain ⟨rs,hr,⟨t,z,run,no,_⟩,E,G,hx,ha⟩ := Prog.OrdinaryFailure.stuck (bad.ordinary_of_silent fun _ _ _ t _ z _ run _ past => by
    obtain ⟨no,later⟩ := past.noStep run (quiet t)
    rcases two t with rfl|rfl
    case inr => exact ((peer run).1 no).elim
    have pc := stops run no
    intro r hr
    rcases (by simpa using (later_trap (e := e) no later (g := some (3,true)) (by rw [pc,code]; rfl)
      (by simp only [TState.adv,pc,code]; rfl)).subset hr) with rfl|rfl <;> simp [Ev.fp]) quiet
  rcases two t with rfl|rfl
  case inr => exact (peer run).1 no
  exact (prefix_progress (layout hr) hx ha run List.prefix_rfl).1 no

theorem safe : program.Safe := by
  refine Prog.safe_of no_failure ⟨8,fun rs hr _ G hx ha _ => ?_⟩ ?_
  · have h := layout hr
    have ok : ¬G.Faulty := by
      refine StrongWords.fault_free [[X],[Y]] [Z] (by native_decide)
        (by native_decide) (by native_decide) hx ha ?_
      intro u
      rcases h.site hx u with init|⟨t,i,v,he,_,hv⟩
      · exact .inl init
      refine .inr ⟨_,_,_,_,he,?_⟩
      cases hv
      · exact .load (by simp) _
      · exact .probe (by simp) _
      · exact .load (by simp) _
      · exact .store (by simp) _
      · exact .store (by simp) _
      · exact .exit
    refine ⟨fun t => ?_,fun w => ok (.inl w),fun _ => ok⟩
    rcases two t with rfl|rfl
    · exact (prefix_progress h hx ha (hr.1 t0).choose_spec (List.prefix_refl _)).2 rfl
    · obtain ⟨_,_,_,_,pref⟩ := h.2
      exact pref.length_le.trans (by decide : 3 ≤ 8)
  · rintro ⟨rs,hsched,E,G,D,_,hx,⟨_,blocked,_,⟨u,hu,hnd⟩,_⟩,_,hend⟩
    have hr := Prog.Runs.of_post hsched hend
    obtain ⟨b,⟨_,hb,_⟩,_⟩ := (((blocked.2 u hu).1 hnd).resolve_right (Exec.KeptBack.none u)).2
    rcases (layout hr).site hx b with ⟨_,he⟩|⟨t,i,v,he,_,hv⟩
    · simp [Exec.blocks,Exec.acc?,he] at hb
    cases hv <;> simp [Exec.blocks,Exec.acc?,he,Op.mapR,Op.blocks,ld,st,probe] at hb

#print axioms safe

end Lachesis.UnfoldedPoll
