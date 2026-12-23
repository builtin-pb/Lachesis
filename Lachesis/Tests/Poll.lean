import Tests.StrongWords
import Proofs.Kit.Step
import Proofs.Kit.FaultReach
import Proofs.Kit.Walk
import Proofs.Kit.Param
import Proofs.Kit.Protocol.Prefix

/-!
# Holding a publication behind a weak poll

The word z is read only. The poll on z returns exactly when the earlier read of x
saw zero, which precludes the trap. A blocked poll holds the strong publication.
The comparison after deleting the poll has the publication *before* the trap.
All 20 ptxas builds recorded in the litmus file eliminated that poll. No GPU run.
-/

namespace Lachesis.Poll
open Runner Replay

set_option maxHeartbeats 2500000

private def text := include_str "../../litmus/memory/weak-poll-before-relaxed-publication-and-trap.litmus"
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

private def first (v : Val) (n : Nat) (a b : Val) :=
  [one (ld X v),spin n a b,one (st Y 1),skip]
private def last (v : Val) (n : Nat) (a b : Val) := first v n a b ++ [skip,one .exit]

private def cmp : AluOp := .setp .ne 32 false
private theorem apart : (Src.reg 0 : Src Front.Reg).reg? ≠ some 1 := by decide
private def after (n k : Nat) := ((((e.start.set 0 n).adv.set 1 k).set 2 (cmp.apply [k,n])).adv)
private def guardAt (n k : Nat) := ((after n k).adv.set 3 (cmp.apply [n,0])).adv

/-- A trap is possible only with a nonzero low word. -/
private theorem trap (n k : Nat) (h : Run e (guardAt n k) qs z) :
    qs <+: [skip,one .exit] ∧ (Prog.NoStep e z → qs = [] ∧ z.pc = 4 ∧ n % 2^32 ≠ 0) := by
  have hc : e.code[(guardAt n k).pc]? = some (some (3,true),.trap) := by
    change e.code[e.entry+4]? = _
    native_decide
  rcases qs with _|⟨r,qs⟩
  · have hz : z = guardAt n k := h
    subst z
    refine ⟨List.nil_prefix,fun no => ⟨rfl,show e.entry+4 = 4 by native_decide,fun zero => no.2 skip (guardAt n k).adv ?_⟩⟩
    unfold Valid; rw [hc]
    refine ⟨(),?_⟩
    have eq : cmp.apply [n,0] = 0 := by simp only [cmp,AluOp.apply,Cmp.on,Cmp.test,zero]; rfl
    simp [step,Guard.eval,guardAt,TState.val,TState.set,TState.adv,eq,skip]
    rfl
  obtain ⟨u,hv,h⟩ := h
  unfold Valid at hv
  rw [hc] at hv
  rcases post_of_step hv with ⟨_,_,bad⟩|⟨_,rfl,rfl⟩
  · simp [Instr.step] at bad
  let s := (guardAt n k).adv
  have endpc : e.code[s.pc]? = some (none,.exit) := by change e.code[e.entry+5]? = _; native_decide
  have exit : Valid e s (one .exit) {s with pc := e.code.length} := valid_of (c := ()) endpc rfl rfl
  rcases qs with _|⟨r,qs⟩
  · have hz : z = s := h
    subst z
    exact ⟨⟨[one .exit],rfl⟩,fun no => (no.2 _ _ exit).elim⟩
  obtain ⟨_,hv,h⟩ := h
  obtain ⟨rfl,rfl⟩ := valid_exit endpc hv
  have done : Exited e {s with pc := e.code.length} := by simp [Exited]
  obtain ⟨rfl,rfl⟩ := run_exited h done
  exact ⟨⟨[],rfl⟩,fun no => (no.1 done).elim⟩

private theorem tail (n k : Nat) (h : Run e (after n k) qs z) :
    qs <+: [one (st Y 1),skip,skip,one .exit] ∧
      (Prog.NoStep e z → qs = [one (st Y 1),skip] ∧ z.pc = 4 ∧ n % 2^32 ≠ 0) := by
  have hc : e.code[(after n k).pc]? = some (none,.st (.strong .relaxed .gpu)
      (.sp .global) 1 (.imm (base "y")) [.imm 1]) := by change e.code[e.entry+2]? = _; native_decide
  have ly : e.bytes (.sp .global) 1 1 (base "y") = some [Y] := by native_decide
  have hs : Valid e (after n k) (one (st Y 1)) (after n k).adv :=
    valid_of (c := ()) hc rfl (by simp [Instr.step,Env.elems_one,TState.val,ly,one,st])
  rcases qs with _|⟨r,qs⟩
  · have hz : z = after n k := h
    subst z
    exact ⟨List.nil_prefix,fun no => (no.2 _ _ hs).elim⟩
  obtain ⟨_,hv,h⟩ := h
  obtain ⟨fp,rfl,hfp,rfl⟩ := valid_st hc hv
  obtain rfl := Option.some.inj (hfp.symm.trans ly)
  have ca : e.code[(after n k).adv.pc]? = some (none,.alu cmp 3 [.reg 0,.imm 0]) := by
    change e.code[e.entry+3]? = _
    native_decide
  rcases qs with _|⟨r,qs⟩
  · refine ⟨(List.prefix_cons_inj _).mpr List.nil_prefix,fun no => ?_⟩
    obtain ⟨_,bad,_⟩ := calc_step (rs := []) h no ca
    contradiction
  obtain ⟨_,hv,h⟩ := h
  obtain ⟨rfl,_,rfl⟩ := valid_alu ca hv
  obtain ⟨pre,fail⟩ := trap n k h
  refine ⟨(List.prefix_cons_inj _).mpr ((List.prefix_cons_inj _).mpr pre),fun no => ?_⟩
  obtain ⟨rfl,pc,nz⟩ := fail no
  exact ⟨rfl,pc,nz⟩

private theorem path (h : Run e e.start qs z) :
    ∃ v n a b, Loaded 1 v n ∧ qs <+: last v n a b ∧
      (Prog.NoStep e z → qs = first v n a b ∧ z.pc = 4 ∧ n % 2^32 ≠ 0) := by
  have hc : e.code[e.start.pc]? = some (none,.ld (.strong .relaxed .gpu)
    (.sp .global) 1 [0] (.imm (base "x"))) := by native_decide
  have lx : e.bytes (.sp .global) 1 1 (base "x") = some [X] := by native_decide
  rcases qs with _|⟨r,qs⟩
  · have hz : z = e.start := h
    subst z
    have hv : Valid e e.start (one (ld X (.num 0))) (e.start.set 0 0).adv :=
      valid_of (c := [(.num 0,0)]) hc rfl (by simp [Instr.step,loadStep,Env.elems_one,TState.val,lx,Loaded,one,ld])
    exact ⟨.num 0,0,.num 0,.num 0,rfl,List.nil_prefix,fun no => (no.2 _ _ hv).elim⟩
  obtain ⟨_,hv,h⟩ := h
  obtain ⟨fp,v,n,rfl,hfp,load,rfl⟩ := valid_ld hc hv
  obtain rfl := Option.some.inj (hfp.symm.trans lx)
  have pc : e.code[(e.start.set 0 n).adv.pc]? = some (none,.spin .weak (.sp .global)
      4 1 (.imm (base "z")) [(cmp, 2, [.reg 1, .reg 0])] 2 true) := by change e.code[e.entry+1]? = _; native_decide
  have bz : e.bytes (.sp .global) 4 4 (base "z") = some Z := by native_decide
  rcases qs with _|⟨r,qs⟩
  · have hz : z = (e.start.set 0 n).adv := h
    subst z
    have hv : Valid e (e.start.set 0 n).adv (spin n (.num 0) (.num 0)) (after n 0) :=
      valid_of (c := (.num 0,.num 0,0,(back n).choose)) pc rfl (by
        have rep := (back n).choose_spec
        generalize (back n).choose = m at rep ⊢
        simp [Instr.step,Cond.loop_cmp,iter_cmp,apart,TState.val,TState.set,TState.adv,bz,Loaded,spin,probe,poll,cond,after,cmp] at rep ⊢
        simp [rep.1,rep.2])
    exact ⟨v,n,.num 0,.num 0,load,(List.prefix_cons_inj _).mpr List.nil_prefix,fun no => (no.2 _ _ hv).elim⟩
  obtain ⟨_,hv,h⟩ := h
  obtain ⟨⟨a,b,k,m⟩,hv⟩ := valid_line pc hv
  simp [Instr.step,cmp,Cond.loop_cmp,iter_cmp,apart,TState.val,TState.set,TState.adv,bz,Option.bind_eq_some_iff] at hv
  obtain ⟨_,rfl,rfl⟩ := hv
  obtain ⟨pre,fail⟩ := tail n k h
  refine ⟨v,n,a,b,load,(List.prefix_cons_inj _).mpr ((List.prefix_cons_inj _).mpr pre),fun no => ?_⟩
  obtain ⟨rfl,pc,nz⟩ := fail no
  exact ⟨rfl,pc,nz⟩

private def other (y : Val) (m : Nat) := [one (ld Y y),one (st X (m % 256)),one .exit]

variable {v a b y : Val} {n m : Nat} {rs : T → List Rec} {E : Type} {G : Exec (ids T Nat Nat L) E}

private structure Layout (rs : T → List Rec) (v : Val) (n : Nat) (a b y : Val) (m : Nat) : Prop where
  left : rs t0 <+: last v n a b
  right : rs t1 <+: other y m

private inductive Site (v : Val) (n : Nat) (a b y : Val) (m : Nat) : Event (ids T Nat Nat L) E → Prop
  | init (l) : Site v n a b y m (.init l (program.init l))
  | readX : Site v n a b y m (.own t0 (t0,0) 0 (ld X v))
  | tryZ : Site v n a b y m (.own t0 (t0,1) 0 (probe n a))
  | waitZ : Site v n a b y m (.own t0 (t0,1) 1 (poll n b))
  | writeY : Site v n a b y m (.own t0 (t0,2) 0 (st Y 1))
  | readY : Site v n a b y m (.own t1 (t1,0) 0 (ld Y y))
  | writeX : Site v n a b y m (.own t1 (t1,1) 0 (st X (m % 256)))
  | quit (t i) : Site v n a b y m (.own t (t,i) 0 .exit)

private theorem Layout.site (h : Layout rs v n a b y m) (hx : program.ExecutesUpTo rs G) (x : E) :
    Site v n a b y m (G.ev x) := by
  have units : ∀ t (i : Nat) (r : Rec), (rs t)[i]? = some r → r.unit = [] := by
    intro t i r hr
    rcases two t with rfl|rfl
    · have mem := h.left.subset (List.mem_of_getElem? hr)
      simp only [last,first,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · have mem := h.right.subset (List.mem_of_getElem? hr)
      simp only [other,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl <;> rfl
  obtain ⟨_,_,_,hn,_⟩ := hx
  rcases Prog.name_cases hn units x with ⟨l,_,he⟩|⟨t,i,k,j,r,_,ho,he⟩ <;> rw [he]
  · exact .init _
  rcases two t with rfl|rfl
  · have mem := (positions_prefix h.left (ownAt_mem ho)).1
    change (i,k,j,r) ∈ [(0,0,0,ld X v),(1,0,0,probe n a),(1,1,0,poll n b),(2,0,0,st Y 1),(5,0,0,.exit)] at mem
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h <;> constructor
  · have mem := (positions_prefix h.right (ownAt_mem ho)).1
    change (i,k,j,r) ∈ [(0,0,0,ld Y y),(1,0,0,st X (m % 256)),(2,0,0,.exit)] at mem
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h <;> constructor

private theorem outside : X ∉ Z ∧ Y ∉ Z ∧ X ≠ Y := by native_decide
private theorem zeros : ∀ l ∈ Z, program.init l = .num 0 ∧ (program.space l).bits = 8 := by native_decide

private theorem Layout.read_only (h : Layout rs v n a b y m) (hx : program.ExecutesUpTo rs G)
    {l : L} (hl : l ∈ Z) {w : E} (hw : G.Writes w) (hi : G.In w l) : G.ev w = .init l (.num 0) := by
  have hu := h.site hx w
  generalize hs : G.ev w = x at hu ⊢
  cases hu <;> simp [Exec.Writes,Exec.acc?,Exec.In,Exec.fp,hs,Op.mapR,Op.writes,st,ld,probe,poll,Ev.fp] at hw hi
  all_goals subst l
  · rw [(zeros _ hl).1]
  · exact (outside.2.1 hl).elim
  · exact (outside.1 hl).elim

private theorem Layout.returned (h : Layout rs v n a b y m)
    (hx : program.Executes rs G) (ha : G.Admitted) (wait : (rs t0)[1]? = some (spin n a b)) :
    n % 2^32 = 0 := by
  have ho : ownAt rs t0 1 1 0 = some (poll n b) := by simp [ownAt,wait,spin]
  obtain ⟨r,hr⟩ := hx.own_event ho
  have read : G.Reads r := by rw [Exec.Reads,Exec.acc?,hr]; rfl
  have hi : ¬G.IsInit r := by simp [Exec.IsInit,hr]
  have hp : G.fp r = Z := by rw [Exec.fp,hr]; rfl
  have rv : G.rv r = b := by rw [Exec.rv,Exec.acc?,hr]; rfl
  obtain ⟨k,hk,zero⟩ := rv_of_inits ha read hp 0 (by
    intro w l rf
    obtain ⟨hw,_,mem,hl⟩ := ha.wf.rf_wf _ _ _ rf
    exact ⟨_,_,h.read_only hx.upTo (show l ∈ Z by simpa [Exec.In,hp] using hl) hw mem⟩) (by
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

private theorem failing (h : program.Stuck rs) : ∃ v n a b, rs t0 = first v n a b ∧ n % 2^32 ≠ 0 := by
  obtain ⟨t,z,hr,hz⟩ := h
  rcases two t with rfl|rfl
  · obtain ⟨v,n,a,b,_,_,fail⟩ := path hr
    exact ⟨v,n,a,b,(fail hz).1,(fail hz).2.2⟩
  exact ((peer hr).1 hz).elim

theorem no_failure : ¬program.Undefined := by
  rintro ⟨p,hs,rs,hb,_,_,E,G,hx,ha⟩
  obtain ⟨v,n,a,b,shape,nz⟩ := failing hs
  obtain ⟨z,tail,hr,eq,ht⟩ := hb t0
  rw [shape] at eq
  have valid : tail <+: [skip,one .exit] := by
    rcases ht with rfl|⟨hn,hi⟩
    · exact List.nil_prefix
    obtain ⟨_,_,_,_,_,_,hf⟩ := path hr
    have pc := (hf hn).2.1
    exact later_trap (e := e) hn hi (g := some (3,true)) (by rw [pc]; native_decide)
      (by simp only [TState.adv,pc]; native_decide)
  obtain ⟨_,ps,hr',eq',ht'⟩ := hb t1
  obtain ⟨no,y,m,_,_,pref⟩ := peer hr'
  have := ht'.resolve_right fun h => no h.1
  subst ps
  rw [List.append_nil] at eq'
  have h : Layout rs v n a b y m := ⟨by
    rw [eq]
    obtain ⟨more,t⟩ := valid
    exact ⟨more,by rw [List.append_assoc]; exact congrArg (_ ++ ·) t⟩,by rw [eq']; exact pref⟩
  exact nz (h.returned hx ha (by rw [eq]; rfl))

#print axioms no_failure

private theorem layout (hr : program.Runs rs) :
    ∃ v n a b y m, Layout rs v n a b y m ∧ Loaded 1 v n ∧ Loaded 1 y m ∧
      (m ≠ 0 → (rs t1)[0]? = some (one (ld Y y))) := by
  obtain ⟨v,n,a,b,x,h,_⟩ := path (hr.1 t0).choose_spec
  obtain ⟨_,y,m,u,i,g⟩ := peer (hr.1 t1).choose_spec
  exact ⟨_,_,_,_,_,_,⟨h,g⟩,x,u,i⟩

private theorem fault_free (h : Layout rs v n a b y m) (hx : program.Executes rs G)
    (ha : G.Admitted) : ¬G.Faulty := by
  refine StrongWords.fault_free [[X],[Y]] [Z] (by native_decide)
    (by native_decide) (by native_decide) hx ha ?_
  intro u
  have k := h.site hx.upTo u
  generalize G.ev u = q at k ⊢
  cases k
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,_,_,_,rfl,.load (by simp) _⟩
  · exact .inr ⟨_,_,_,_,rfl,.attempt (by simp) _ _ _ _ _ _⟩
  · exact .inr ⟨_,_,_,_,rfl,.poll (by simp) _ _ _ _ _ _⟩
  · exact .inr ⟨_,_,_,_,rfl,.store (by simp) _⟩
  · exact .inr ⟨_,_,_,_,rfl,.load (by simp) _⟩
  · exact .inr ⟨_,_,_,_,rfl,.store (by simp) _⟩
  · exact .inr ⟨_,_,_,_,rfl,.exit⟩

private theorem from_zero {t : T} {l : L} {r : E} (ha : G.Admitted)
    (he : G.ev r = .own t (t,0) 0 (ld l v)) (bits : (G.space l).bits = 8)
    (src : ∀ w, G.Writes w → G.In w l → G.fp w = [l] ∧ G.wv w = .num 0)
    (load : Loaded 1 v n) : n = 0 := by
  have read : G.Reads r := by rw [Exec.Reads,Exec.acc?,he]; rfl
  have hi : ¬G.IsInit r := by simp [Exec.IsInit,he]
  have fp : G.fp r = [l] := by rw [Exec.fp,he]; rfl
  obtain ⟨w,rf⟩ := ha.wf.rf_total r l read (by simp [Exec.In,fp])
  obtain ⟨wr,_,mem,_⟩ := ha.wf.rf_wf w l r rf
  obtain ⟨hw,zero⟩ := src w wr mem
  have eh := ha.rv_eq read (w := w) (by simpa [Exec.In,fp] using rf) (hw.trans fp.symm)
    (.inr ⟨0,8,zero,by simp [fp,bits],by simp [fp]⟩)
  have rv : G.rv r = v := by rw [Exec.rv,Exec.acc?,he]; rfl
  rw [rv,zero] at eh
  rw [eh] at load
  exact load

/-- A read has already probed z, so there is a source for every byte even in
the done part of a putative hang. Only initial zeros can be last. -/
private theorem last_zero {u : Val} (h : Layout rs v n a b y m) (hx : program.ExecutesUpTo rs G)
    (ha : G.Admitted) {p : E} (hp : G.ev p = .own t0 (t0,1) 0 (probe n a))
    (ret : G.Returns (fun w l => l ∈ Z ∧ G.Writes w ∧ G.In w l ∧
      ∀ w', G.Writes w' → G.In w' l → ¬G.co w w') Z u) :
    ∃ k, u = .num k ∧ k % 2^32 = 0 := by
  rcases ret with ⟨ho,w,l,⟨hl,wr,mem,_⟩,rfl⟩ | ⟨⟨k,hk,_⟩,bytes⟩
  · rw [Exec.wv,h.read_only hx hl wr mem] at ho
    cases ho
  refine ⟨k,hk,mod_of_bytes k 0 Z.length ?_⟩
  intro i hi
  have hmem : Z[i] ∈ Z := List.getElem_mem hi
  have read : G.Reads p := by rw [Exec.Reads,Exec.acc?,hp]; rfl
  have ni : ¬G.IsInit p := by simp [Exec.IsInit,hp]
  have fp : G.fp p = Z := by rw [Exec.fp,hp]; rfl
  obtain ⟨w,rf⟩ := ha.wf.rf_total p Z[i] read (by rw [Exec.In,fp]; exact hmem)
  obtain ⟨wr,_,mem,_⟩ := ha.wf.rf_wf _ _ _ rf
  have hw := h.read_only hx hmem wr mem
  have bits : (G.space Z[i]).bits = 8 := by rw [hx.space]; exact (zeros _ hmem).2
  have last : ∀ w', G.Writes w' → G.In w' Z[i] → ¬G.co w w' := by
    intro w' wr' mem' co
    by_cases he : w' = w
    · exact ha.wf.co_irrefl _ (he ▸ co)
    have init : G.IsInit w' := ⟨_,_,h.read_only hx hmem wr' mem'⟩
    have rev := ha.wf.co_init w' w init wr ⟨_,mem',mem⟩ he
    exact ha.wf.co_irrefl w (ha.wf.co_trans w w' w co rev ⟨_,mem,mem⟩)
  have giv := (bytes w Z[i] ⟨hmem,wr,mem,last⟩).2 i 0 0 (List.getElem?_eq_getElem hi)
    (by rw [Exec.fp,hw]; rfl) (by rw [Exec.wv,hw,bits]; rfl)
  rw [hk,bits,part_eight] at giv
  simpa using giv

/-- A blocked poll holds the strong store. In the execution of the events already
done neither load can then read a nonzero value. So the poll can return. -/
theorem no_hang : ¬program.Hangs := by
  rintro ⟨rs,hsched,E,G,D,_,hx,hh,hend⟩
  have closed := hx.before hh.whole
  have waiting := hh.held
  obtain ⟨_,_,_,⟨x,tx,miss⟩,_,H,hp,ha,blocked⟩ := hh.whole
  have hr := Prog.Runs.of_post hsched hend
  obtain ⟨v,n,a,b,y,m,h,lx,ly,firstY⟩ := layout hr
  have sites := h.site hx.upTo
  have upto := hx.performs closed hp
  have wait {r : E} (hb : G.blocks r) : G.ev r = .own t0 (t0,1) 1 (poll n b) := by
    have hs := sites r
    generalize he : G.ev r = q at hs ⊢
    cases hs <;> try rfl
    all_goals simp [Exec.blocks,Exec.acc?,he,ld,st,probe,Op.mapR,Op.blocks] at hb
  obtain ⟨r,atR,_⟩ := waiting x tx miss
  have er := wait atR.2.1
  have done {e : E} {t : T} {q k z} (d : D e) (he : G.ev e = .own t q k z) :
      H.ev ⟨e,d⟩ = .own t q k z := by
    have eq := hp.1 ⟨e,d⟩
    rw [show (⟨e,d⟩ : Subtype D).val = e by rfl, he] at eq
    cases hh : H.ev ⟨e,d⟩ <;> simp [hh,Event.mapE] at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
    rfl
  have absent : ∀ w, H.ev w ≠ .own t0 (t0,2) 0 (st Y 1) := by
    intro w ew
    have eg : G.ev w.val = .own t0 (t0,2) 0 (st Y 1) := by rw [←hp.1 w,ew]; rfl
    apply atR.1
    apply closed _ _ w.property
    exact hx.upTo.order er eg (.inl (by decide))
  have noY : m = 0 := by
    by_contra nz
    have oy : ownAt rs t1 0 0 0 = some (ld Y y) := by simp [ownAt,firstY nz,one]
    obtain ⟨u,eu⟩ := hx.own_event oy
    have du : D u := by
      by_contra nu
      obtain ⟨w,hw,eq|po⟩ := waiting u (by rw [Exec.IsThread,eu]; exact ⟨_,_,_,_,rfl⟩) nu
      · have ee := wait hw.2.1
        rw [eq,eu] at ee
        exact Nat.zero_ne_one (Event.own.inj ee).2.2.1
      · obtain ⟨_,_,_,_,_,_,_,ew,ev,_⟩ := po
        rw [wait hw.2.1] at ew
        rw [eu] at ev
        obtain ⟨rfl,_⟩ := Event.own.inj ew
        exact (show t1 ≠ t0 by native_decide) (Event.own.inj ev).1
    apply nz
    refine from_zero ha (done du eu) (by rw [upto.space]; native_decide) ?_ ly
    intro w wr mem
    have ne := absent w
    have hs := h.site upto w
    generalize he : H.ev w = q at hs ne
    cases hs <;> simp [Exec.Writes,Exec.acc?,Exec.In,Exec.fp,he,Op.mapR,Op.writes,ld,probe,poll,st,Ev.fp] at wr mem
    · subst_vars; rw [Exec.fp,Exec.wv,he]; exact ⟨rfl,show program.init Y = .num 0 by native_decide⟩
    · exact (ne rfl).elim
    · exact (outside.2.2 mem.symm).elim
  have inputs : ownAt rs t0 0 0 0 = some (ld X v) ∧ ownAt rs t0 1 0 0 = some (probe n a) := by
    obtain ⟨_,_,_,hn,_⟩ := hx
    obtain ⟨i,j,eq,_,ho⟩ := Prog.own_name hn er
    obtain rfl := (Prod.mk.inj eq).2
    have len := (positions_prefix h.left (ownAt_mem ho)).2
    have left := h.left
    obtain ⟨suffix,eq⟩ := left
    have first (i : Nat) (hi : i < 2) : (rs t0)[i]? = (last v n a b)[i]? := by
      rw [←eq,List.getElem?_append_left (by omega)]
    simp [ownAt,first 0 (by decide),first 1 (by decide)]; exact ⟨rfl,rfl⟩
  obtain ⟨u,eu⟩ := hx.own_event inputs.1
  have du := atR.2.2 u (hx.upTo.order eu er (.inl (by decide)))
  have noX : n = 0 := by
    refine from_zero ha (done du eu) (by rw [upto.space]; native_decide) ?_ lx
    intro w wr mem
    have hs := h.site upto w
    generalize he : H.ev w = q at hs
    cases hs <;> simp [Exec.Writes,Exec.acc?,Exec.In,Exec.fp,he,Op.mapR,Op.writes,ld,probe,poll,st,Ev.fp] at wr mem
    · subst_vars; rw [Exec.fp,Exec.wv,he]; exact ⟨rfl,show program.init X = .num 0 by native_decide⟩
    · exact (outside.2.2 mem).elim
    · rw [Exec.fp,Exec.wv,Exec.acc?,he,noY]; exact ⟨rfl,rfl⟩
  obtain ⟨p,ep⟩ := hx.own_event inputs.2
  have dp := atR.2.2 p (hx.upTo.order ep er (.inr ⟨rfl,by decide⟩))
  have bad := blocked r atR trivial
  have nf : G.grant? r = none := by rw [Exec.grant?,er]; rfl
  have fp : G.fp r = Z := by rw [Exec.fp,er]; rfl
  simp only [Exec.Blocked,nf,Option.elim_none,Exec.In,fp] at bad
  obtain ⟨_,z,ret,ans⟩ := bad
  obtain ⟨k,rfl,hk⟩ := last_zero h upto ha (done dp ep) ret
  rw [Exec.acc?,er,noX] at ans
  simp only [poll,Op.mapR,Option.map_some,Op.withVal,Op.answers,cond,Cond.eval_cmp,Cmp.on,
    Bool.false_eq_true,↓reduceIte,Cmp.test,hk] at ans
  contradiction

theorem safe : program.Safe := by
  refine ⟨no_failure,⟨6,fun rs hr _ G hx ha => ?_⟩,no_hang⟩
  obtain ⟨_,_,_,_,_,_,h,_⟩ := layout hr
  have ok := fault_free h hx ha
  refine ⟨fun t => ?_,fun w => ok (.inl w),fun _ => ok⟩
  rcases two t with rfl|rfl
  · exact h.left.length_le
  · exact h.right.length_le.trans (by decide : 3 ≤ 6)

#print axioms safe

/-- Change just the loop. The initial load and the comparison feeding the trap
stay, and the publication remains before that comparison. -/
private def deletion := (testOf (text.replace "  L:\n  ld.global.u32 %r1, [z];\n  setp.ne.u32 %p0, %r1, %r0;\n  @%p0 bra L;\n" "")).toOption.get (by native_decide)

/-- The deletion, as the search launches it in a run that fails. -/
def deletedRun := (deletion.sample "undefined" (full := true)).get (by native_decide) |>.2
def deleted := deletedRun.prog deletion.R.d

theorem after_deletion : deleted.OrdinaryFailure :=
  Cert.Witness.ordinary_of (w := deletedRun.witness) (t := ⟨0,by native_decide⟩) (by native_decide)

theorem after_deletion_undefined : deleted.Undefined := after_deletion.undefined

#print axioms after_deletion
#print axioms after_deletion_undefined

end Lachesis.Poll
