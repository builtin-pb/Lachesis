import Proofs.Kit.Walk
import Proofs.Kit.Lines
import Proofs.Kit.Param
import Proofs.Kit.Loops
import Proofs.Kit.FaultReach
import Proofs.Kit.Exit

/-!
# Safety on disjoint global words

For these litmus programs, safety beyond local failure follows from the shape
and length of the runs. A read-only region can also be polled weakly. The number of threads, the access widths and the
values returned by the instructions are unrestricted.
-/

namespace Lachesis.StrongWords

variable {T C D L R : Type} [DecidableEq T] [DecidableEq C] [DecidableEq D] [DecidableEq L]
  [Inhabited C] [Inhabited D] [Inhabited L] [DecidableEq R]

private def singleton (x : Ev L) : StepOut L := ⟨[[x]],[]⟩
private def rd (a : List L) (v : Val) : Ev L := .acc ⟨a,.read (.strong .relaxed .gpu) .ret v⟩
private def wr (l : L) (n : Nat) : Ev L := .acc ⟨[l],.write (.strong .relaxed .gpu) n⟩

omit [DecidableEq L] [Inhabited L] in
/-- One peer reads a word and publishes its low byte. -/
theorem forward {f : Env Nat L} {z : TState Nat} {qs : List (StepOut L)} {X : L} {Y : List L} {src dst k : Nat}
    (h : Run f f.start qs z)
    (lc : f.code[f.start.pc]? = some (none,.ld (.strong .relaxed .gpu) (.sp .global) k [0] (.imm src)))
    (hc : f.code[f.entry+1]? = some (none,.st (.strong .relaxed .gpu) (.sp .global) 1 (.imm dst) [.reg 0]))
    (endpc : f.code[f.entry+2]? = some (none,.exit))
    (ly : f.bytes (.sp .global) k k src = some Y) (lx : f.bytes (.sp .global) 1 1 dst = some [X]) :
    ¬Prog.NoStep f z ∧ ∃ v n, Loaded k v n ∧ (n ≠ 0 → qs[0]? = some (singleton (rd Y v))) ∧
      qs <+: [singleton (rd Y v),singleton (wr X (n % 256)),singleton .exit] := by
  rcases qs with _|⟨r,qs⟩
  · have he : z = f.start := h
    subst z
    have hv : Valid f f.start (singleton (rd Y (.num 0))) (f.start.set 0 0).adv :=
      ld_steps lc rfl ly (.num 0) 0
    exact ⟨fun no => no.2 _ _ hv,.num 0,0,by simp [Loaded],by simp,List.nil_prefix⟩
  obtain ⟨_,hv,h⟩ := h
  obtain ⟨fp,v,n,rfl,hfp,load,rfl⟩ := valid_ld lc hv
  obtain rfl := Option.some.inj (hfp.symm.trans ly)
  let s := (f.start.set 0 n).adv
  have hs : Valid f s (singleton (wr X (n % 256))) s.adv :=
    valid_of (told := .all) (pick := .all) hc (by simp [Instr.step,Env.elems_one,TState.val,lx,singleton,wr,s,TState.adv,TState.set])
  rcases qs with _|⟨r,qs⟩
  · have he : z = s := h
    subst z
    exact ⟨fun no => no.2 _ _ hs,v,n,load,fun _ => rfl,(List.prefix_cons_inj _).mpr List.nil_prefix⟩
  obtain ⟨_,hv,h⟩ := h
  obtain ⟨fp,rfl,hfp,rfl⟩ := valid_st hc hv
  obtain rfl := Option.some.inj (hfp.symm.trans lx)
  have exit : Valid f s.adv (singleton .exit) {s.adv with pc := f.code.length} := valid_of (told := .all) (pick := .all) endpc rfl
  rcases qs with _|⟨r,qs⟩
  · have he : z = s.adv := h
    subst z
    exact ⟨fun no => no.2 _ _ exit,v,n,load,fun _ => rfl,⟨[singleton .exit],rfl⟩⟩
  obtain ⟨_,hv,h⟩ := h
  obtain ⟨rfl,rfl⟩ := valid_exit endpc hv
  have done : Exited f {s.adv with pc := f.code.length} := by simp [Exited]
  obtain ⟨rfl,rfl⟩ := run_exited h done
  exact ⟨fun no => no.1 done,v,n,load,fun _ => rfl,⟨[],rfl⟩⟩

#print axioms forward

inductive Site (words fixed : List (List L)) : Ev L → Prop
  | load {fp} (h : fp ∈ words) (v : Val) : Site words fixed (.acc ⟨fp,.read (.strong .relaxed .gpu) .ret v⟩)
  | store {fp} (h : fp ∈ words) (n : Nat) : Site words fixed (.acc ⟨fp,.write (.strong .relaxed .gpu) n⟩)
  | probe {fp} (h : fp ∈ fixed) (v : Val) : Site words fixed (.acc ⟨fp,.read .weak .ret v⟩)
  | attempt {fp} (h : fp ∈ fixed) (c w s n back) (v : Val) :
      Site words fixed (.acc ⟨fp,.read .weak (.test (.cmp c w s n back)) v⟩)
  | poll {fp} (h : fp ∈ fixed) (c w s n back) (v : Val) :
      Site words fixed (.acc ⟨fp,.read .weak (.wait (.cmp c w s n back)) v⟩)
  | exit : Site words fixed .exit

def Good (words : List (List L)) (r : StepOut L) :=
  r.unit = [] ∧ ∀ a ∈ r.own.flatten, Site words [] a

omit [DecidableEq R] in
/-- There can also be weak reads on separate, read-only words. -/
theorem fault_free {program : Prog T C D L R} (words fixed : List (List L))
    (init : ∀ l, (program.init l).owed = false)
    (separate : ∀ w ∈ words, w ∉ fixed)
    (disjoint : ∀ l : L, ∀ w ∈ words ++ fixed, l ∈ w →
      program.space l = .global ∧ program.init l = .num 0 ∧ ∀ v ∈ words ++ fixed, l ∈ v → w = v)
    {rs : T → List (StepOut L)} {E : Type} {G : Exec (ids T C D L) E} (hx : program.Executes rs G)
    (ha : G.Admitted) (site : ∀ a, (∃ l, G.ev a = .init l (program.init l)) ∨
      ∃ t i k v, G.ev a = .own t (t,i) k v ∧ Site words fixed v) : ¬G.Faulty := by
  have access {a : E} {l : L} (hi : ¬G.IsInit a) (hl : G.In a l) :
      G.fp a ∈ words ++ fixed ∧ G.proxy a = .generic ∧
      ((G.fp a ∈ words ∧ G.scope? a = some .gpu) ∨ (G.fp a ∈ fixed ∧ ¬G.Writes a)) := by
    rcases site a with ⟨_,he⟩ | ⟨t,i,k,v,he,hs⟩
    · exact (hi ⟨_,_,he⟩).elim
    cases hs with
    | load mem _ | store mem _ =>
      exact ⟨List.mem_append_left _ (by rw [Exec.fp,he]; exact mem),by rw [Exec.proxy,he],
        .inl ⟨by rw [Exec.fp,he]; exact mem,by rw [Exec.scope?,Exec.acc?,he]; rfl⟩⟩
    | probe mem _ | attempt mem _ _ _ _ _ _ | poll mem _ _ _ _ _ _ =>
      exact ⟨List.mem_append_right _ (by rw [Exec.fp,he]; exact mem),by rw [Exec.proxy,he],
        .inr ⟨by rw [Exec.fp,he]; exact mem,by simp [Exec.Writes,Exec.acc?,he,Op.mapR,Op.writes]⟩⟩
    | exit => simp [Exec.In,Exec.fp,he,Ev.fp] at hl

  have source_value {a b : E} {l : L} (hi : ¬G.IsInit a) (hl : G.In a l) (hb : G.In b l) : ∃ n, G.wv b = .num n := by
    rcases site b with ⟨m,he⟩ | ⟨t,i,k,v,he,hs⟩
    · simp only [Exec.In,Exec.fp,he,List.mem_singleton] at hb
      subst m
      exact ⟨0,by rw [Exec.wv,he]; exact (disjoint l _ (access hi hl).1 hl).2.1⟩
    cases hs <;> rw [Exec.wv,Exec.acc?,he] <;> exact ⟨_,rfl⟩

  have numbers {fp : List L} {s : Strength Rd} {u}
      {a : E} {t : T} {i k v} (h : G.ev a = .own t (t,i) k (.acc ⟨fp,.read s u v⟩)) : ∃ n, v = .num n := by
    have read : G.Reads a := by rw [Exec.Reads,Exec.acc?,h]; rfl
    have hi : ¬G.IsInit a := by simp [Exec.IsInit,h]
    obtain ⟨n,eq⟩ := (ha.wf.rv_wf a read).number (by
      intro w l rf
      obtain ⟨_,_,hw,hl⟩ := ha.wf.rf_wf w l a rf
      obtain ⟨_,e⟩ := source_value hi hl hw
      rw [e]; rfl)
    exact ⟨n,(show G.rv a = v by rw [Exec.rv,Exec.acc?,h]; rfl).symm.trans eq⟩

  have shape : ∀ a, G.issueOf a = none ∧ ¬G.mbUpdate a ∧
      (∀ x ∈ G.acc? a, x.2.defined = true) ∧ (G.strong a → ¬G.IsInit a) ∧ (G.wv a).owed = false := by
    intro a
    rcases site a with ⟨l,he⟩ | ⟨t,i,k,v,he,hs⟩
    · simp [Exec.issueOf,Exec.mbUpdate,Exec.upd?,Exec.acc?,Exec.strong,Exec.scope?,Exec.wv,he,init]
    cases hs
    case' load => obtain ⟨_,rfl⟩ := numbers he
    case' probe => obtain ⟨_,rfl⟩ := numbers he
    case' attempt => obtain ⟨_,rfl⟩ := numbers he
    case' poll => obtain ⟨_,rfl⟩ := numbers he
    all_goals simp [Exec.issueOf,Exec.mbUpdate,Exec.upd?,Exec.acc?,Exec.IsInit,Exec.wv,he,
      Op.mapR,Op.defined,Cond.eval_cmp,Val.obj,Val.owed]
  apply Exec.not_faulty
  · rintro ⟨l,a,b,write,_,hi,hj,hl,hm,_,bad,_⟩
    obtain ⟨fa,pa,sa⟩ := access hi hl
    obtain ⟨fb,pb,sb⟩ := access hj hm
    have same := (disjoint l _ fa hl).2.2 _ fb hm
    rw [same] at sa
    obtain ⟨sa,sb⟩ : G.scope? a = some .gpu ∧ G.scope? b = some .gpu := by
      rcases sa with ⟨fa,sa⟩|⟨fa,sa⟩ <;> rcases sb with ⟨fb,sb⟩|⟨fb,sb⟩
      · exact ⟨sa,sb⟩
      · exact (separate _ fa fb).elim
      · exact (separate _ fb fa).elim
      · exact (sa write).elim
    apply bad
    refine .inl ⟨.inr ?_,pa.trans pb.symm,fun _ _ => ?_⟩
    · simp [sa,sb,Exec.ScopeIncludes]
    · simp [Exec.SameFp,Exec.In,same]
  · rintro r ⟨_,w,l,rf,hl⟩
    obtain ⟨_,rd,hw,hr'⟩ := ha.wf.rf_wf w _ _ rf
    obtain ⟨_,he⟩ := source_value rd.not_init hr' hw
    rw [he] at hl; cases hl.1
  · rintro ⟨u,h,_⟩; exact (shape u).2.1 h
  · rintro (⟨u,a,h,v⟩ | ⟨w,z,h,_,ho,_⟩ | ⟨u,l,hs,hl,sp⟩)
    · rw [(shape u).2.2.1 a h] at v; contradiction
    · obtain ⟨hw,hz,l,hm,hn⟩ := ha.wf.co_wf _ _ h
      have ni : ¬G.IsInit z := by
        intro hi
        by_cases he : z = w
        · exact ha.wf.co_irrefl _ (he ▸ h)
        have hb := ha.wf.co_init _ _ hi hw ⟨l,hn,hm⟩ he
        exact ha.wf.co_irrefl w (ha.wf.co_trans _ _ _ h hb ⟨l,hm,hm⟩)
      obtain ⟨_,he⟩ := source_value ni hn hm
      rw [he] at ho; contradiction
    · have ni := (shape u).2.2.2.1 hs
      rw [hx.space,(disjoint l _ (access ni hl).1 hl).1] at sp
      contradiction
  · rintro ⟨_,w,_,_,_,h,_⟩; rw [(shape w).1] at h; contradiction
  · rintro ⟨u,l,(hr|⟨_,_,_,he,_⟩),_⟩
    · have sp := hr.2.2.1
      simp [hx.space,(disjoint l _ (access hr.not_init hr.2.1).1 hr.2.1).1] at sp
    · rw [(shape u).1] at he; contradiction
  · rintro ⟨w,hw,_⟩; rw [(shape w).2.2.2.2] at hw; contradiction
  · rintro ⟨a,_,_,_,bad⟩
    rcases site a with ⟨_,he⟩ | ⟨_,_,_,_,he,hs⟩ <;> cases bad.symm.trans he
    cases hs

#print axioms fault_free

theorem safe_of_bound {program : Prog T C D L R} (words : List (List L)) (n : Nat)
    (init : ∀ l, (program.init l).owed = false)
    (disjoint : ∀ l : L, ∀ w ∈ words, l ∈ w →
      program.space l = .global ∧ program.init l = .num 0 ∧ ∀ v ∈ words, l ∈ v → w = v)
    (ready : ∀ t, ∀ ⦃xs z⦄, Run (program.env t) (program.env t).start xs z →
      ∀ r ∈ xs, Good words r)
    (bound : ∀ ⦃rs⦄, program.Runs rs → ∀ ⦃E : Type⦄ ⦃G : Exec (ids T C D L) E⦄,
      program.Executes rs G → G.Admitted → ∀ t, (rs t).length ≤ n)
    (no_failure : ¬program.Undefined) : program.Safe := by
  have site {rs : T → List (StepOut L)} {E : Type} {G : Exec (ids T C D L) E}
      (hr : program.Runs rs) (hx : program.Executes rs G) (a : E) :
      (∃ l, G.ev a = .init l (program.init l)) ∨ ∃ t i k v, G.ev a = .own t (t,i) k v ∧ Site words [] v := by
    have events : ∀ t, ∀ r ∈ rs t, Good words r := fun t => ready t (hr.1 t).choose_spec
    obtain ⟨name,_,_,hn,_⟩ := hx
    rcases Prog.name_cases hn (fun t _ r h => (events t r (List.mem_of_getElem? h)).1) a with
      ⟨l,_,he⟩ | ⟨t,i,k,j,v,_,h,he⟩
    · exact .inl ⟨_,he⟩
    simp only [ownAt,Option.bind_eq_some_iff] at h
    obtain ⟨r,hm,stg,hs,hj⟩ := h
    exact .inr ⟨t,i,k,v,he,(events t r (List.mem_of_getElem? hm)).2 v
      (List.mem_flatten.mpr ⟨stg,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)⟩

  refine Prog.safe_of no_failure ⟨n,fun rs hr _ G hx ha _ => ?_⟩ ?_
  · have ok := fault_free words [] init (by simp) (by simpa using disjoint) hx ha (site hr hx)
    exact ⟨bound hr hx ha,fun h => ok (.inl h),fun _ => ok⟩
  · rintro ⟨rs,hsched,E,G,D,_,hx,⟨_,blocked,_,⟨u,hu,hnd⟩,_⟩,_,hend⟩
    have hr := Prog.Runs.of_post hsched hend
    obtain ⟨b,⟨_,hb,_⟩,_⟩ := (((blocked.2 u hu).1 hnd).resolve_right (Exec.KeptBack.none u)).2
    rcases site hr hx b with ⟨_,he⟩ | ⟨t,i,k,v,he,hs⟩
    · simp [Exec.blocks,Exec.acc?,he] at hb
    cases hs <;> first | contradiction | simp [Exec.blocks,Exec.acc?,he,Op.mapR,Op.blocks] at hb

theorem safe {program : Prog T C D L R} (words : List (List L)) (n : Nat)
    (init : ∀ l, (program.init l).owed = false)
    (disjoint : ∀ l : L, ∀ w ∈ words, l ∈ w →
      program.space l = .global ∧ program.init l = .num 0 ∧ ∀ v ∈ words, l ∈ v → w = v)
    (ready : ∀ t, ∀ ⦃xs z⦄, Run (program.env t) (program.env t).start xs z →
      xs.length ≤ n ∧ ∀ r ∈ xs, Good words r)
    (no_failure : ¬program.Undefined) : program.Safe := by
  exact safe_of_bound words n init disjoint (fun t _ _ run => (ready t run).2)
    (fun _ hr _ _ _ _ t => (ready t (hr.1 t).choose_spec).1) no_failure

#print axioms safe_of_bound
#print axioms safe

open Replay

def afterMask (e : Env Nat L) (n : Nat) := (e.start.set 0 n).adv.adv

omit [DecidableEq L] [Inhabited L] in
private theorem masked (e : Env Nat L) (n : Nat) :
    ((e.start.set 0 n).adv.set 0 (AluOp.apply (.and 32) [n,1])).adv = afterMask e (n % 2) := by
  have eq : AluOp.apply (.and 32) [n,1] = n % 2 := by
    change (n &&& (2^1-1)) % 2^32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [eq]
  simp [afterMask, TState.adv, TState.set]
  funext r
  by_cases h : r = 0 <;> simp [h]

omit [Inhabited L] in
/-- What a replay with the choices `ps` finds of the state it ends in holds of a run with the same records. -/
theorem reached {e : Env R L} {s z : TState R} {qs : List (StepOut L)} {n pc : Nat} (ps : List Taken)
    {p : TState R → Bool} (fw : walk e s n = some (qs,some pc)) (h : Run e s qs z)
    (check : (Cert.runOf e s ps).any fun (xs,t) => decide (xs = qs) && p t) : p z := by
  obtain ⟨⟨xs,t⟩,ht,hp⟩ := (Option.any_eq_true _ _).mp check
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨rfl,hp⟩ := hp
  exact walk_unique fw (Cert.run_of ht) h ▸ hp

omit [DecidableEq L] [Inhabited L] in
/-- Check the two paths after the low bit of a byte load. Only a nonzero
input can reach the failed instruction, after the common records. -/
theorem low_bit {e : Env Nat L} {qs pre more : List (StepOut L)} {z : TState Nat}
    {X : L} {src n pc : Nat} (h : Run e e.start qs z)
    (lc : e.code[e.start.pc]? = some (none,.ld (.strong .relaxed .gpu) (.sp .global) 1 [0] (.imm src)))
    (lx : e.bytes (.sp .global) 1 1 src = some [X])
    (ac : e.code[e.entry+1]? = some (none,.alu (.and 32) 0 [.reg 0,.imm 1]))
    (pass : walk e (afterMask e 0) n = some (pre ++ more,none))
    (fail : walk e (afterMask e 1) n = some (pre,some pc)) :
    (∃ v, qs <+: singleton (rd [X] v) :: ⟨[],[]⟩ :: (pre ++ more)) ∧
    (Prog.NoStep e z → z.pc = pc ∧ Run e (afterMask e 1) pre z ∧
      ∃ v n, qs = singleton (rd [X] v) :: ⟨[],[]⟩ :: pre ∧ Loaded 1 v n ∧ 0 < n) := by
  rcases qs with _|⟨r,qs⟩
  · have he : z = e.start := h
    subst z
    have hv : Valid e e.start (singleton (rd [X] (.num 0))) (e.start.set 0 0).adv :=
      ld_steps lc rfl lx (.num 0) 0
    exact ⟨⟨.num 0,List.nil_prefix⟩,fun no => (no.2 _ _ hv).elim⟩
  obtain ⟨_,hv,h1⟩ := h
  obtain ⟨fp,v,n,rfl,hfp,load,rfl⟩ := valid_ld lc hv
  obtain rfl := Option.some.inj (hfp.symm.trans lx)
  rcases qs with _|⟨r,qs⟩
  · refine ⟨⟨v,(List.prefix_cons_inj _).mpr List.nil_prefix⟩,fun no => ?_⟩
    obtain ⟨_,impossible,_⟩ := calc_step (rs := []) h1 no ac
    contradiction
  obtain ⟨_,hv,h2⟩ := h1
  obtain ⟨rfl,_,rfl⟩ := valid_alu ac hv
  change Run e (((e.start.set 0 n).adv.set 0 (AluOp.apply (.and 32) [n,1])).adv) qs z at h2
  rw [masked] at h2
  have cases : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases cases with hn|hn <;> rw [hn] at h2
  · obtain ⟨hp,hq⟩ := walk_of pass h2
    exact ⟨⟨v,(List.prefix_cons_inj _).mpr ((List.prefix_cons_inj _).mpr hp)⟩,fun no => by cases (hq no).2⟩
  obtain ⟨hp,hq⟩ := walk_of fail h2
  refine ⟨⟨v,(List.prefix_cons_inj _).mpr ((List.prefix_cons_inj _).mpr
    (hp.trans ⟨more,rfl⟩))⟩,fun no => ?_⟩
  obtain ⟨rfl,pc⟩ := hq no
  exact ⟨(Option.some.inj pc).symm,h2,v,n,rfl,load,by omega⟩


omit [DecidableEq R] in
/-- A peer can only copy zero if nobody else publishes. The other thread's
first byte cannot be used to justify the absence of its sole publication. -/
theorem forwarded_zero {program : Prog T C D L R} {E : Type} {G : Exec (ids T C D L) E}
    {rs : T → List (StepOut L)} {t0 t1 : T} {X : L} {Y : List L} {v u : Val} {m n : Nat}
    (he : program.Executes rs G) (ha : G.Admitted) (load : Loaded 1 v n)
    (h : ownAt rs t0 0 0 0 = some (rd [X] v)) (copied : Loaded Y.length u m)
    (first : m ≠ 0 → ownAt rs t1 0 0 0 = some (rd Y u))
    (events : ∀ t, ∀ r ∈ rs t, r.unit = [] ∧ ∀ a ∈ r.own.flatten,
      a ∈ [rd [X] v,rd Y u,wr X (m % 256),.exit])
    (diff : X ∉ Y) (x0 : program.init X = .num 0) (bits : (program.space X).bits = 8)
    (init : ∀ l ∈ Y, program.init l = .num 0 ∧ (program.space l).bits = 8) : n = 0 := by
  have keep := he
  obtain ⟨_,_,cov,ev,_⟩ := keep
  have writes : ∀ w, G.Writes w → G.IsInit w ∨ G.fp w = [X] ∧ G.wv w = .num (m % 256) := by
    intro b hw
    rcases Prog.name_cases ev (fun t _ r h => (events t r (List.mem_of_getElem? h)).1) b with
      ⟨_,_,val⟩|⟨t,i,k,j,a,_,atw,val⟩
    · exact .inl ⟨_,_,val⟩
    simp only [ownAt,Option.bind_eq_some_iff] at atw
    obtain ⟨r,hr,es,hs,hj⟩ := atw
    have hm := (events t r (List.mem_of_getElem? hr)).2 a
      (List.mem_flatten.mpr ⟨es,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;>
      simp [Exec.Writes,Exec.acc?,Exec.fp,Exec.wv,val,rd,wr,Op.mapR,Op.writes,Ev.fp] at hw ⊢
  have zero : m = 0 := by
    by_contra nz
    have h : ownAt rs t1 0 0 0 = some (rd Y u) := first nz
    obtain ⟨r,pos⟩ := cov (.own t1 0 0 0) (by simp [Prog.evAt,h])
    have read := Prog.ev_own ev pos h
    have hr : G.Reads r := by rw [Exec.Reads,Exec.acc?,read]; rfl
    have hi : ¬G.IsInit r := by simp [Exec.IsInit,read]
    have fp : G.fp r = Y := by rw [Exec.fp,read]; rfl
    have rv : G.rv r = u := by rw [Exec.rv,Exec.acc?,read]; rfl
    have inits : ∀ b l, G.rf b l r → G.IsInit b := by
      intro b l rf
      obtain ⟨wr,_,hb,hl⟩ := ha.wf.rf_wf _ _ _ rf
      apply (writes b wr).resolve_right
      rintro ⟨ef,_⟩
      simp only [Exec.In,ef,List.mem_singleton] at hb
      subst l
      exact diff (show X ∈ Y by simpa [Exec.In,fp] using hl)
    obtain ⟨k,hk,heq⟩ := rv_of_inits ha hr fp 0 inits (by
      intro i l a b hl hw
      rw [he.initial_value hw,(init l (List.mem_of_getElem? hl)).1]
      simp) (fun l hl => by rw [he.space]; exact (init l hl).2)
    rw [rv] at hk
    rw [hk] at copied
    change m = k % 2 ^ (8 * Y.length) at copied
    rw [pow_mul] at copied
    exact nz (copied.trans (heq.trans (Nat.zero_mod _)))
  obtain ⟨r,pos⟩ := cov (.own t0 0 0 0) (by simp [Prog.evAt,h])
  have read := Prog.ev_own ev pos h
  have hr : G.Reads r := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have hi : ¬G.IsInit r := by simp [Exec.IsInit,read]
  have fp : G.fp r = [X] := by rw [Exec.fp,read]; rfl
  obtain ⟨b,rf⟩ := ha.wf.rf_total r X hr (by simp [Exec.In,fp])
  obtain ⟨wr,_,mem,_⟩ := ha.wf.rf_wf b X r rf
  have hw : G.fp b = [X] ∧ G.wv b = .num 0 := by
    rcases writes b wr with ⟨l,a,init⟩|⟨fp,hval⟩
    · simp only [Exec.In,Exec.fp,init,List.mem_singleton] at mem
      subst l
      exact ⟨by rw [Exec.fp,init],by rw [Exec.wv,init,he.initial_value init]; exact x0⟩
    · exact ⟨fp,by rw [hval,zero]⟩
  have eh := ha.rv_eq hr (w := b) (by simpa [Exec.In,fp] using rf) (hw.1.trans fp.symm)
    (.inr ⟨0,8,hw.2,by simp [fp,he.space,bits],by simp [fp]⟩)
  have rv : G.rv r = v := by rw [Exec.rv,Exec.acc?,read]; rfl
  rw [rv,hw.2] at eh
  rw [eh] at load
  exact load

#print axioms low_bit
#print axioms forwarded_zero

/-- **What a thread issues**: no unit's work and only events that `p` holds of, where that is so of every step's record
and `p` holds of a failure. -/
theorem _root_.Lachesis.Prog.Later.events {L R : Type} [DecidableEq R] {e : Env R L} {s : TState R}
    {rs : List (StepOut L)} {p : Ev L → Prop} (h : Prog.Later e s rs)
    (step : ∀ {a r b}, Valid e a r b → r.unit = [] ∧ ∀ x ∈ r.own.flatten, p x) (fail : p .fail) :
    ∀ r ∈ rs, r.unit = [] ∧ ∀ x ∈ r.own.flatten, p x := by
  obtain ⟨z,h⟩ := h
  induction rs generalizing s with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨u,hv,h⟩ := h
    refine List.forall_mem_cons.mpr ⟨?_,ih h⟩
    rcases hv with hv|hf
    · exact step hv
    rcases hf.record with rfl|⟨_,_,_,hv,rfl⟩
    · simpa [StepOut.fail] using fail
    refine ⟨(step hv).1,?_⟩
    simp only [StepOut.fail,List.flatten_append,List.forall_mem_append]
    exact ⟨(step hv).2,by simpa using fail⟩

/-- What a thread issues from a state it cannot exit from (`Prog.Obstructed`), cut at the first line that fails. -/
theorem _root_.Lachesis.Prog.first_failure {T C D L R : Type} [DecidableEq T] [DecidableEq C] [DecidableEq D]
    [DecidableEq L] [Inhabited C] [Inhabited D] [Inhabited L] [DecidableEq R] {P : Prog T C D L R} {t : T}
    {pre rs : List (StepOut L)} {z : TState R} (quiet : ∀ gi ∈ (P.env t).code, gi.2.quiet = true)
    (h : Run (P.env t) (P.env t).start pre z) (no : ¬P.CanExit t z ∨ ∃ r ∈ pre, r.fails = true)
    (issued : ∃ s tail, Run (P.env t) (P.env t).start pre s ∧ rs = pre ++ tail ∧
      (tail = [] ∨ ¬P.CanExit t s ∧ Prog.Later (P.env t) s tail ∨ ∃ r ∈ pre, r.fails = true)) :
    ∃ ys v tail, Run (P.env t) (P.env t).start ys v ∧ ¬P.CanExit t v ∧ rs = ys ++ tail ∧
      (tail = [] ∨ Prog.NoStep (P.env t) v ∧ Prog.Later (P.env t) v tail) := by
  have no_fail (bad : ∃ r ∈ pre, r.fails = true) : False := by
    obtain ⟨r,m,f⟩ := bad
    cases (Run.quiet quiet h r m).symm.trans f
  obtain ⟨s,tail,run,rfl,rfl|⟨no',u,later⟩|bad⟩ := issued
  · exact ⟨pre,z,[],h,no.resolve_right no_fail,rfl,.inl rfl⟩
  · obtain ⟨xs,more,v,rfl,g,past,_⟩ := later.split
    exact ⟨_,v,more,run.append g,fun ⟨ys,w,hw,ex⟩ => no' ⟨_,w,g.append hw,ex⟩,by simp,past.imp_right (·.noStep g quiet)⟩
  · exact (no_fail bad).elim

/-- **Where nothing past a failure accesses memory, no failure needs what follows one**: the runs alone reach it. -/
theorem _root_.Lachesis.Prog.Undefined.ordinary_of_silent {T C D L R : Type} [DecidableEq T] [DecidableEq C]
    [DecidableEq D] [DecidableEq L] [Inhabited C] [Inhabited D] [Inhabited L] [DecidableEq R] {P : Prog T C D L R}
    (h : P.Undefined)
    (silent : ∀ {rs : T → List (StepOut L)} {E : Type} {G : Exec (ids T C D L) E}, P.Issued rs → P.Executes rs G →
      G.Admitted → ∀ t pre s tail, Run (P.env t) (P.env t).start pre s → rs t = pre ++ tail → Prog.Past (P.env t) pre s tail →
        ∀ r ∈ tail, r.unit = [] ∧ ∀ a ∈ r.own.flatten, a.fp = []) :
    P.OrdinaryFailure := by
  obtain old|⟨pre,rs,new,hi,hb,E,G,hx,ha⟩ := h.crossed
  · exact old
  have quiet {t : T} {i : Nat} {r : StepOut L} (le : (pre t).length ≤ i) (hr : (rs t)[i]? = some r) :
      r.unit = [] ∧ ∀ a ∈ r.own.flatten, a.fp = [] := by
    obtain ⟨s,tail,run,eq,ht⟩ := hb t
    rw [eq,List.getElem?_append_right le] at hr
    have mem := List.mem_of_getElem? hr
    exact silent hi hx ha t _ s tail run eq (ht (List.ne_nil_of_mem mem)) r mem
  have own {t : T} {i k j : Nat} {a : Ev L} (le : (pre t).length ≤ i) (h : ownAt rs t i k j = some a) : a.fp = [] := by
    simp only [ownAt,Option.bind_eq_some_iff] at h
    obtain ⟨r,hr,st,hs,hj⟩ := h
    exact (quiet le hr).2 a (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)
  refine (Prog.Stuck.cut new (fun t => ?_) hi.2.1 hi.2.2 hx ha).resolve_right ?_
  · obtain ⟨s,tail,run,eq,ht⟩ := hb t
    exact ⟨s,tail,run,eq,fun ne => (ht ne).halt⟩
  rintro ⟨name,_,hn,⟨t,i⟩,b,⟨_,⟨w,l,r,rf,fw,_⟩|⟨_,_,_,_,_,_,_,_,_,ho,_⟩⟩,le,_⟩
  · have hv := hn w
    have hl := (ha.wf.rf_wf w l r rf).2.2.1
    cases e : name w with
    | init => simp [e,Name.record] at fw
    | own u i' k j =>
      obtain ⟨rfl,rfl⟩ : u = t ∧ i' = i := by simpa [e,Name.record] using fw
      simp only [e,Prog.evAt,Option.map_eq_some_iff] at hv
      obtain ⟨a,ho,hv⟩ := hv
      cases h : G.ev w <;> simp [h,Event.mapE] at hv
      simp [Exec.In,Exec.fp,h,← hv.2.2.2,own le ho] at hl
    | unit u i' q j =>
      obtain ⟨rfl,rfl⟩ : u = t ∧ i' = i := by simpa [e,Name.record] using fw
      simp only [e,Prog.evAt,Option.bind_eq_some_iff] at hv
      obtain ⟨r,hr,hv⟩ := hv
      simp [(quiet le hr).1] at hv
  · simpa [Ev.fp] using own le ho

#print axioms Prog.Later.events
#print axioms Prog.first_failure
#print axioms Prog.Undefined.ordinary_of_silent

/-- A stuck thread that leaves the peer nothing to copy, and past its failure accesses nothing, cannot justify its own
nonzero input. -/
theorem no_echo {program : Prog T C D L R} {t0 t1 : T} {X : L} {Y : List L}
    (two : ∀ t, t = t0 ∨ t = t1) (quiet : ∀ t, ∀ gi ∈ (program.env t).code, gi.2.quiet = true)
    (path : ∀ ⦃qs z⦄, Run (program.env t0) (program.env t0).start qs z → Prog.NoStep (program.env t0) z →
      (∃ v n, qs[0]? = some (singleton (rd [X] v)) ∧ Loaded 1 v n ∧ 0 < n ∧
        ∀ r ∈ qs, r = singleton (rd [X] v) ∨ r = ⟨[],[]⟩) ∧
      ∀ ⦃tail⦄, Prog.Later (program.env t0) z tail → ∀ r ∈ tail, r.unit = [] ∧ ∀ a ∈ r.own.flatten, a.fp = [])
    (peer : ∀ ⦃qs z⦄, Run (program.env t1) (program.env t1).start qs z →
      ¬Prog.NoStep (program.env t1) z ∧ ∃ v n, Loaded Y.length v n ∧
        (n ≠ 0 → qs[0]? = some (singleton (rd Y v))) ∧
        qs <+: [singleton (rd Y v),singleton (wr X (n % 256)),singleton .exit])
    (diff : X ∉ Y) (x0 : program.init X = .num 0) (bits : (program.space X).bits = 8)
    (init : ∀ l ∈ Y, program.init l = .num 0 ∧ (program.space l).bits = 8) :
    ¬program.Undefined := by
  intro bad
  obtain ⟨rs,hr,⟨t,z,h,hz,_⟩,E,G,he,ha⟩ := (bad.ordinary_of_silent fun _ _ _ t _ _ _ run _ past => by
    obtain ⟨no,later⟩ := past.noStep run (quiet t)
    rcases two t with rfl|rfl
    exacts [(path run no).2 later,((peer run).1 no).elim]).stuck quiet
  rcases two t with ht|ht <;> subst t
  case inr => exact (peer h).1 hz
  obtain ⟨v,n,start,load,big,shape⟩ := (path h hz).1
  obtain ⟨_,u,m,copied,first,steps⟩ := peer (hr.1 t1).choose_spec
  refine (Nat.ne_of_gt big) (forwarded_zero (t0 := t0) (t1 := t1) (X := X) (Y := Y) he ha load
    (by simp [ownAt,start,singleton]) copied (fun nz => by simp [ownAt,first nz,singleton]) ?_ diff x0 bits init)
  intro i r hr
  rcases two i with hi|hi <;> subst i
  · rcases shape r hr with rfl|rfl <;> simp [singleton]
  · have hm := steps.subset hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl <;> simp [singleton]

#print axioms no_echo

end Lachesis.StrongWords
