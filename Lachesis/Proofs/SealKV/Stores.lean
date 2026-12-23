import Proofs.SealKV.Indices
import Proofs.Kit.SymInfer
import Proofs.Kit.SymLater

/-!
The store addresses depend only on launch parameters and lane indices.
This establishes that fact before using reads-from to recover the table
and workspace contents in a run.
-/

namespace Lachesis.SealKV

open Front Flow

private def inputTerm (i bytes : Nat) : Sym.Term Nat :=
  .ld (.sp .param) bytes 0 (.lit (262144*(i+1)))

private def initTerm (i : Nat) : Sym.Term Nat := Sym.mkOp .mov [.init i]

private def warpIndex : Sym.Term Nat :=
  Sym.mkOp (.shr 32 false) [Sym.mkOp (.madLo 32) [initTerm 0,initTerm 1,initTerm 2], .lit 5]

private def laneIndex : Sym.Term Nat := Sym.mkOp (.and 32) [initTerm 2,.lit 31]

private def storeBase : Sym.Term Nat :=
  Sym.mkOp (.add 64) [
    Sym.mkOp (.add 64) [Sym.mkOp .mov [inputTerm 3 8],
      Sym.mkOp (.mulWide 32 false) [warpIndex,.lit 256]],
    Sym.mkOp (.mulWide 32 false) [Sym.mkOp (.shl 32) [laneIndex,.lit 1],.lit 4]]

private def inRows : Sym.Fact Nat :=
  .sign (Sym.mkOp (.setp .lt 32 true) [warpIndex,inputTerm 4 4]) true

private def storePCs : List Nat := [227,231]

private def cutCheck (C : Sym.Cut Nat) : Bool :=
  decide (C.regs.lookup 189 = some storeBase ∧ inRows ∈ C.facts)

private def ann (d : KDecoded) : Sym.Ann Nat :=
  (Sym.infer d.body (· < 3) 0 storePCs).toOption.getD ⟨[],[]⟩

private def checkWrites (d : KDecoded) : Bool :=
  (d.body.zipIdx.all fun (gi,pc) => match gi.2 with
    | .st .. => storePCs.contains pc
    | _ => true) &&
  (d.body[227]? == some (none,.st .weak (.sp .global) 4 (.disp 189 64 0) [.reg 192])) &&
  (d.body[231]? == some (none,.st .weak (.sp .global) 4 (.disp 189 64 4) [.reg 195])) &&
  Sym.check d.body 0 (· < 3) (ann d) 235 &&
  storePCs.all (fun pc => ((ann d).cut pc).any cutCheck)

private theorem stores_checked :
    (decodeKernelText text).toOption.any checkWrites = true := by native_decide

/-- The lines a thread may pass after a failure (`Prog.Past`) keep the check's description: guards only on branches
and exits, and scalar ordinary loads. -/
private def pastLines (d : KDecoded) : Bool :=
  d.body.all fun gi => (gi.1.isNone || match gi.2 with | .bra _ | .exit => true | _ => false) &&
    match gi.2 with | .ld _ _ _ ds _ => ds.length == 1 | _ => true

private theorem past_checked : (decodeKernelText text).toOption.any pastLines = true := by
  native_decide

private def parameterMem (ℓ : KLaunch) (d : KDecoded) (fp : List Loc) : Option Nat :=
  if (d.params[3]?).any (fun v => v.locs 8 == fp) then some (output ℓ)
  else if (d.params[4]?).any (fun v => v.locs 4 == fp) then some (rows ℓ)
  else none

private theorem parameterMem_spec {ℓ : KLaunch} {d : KDecoded} {fp : List Loc} {a : Nat}
    (hd : Decoded d) (h : parameterMem ℓ d fp = some a) :
    ∃ i k q, 0 < k ∧ d.params[i]? = some q ∧ q.size = k ∧ fp = q.locs k ∧ a = ℓ.arg i := by
  have size {i b k al : Nat} {q : Var} (hq : d.params[i]? = some q) (hi : layout[i]? = some (b,k,al)) :
      q.size = k := by
    have h := congrArg (·[i]?) hd.layout
    rw [List.getElem?_map,hq,hi] at h
    exact congrArg (fun x : Nat × Nat × Nat => x.2.1) (Option.some.inj h)
  unfold parameterMem at h
  split at h
  next h3 =>
    obtain ⟨q,hq,hfp⟩ := (Option.any_eq_true _ _).mp h3
    exact ⟨3,8,q,by decide,hq,size hq (by rfl),(beq_iff_eq.mp hfp).symm,(Option.some.inj h).symm⟩
  next =>
    split at h
    next h4 =>
      obtain ⟨q,hq,hfp⟩ := (Option.any_eq_true _ _).mp h4
      exact ⟨4,4,q,by decide,hq,size hq (by rfl),(beq_iff_eq.mp hfp).symm,(Option.some.inj h).symm⟩
    next => contradiction

variable {ℓ : KLaunch} {d : KDecoded} {sh : Shape}

private theorem paramAt (hd : Decoded d) {t : Thread ℓ} {i p k al : Nat}
    (hi : layout[i]? = some (p,k,al)) (hk : 0 < k) (hal : al % k = 0) :
    ∃ q, d.params[i]? = some q ∧ q.size = k ∧
      Sym.elemAt ((ℓ.prog d).env t) (.sp .param) k 0 p = some (q.locs k) ∧
      (((ℓ.prog d).env t).elems (.sp .param) k 1 p).isSome := by
  have h := congrArg (·[i]?) hd.layout
  rw [List.getElem?_map,hi] at h
  obtain ⟨q,hq,hp⟩ := Option.map_eq_some_iff.mp h
  have hb : q.base = p := congrArg Prod.fst hp
  have hs : q.size = k := congrArg (fun p : Nat × Nat × Nat => p.2.1) hp
  have ha : q.align = al := congrArg (fun p : Nat × Nat × Nat => p.2.2) hp
  have hm := List.mem_of_getElem? hq
  have hbytes := (ℓ.kenv d t.1 t.2).bytes _ _ _ _
    (KDecoded.field_bytes hm (hd.paramsApart _ hm) hk (by simpa [ha] using hal)
      (o := 0) (Nat.zero_mod _) (by simp [hs]))
  rw [hb,Nat.add_zero] at hbytes
  refine ⟨q,hq,hs,?_,by change ((ℓ.env d t.1 t.2).elems _ _ 1 _).isSome; rw [Env.elems_one,hbytes]; rfl⟩
  apply mapM_some
  intro j hmem
  have hj := List.mem_range.mp hmem
  have hloc := (Env.bytes_get hbytes).2 j (.byte q.name none j)
    (by simp [hj])
  change (ℓ.env d t.1 t.2).locate (.sp .param) 1 (p + 0 * k + j) = _
  simpa using hloc

private theorem initialTerms (hd : Decoded d) (hc : Contract ℓ d sh) (t : Thread ℓ) :
    let e := (ℓ.prog d).env t
    e.initial 0 = some t.1.val ∧ e.initial 1 = some 256 ∧ e.initial 2 = some t.2.val := by
  dsimp only
  have H := val_start hd hc t
  have h0 := H (d := 0) (v := some ctaT) (by rw [getElem?_bank]; decide +kernel)
  have h1 := H (d := 1) (v := some (.lit 256)) (by rw [getElem?_bank]; decide +kernel)
  have h2 := H (d := 2) (v := some tidT) (by rw [getElem?_bank]; decide +kernel)
  obtain ⟨n0,hn0,hv0⟩ := h0
  obtain ⟨n1,hn1,hv1⟩ := h1
  obtain ⟨n2,hn2,hv2⟩ := h2
  rw [← fits_term.mp hv0] at hn0
  rw [← fits_term.mp hv1] at hn1
  rw [← fits_term.mp hv2] at hn2
  exact ⟨hn0,hn1,hn2⟩

private theorem storeTerms (hd : Decoded d) (hc : Contract ℓ d sh) (t : Thread ℓ) (σ : Nat → Nat) :
    let e := (ℓ.prog d).env t
    let μ := parameterMem ℓ d
    inRows.Holds e μ σ →
      row t < rows ℓ ∧ storeBase.eval e μ σ = some (output ℓ + 8 * linear t) := by
  dsimp only
  intro hf
  obtain ⟨q3,hq3,_,he3,-⟩ := paramAt hd (t := t)
    (show layout[3]? = some (1048576,8,8) by decide) (by decide) (by decide)
  obtain ⟨q4,hq4,_,he4,-⟩ := paramAt hd (t := t)
    (show layout[4]? = some (1310720,4,4) by decide) (by decide) (by decide)
  have hm3 : parameterMem ℓ d (q3.locs 8) = some (output ℓ) := by simp [parameterMem,hq3]
  have hne : q3.locs 8 ≠ q4.locs 4 := by
    intro he; simpa [Var.locs] using congrArg List.length he
  have hm4 : parameterMem ℓ d (q4.locs 4) = some (rows ℓ) := by simp [parameterMem,hq3,hq4,hne]
  obtain ⟨h0,h1,h2⟩ := initialTerms hd hc t
  have hd1 : (inputTerm 3 8).eval ((ℓ.prog d).env t) (parameterMem ℓ d) σ = some (output ℓ) := by
    simp [inputTerm,Sym.Term.eval,he3,hm3]
  have hd2 : (inputTerm 4 4).eval ((ℓ.prog d).env t) (parameterMem ℓ d) σ = some (rows ℓ) := by
    simp [inputTerm,Sym.Term.eval,he4,hm4]
  have hlin := linear_lt hc t
  have hrl : row t < 2^31 := (Nat.div_le_self _ _).trans_lt hlin
  have hct : (t.1.val * 256 + t.2.val) % 2^32 = linear t := by
    rw [Nat.mul_comm, ← linear]
    exact Nat.mod_eq_of_lt (by omega)
  have hr : warpIndex.eval ((ℓ.prog d).env t) (parameterMem ℓ d) σ = some (row t) := by
    simp only [warpIndex,initTerm,Sym.eval_mkOp,Sym.Term.eval,Sym.Term.evals,Sym.Term.list,
      AluOp.unspec,AluOp.lanes,AluOp.arity,h0,h1,h2,Option.bind_some,Option.map_some,
      List.length_cons,List.length_nil,Option.isNone_none, and_true]
    change some (AluOp.apply (.shr 32 false) [(↑t.1 * 256 + ↑t.2) % 2^32, 5]) = _
    rw [hct,shr32_eq (by omega)]
    rfl
  have hl : laneIndex.eval ((ℓ.prog d).env t) (parameterMem ℓ d) σ = some (lane t) := by
    simp only [laneIndex,initTerm,Sym.eval_mkOp,Sym.Term.eval,Sym.Term.evals,Sym.Term.list,
      AluOp.unspec,AluOp.lanes,AluOp.arity,h2,Option.bind_some,Option.map_some,
      List.length_cons,List.length_nil,Option.isNone_none, and_true]
    change some ((t.2.val &&& 31) % 2^32) = _
    rw [show (31 : Nat) = 2^5-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
    rfl
  have htest := setp_s32 (o := .lt) hrl (rows_lt hc)
  have hrow : row t < rows ℓ := by
    apply Classical.byContradiction
    intro hn
    have hzero : ((0 : Nat) != 0) = true :=
      hf 0 (by simp [Sym.eval_mkOp,Sym.Term.eval,Sym.Term.evals,Sym.Term.list,AluOp.unspec,
        AluOp.lanes,AluOp.arity,hr,hd2,htest,Cmp.test,hn])
    contradiction
  refine ⟨hrow,?_⟩
  have hlan : lane t < 32 := Nat.mod_lt _ (by decide)
  have hrlane := row_lane t
  have hsize := buffer_limit hc hc.outputBuffer
  have hbytes : output ℓ + 8*linear t + 8 ≤ 2^64 := by omega
  simp only [storeBase,Sym.eval_mkOp,Sym.Term.eval,Sym.Term.evals,Sym.Term.list,hr,hl,hd1,
    AluOp.unspec,AluOp.lanes,AluOp.arity,Option.bind_some,Option.map_some,Option.some.injEq,
    List.length_cons,List.length_nil,Option.isNone_none, and_true, ite_true]
  change AluOp.apply (.add 64) [AluOp.apply (.add 64) [output ℓ, AluOp.apply (.mulWide 32 false) [row t,256]],
    AluOp.apply (.mulWide 32 false) [AluOp.apply (.shl 32) [lane t,1],4]] = _
  rw [wide_eq hrl (by decide) (by omega), add64_eq (x := output ℓ) (y := row t * 256) (by omega)]
  rw [shift_eq (w := 32) (k := 1) (by decide) (by decide) (by omega)]
  rw [wide_eq (x := lane t * 2^1) (y := 4) (by omega) (by decide) (by omega)]
  rw [add64_eq (by omega)]
  omega

private theorem position_of_mem {runs : Thread ℓ → List (StepOut Loc)} {t : Thread ℓ}
    {r : StepOut Loc} {st : List (Ev Loc)} {x : Ev Loc} (hr : r ∈ runs t) (hs : st ∈ r.own) (hx : x ∈ st) :
    ∃ i k j, (i,k,j,x) ∈ positions (runs t) := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
  exact ⟨i,k,j,ownAt_mem (runs := runs) (t := t) (by simp [ownAt,hi,hk,hj])⟩

private theorem stores_not_param (hd : Decoded d) {runs : Thread ℓ → List (StepOut Loc)}
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) :
    ∀ t i k j fp (o : Op Empty .thread), (i,k,j,.acc ⟨fp,o⟩) ∈ positions (runs t) →
      o.writes → ∀ l ∈ fp, ¬d.ParamByte l := by
  intro t i k j fp o hm hw l hl
  obtain ⟨g',sp,k',a,xs,hm',loc⟩ := pos_write (env := (ℓ.prog d).env t) hd.calm (hL t) hm hw
  have hsp : sp = .sp .global := (hd.stores _ hm').2
  obtain ⟨n,hn⟩ := loc l hl
  subst sp
  exact global_not_param hd.noShared hd.names hn

private theorem parameter_agreement (hd : Decoded d) (hc : Contract ℓ d sh)
    {runs : Thread ℓ → List (StepOut Loc)} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) (hex : (ℓ.prog d).Executes runs X) (had : X.Admitted)
    (t : Thread ℓ) : Sym.Agree (parameterMem ℓ d) (runs t) := by
  intro r hr st hst x hx fp v n hread hvalue
  obtain ⟨idx,bytes,q,hb,hq,hqsize,rfl,rfl⟩ := parameterMem_spec hd hvalue
  have hlen : (q.locs bytes).length = bytes := by simp [Var.locs]
  obtain ⟨i,k,j,hp⟩ := position_of_mem hr hst hx
  obtain ⟨e,he⟩ := hex.own_event (ownAt_of_mem hp)
  have hu := runs_units hd.calm hL
  have hini : ∀ j l, (q.locs bytes)[j]? = some l → ℓ.init d l = .num (ℓ.arg idx / 256^j % 256) := by
    intro j l hl
    obtain ⟨_,rfl⟩ := Var.locs_get.mp hl
    exact KLaunch.init_arg hc.admits hd.paramNames hq j
  have hpbyte : ∀ l ∈ q.locs bytes, d.ParamByte l := by
    intro l hl
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hl
    obtain ⟨hi,rfl⟩ := Var.locs_get.mp hi
    exact ⟨q,List.mem_of_getElem? hq,i,by omega,rfl⟩
  have harg := KLaunch.field_arg hc.admits hq
  simp only [Nat.field,pow_zero,Nat.div_one,hqsize] at harg
  have hmod (y : Nat) (hy : y % 256 ^ (q.locs bytes).length = ℓ.arg idx % 256 ^ (q.locs bytes).length) :
      ℓ.arg idx = y % 2 ^ (8 * (q.locs bytes).length) := by
    rw [hlen] at hy ⊢
    rw [show 2 ^ (8 * bytes) = 256 ^ bytes by rw [pow_mul]; rfl,hy,harg]
  rcases hread with ⟨sem,rfl⟩ | rfl
  · have only := rf_init hex had (fun l => ¬d.ParamByte l) hu (stores_not_param hd hL)
      (r := e) (fun l hl hnp => hnp (hpbyte l (by simpa [Exec.In,Exec.fp,he,Ev.fp] using hl)))
    obtain ⟨y,hy1,hy2⟩ := load_of_inits hex.upTo had he hini only
    exact ⟨y,hy1,hmod y hy2⟩
  · have only := rf_init hex had (fun l => ¬d.ParamByte l) hu (stores_not_param hd hL)
      (r := e) (fun l hl hnp => hnp (hpbyte l (by simpa [Exec.In,Exec.fp,he,Ev.fp] using hl)))
    obtain ⟨y,hy1,hy2⟩ := nc_of_inits hex.upTo had he hini only
    exact ⟨y,hy1,hmod y hy2⟩

private theorem write_line {e : Env Nat Loc} {s z : State} {r : StepOut Loc} {st : List (Ev Loc)}
    {fp : List Loc} {o : Op Empty .thread}
    (hcalm : ∀ l ∈ e.code, l.2.calm = true) (hv : Valid e s r z) (hst : st ∈ r.own)
    (he : Ev.acc ⟨fp,o⟩ ∈ st) (hw : o.writes) :
    ∃ g sem sp k a xs fps, e.code[s.pc]? = some (g,.st sem sp k a xs) ∧
      e.elems sp k xs.length (s.num e a) = some fps ∧ fp ∈ fps := by
  have hcase := hv
  unfold Valid at hcase
  split at hcase
  · rename_i g i hi
    rcases post_of_step hcase with ⟨_,c,hc⟩ | ⟨_,hr,_⟩
    · have hc' := hcalm _ (List.mem_of_getElem? hi)
      have hquiet : r ≠ ⟨[],[]⟩ := by intro h; simp [h] at hst
      cases i <;> simp [Instr.calm] at hc'
      all_goals
        simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at hc
        try obtain ⟨_,_,rfl,rfl⟩ := hc
      all_goals
        casesm* (∃ _, _), (_ ∧ _)
        subst_vars
        simp only [List.mem_singleton,List.not_mem_nil] at hst
        try subst st
      all_goals try (simp at he; done)
      all_goals try
        (obtain ⟨⟨_,_,_⟩,_,he⟩ := List.mem_map.mp he; cases he; simp [Op.writes] at hw; done)
      obtain ⟨⟨l,n⟩,hz,he⟩ := List.mem_map.mp he
      cases he
      refine ⟨_,_,_,_,_,_,_,hi,?_,(List.of_mem_zip hz).1⟩
      rw [TState.num_of_val ‹_›]
      assumption
    · simp [hr] at hst
  · contradiction

private theorem run_snoc {next : State → StepOut Loc → State → Prop} {u y z : State} {rs : List (StepOut Loc)}
    {r : StepOut Loc} (g : RunBy next u rs y) (hv : next y r z) : RunBy next u (rs ++ [r]) z := by
  induction rs generalizing u with
  | nil => cases g; exact ⟨z,hv,rfl⟩
  | cons x rs ih => obtain ⟨s,h,g'⟩ := g; exact ⟨s,h,ih g'⟩

/-- A property of every record of issued records (`Prog.Later`): the empty record of a passed line has it, and
each step's record from a state its prefix reaches. -/
private theorem all_steps {e : Env Nat Loc} {P : StepOut Loc → Prop} {rs : List (StepOut Loc)} {x : State}
    (g : RunBy (fun a r b => Valid e a r b ∨ Prog.NoStep e a ∧ r = ⟨[],[]⟩ ∧ Prog.Past e a b) e.start rs x)
    (empty : P ⟨[],[]⟩) (post : ∀ {pre s r z}, (∀ r ∈ pre, r ∈ rs) →
      RunBy (fun a r b => Valid e a r b ∨ Prog.NoStep e a ∧ r = ⟨[],[]⟩ ∧ Prog.Past e a b) e.start pre s →
        Valid e s r z → P r) : ∀ r ∈ rs, P r := by
  have aux : ∀ {pre rest s}, (∀ r ∈ pre, r ∈ rs) → (∀ r ∈ rest, r ∈ rs) →
      RunBy (fun a r b => Valid e a r b ∨ Prog.NoStep e a ∧ r = ⟨[],[]⟩ ∧ Prog.Past e a b) e.start pre s →
      RunBy (fun a r b => Valid e a r b ∨ Prog.NoStep e a ∧ r = ⟨[],[]⟩ ∧ Prog.Past e a b) s rest x →
        ∀ r ∈ rest, P r := by
    intro pre rest s hpre hrest hg hn
    induction rest generalizing pre s with
    | nil => simp
    | cons r' rest ih =>
      obtain ⟨s',hv,hn⟩ := hn
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hm
      · rcases hv with hv | ⟨-,rfl,-⟩
        · exact post hpre hg hv
        · exact empty
      · apply ih (pre := pre ++ [r']) (s := s') _ (fun r hr => hrest r (.tail _ hr))
          (run_snoc hg hv) hn r hm
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hpre _ hy
        · simp only [List.mem_singleton] at hy
          exact hy.symm ▸ hrest _ (.head _)
  exact aux (pre := []) (by simp) (fun _ h => h) rfl g

private theorem past_lines (hdec : decodeKernelText text = .ok d) : pastLines d = true := by
  have h := past_checked
  rw [hdec] at h
  exact h

private theorem past_guards (hdec : decodeKernelText text = .ok d) {t : Thread ℓ} :
    ∀ p i, (some p, i) ∈ ((ℓ.prog d).env t).code → (∃ t, i = .bra t) ∨ i = .exit := by
  intro p i hm
  have h := List.all_eq_true.mp (past_lines hdec) _ hm
  cases i <;> simp_all

/-- A load naming a parameter the memory map gives locates its access, so a failed load never reads it. -/
private theorem past_loads (hdec : decodeKernelText text = .ok d) (hd : Decoded d) (t : Thread ℓ) :
    ∀ g i w k ds a, (g, i) ∈ ((ℓ.prog d).env t).code →
      ((∃ sem, i = .ld sem w k ds a) ∨ i = .ldNc k ds a ∧ w = .sp .global) →
      ∀ n j fp, j < ds.length → Sym.elemAt ((ℓ.prog d).env t) w k j n = some fp →
        (parameterMem ℓ d fp).isSome → (((ℓ.prog d).env t).elems w k ds.length n).isSome := by
  intro g i w k ds a hm hi n j fp hj he hμ
  obtain ⟨_,hv⟩ := Option.isSome_iff_exists.mp hμ
  obtain ⟨idx,bytes,q,hb,hq,hqsize,rfl,-⟩ := parameterMem_spec hd hv
  have first {w : Win} {j n : Nat} (he : Sym.elemAt ((ℓ.prog d).env t) w bytes j n = some (q.locs bytes)) :
      ((ℓ.prog d).env t).locate w 1 (n + j*bytes) = some (.byte q.name none 0) := by
    have h := (mapM_getElem? he).2 0
    rw [List.getElem?_range hb,Var.locs_get.mpr ⟨hb,rfl⟩] at h
    simpa using h
  have hk : bytes = k := by simpa [Var.locs] using (mapM_getElem? he).1
  subst hk
  rcases hi with ⟨sem,rfl⟩ | ⟨rfl,rfl⟩
  · have hw : w = .sp .param := hd.lineOK _ hm
    subst hw
    have hds := (by simpa using List.all_eq_true.mp (past_lines hdec) _ hm : g = none ∧ ds.length = 1).2
    obtain rfl : j = 0 := by omega
    have hl := congrArg (·[idx]?) hd.layout
    simp only [List.getElem?_map,hq,Option.map_some] at hl
    have hal : q.align = q.size := (by decide : ∀ e ∈ layout, e.2.2 = e.2.1) _ (List.mem_of_getElem? hl.symm)
    obtain ⟨q',hq',-,he',hel⟩ := paramAt hd (t := t) (hl.symm.trans (by rw [hal,hqsize])) hb (Nat.mod_self _)
    obtain rfl : q' = q := Option.some.inj (hq'.symm.trans hq)
    have hn := ((window_unaliased hd.noShared hd.names t.1 t.2 (.inl rfl)) _ _ (first he')).2 _ (first he)
    simp only [Nat.zero_mul,Nat.add_zero] at hn
    rw [hds,hn]
    exact hel
  · exact absurd ⟨q,List.mem_of_getElem? hq,0,by omega,rfl⟩ (global_not_param hd.noShared hd.names (first he))

/-- A store's decoded PC picks the half of its lane's eight-byte output
slice. The footprint lists the bytes in address order. -/
theorem store_layout (hdec : decodeKernelText text = .ok d) (hd : Decoded d)
    (hc : Contract ℓ d sh) {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
    {X : Exec (ids (Thread ℓ) Nat Nat Loc) E} (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (hex : (ℓ.prog d).Executes runs X) (had : X.Admitted)
    {t : Thread ℓ} {pre : List (StepOut Loc)} {s z : State} {r : StepOut Loc}
    {st : List (Ev Loc)} {fp : List Loc} {o : Op Empty .thread}
    (hpre : ∀ u ∈ pre, u ∈ runs t) (hrun : RunBy (fun a r b => Valid ((ℓ.prog d).env t) a r b ∨
      Prog.NoStep ((ℓ.prog d).env t) a ∧ r = ⟨[],[]⟩ ∧ Prog.Past ((ℓ.prog d).env t) a b) ((ℓ.prog d).env t).start pre s)
    (hv : Valid ((ℓ.prog d).env t) s r z) (hst : st ∈ r.own) (he : Ev.acc ⟨fp,o⟩ ∈ st)
    (hw : o.writes) :
    ∃ off, (s.pc = 227 ∧ off = 0 ∨ s.pc = 231 ∧ off = 4) ∧ row t < rows ℓ ∧ fp.length = 4 ∧
      ∀ j < 4, fp[j]? = ℓ.allocLoc 1 (output ℓ + 8*linear t + off + j) := by
  have hchecked := stores_checked
  rw [hdec] at hchecked
  change checkWrites d = true at hchecked
  simp only [checkWrites,Bool.and_eq_true,beq_iff_eq] at hchecked
  obtain ⟨⟨⟨⟨hs,ha⟩,hb⟩,hcheck⟩,hcuts⟩ := hchecked
  let env := (ℓ.prog d).env t
  let μ := parameterMem ℓ d
  have hμ := parameter_agreement hd hc hL hex had t
  have hinit : ∀ r, r < 3 → (env.initial r).isSome := by
    intro r hr
    obtain ⟨h0,h1,h2⟩ := initialTerms hd hc t
    dsimp [env]
    interval_cases r <;> simp_all
  obtain ⟨gd,sem,sp,bytes,a,xs,fps,hline,helems,hfp⟩ := write_line hd.calm hv hst he hw
  change d.body[s.pc]? = some (gd,.st sem sp bytes a xs) at hline
  have hm : ((gd,.st sem sp bytes a xs),s.pc) ∈ d.body.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr hline
  have hls := List.all_eq_true.mp hs _ hm
  have hpc : s.pc ∈ storePCs := by simpa [hline] using hls
  obtain ⟨C,hC,hgood⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp hcuts _ hpc)
  obtain ⟨haddress,hactive⟩ : C.regs.lookup 189 = some storeBase ∧ inRows ∈ C.facts := of_decide_eq_true hgood
  obtain ⟨σ,hs',hf⟩ := Sym.cut_holds_later (fun r hr => hinit r (of_decide_eq_true hr)) hcheck hd.calm
    (past_guards hdec) (past_loads hdec hd t) hrun (fun r hr => hμ r (hpre _ hr)) hC
  obtain ⟨hrow,hterm⟩ := storeTerms hd hc t σ (hf _ hactive)
  have hreg := hs' 189 storeBase _ haddress hterm
  have hjoff : ∃ off : Nat, (s.pc = 227 ∧ off = 0 ∨ s.pc = 231 ∧ off = 4) ∧ sp = .sp .global ∧ bytes = 4 ∧ xs.length = 1 ∧
      s.num env a = output ℓ + 8 * linear t + off := by
    have hlan : lane t < 32 := Nat.mod_lt _ (by decide)
    have hn := row_lane t
    have hz := buffer_limit hc hc.outputBuffer
    simp only [storePCs,List.mem_cons,List.not_mem_nil,or_false] at hpc
    rcases hpc with hpc | hpc
    · rw [hpc,ha] at hline
      cases hline
      exact ⟨0,.inl ⟨hpc,rfl⟩,rfl,rfl,rfl,by
        rw [TState.num,TState.val,hreg]
        change ofInt 64 (((output ℓ + 8*linear t : Nat) : Int) + 0) = _
        rw [add_zero,ofInt_natCast,Nat.mod_eq_of_lt (by omega),Nat.add_zero]⟩
    · rw [hpc,hb] at hline
      cases hline
      exact ⟨4,.inr ⟨hpc,rfl⟩,rfl,rfl,rfl,by
        rw [TState.num,TState.val,hreg]
        change ofInt 64 (((output ℓ + 8*linear t : Nat) : Int) + 4) = _
        rw [show (4 : Int) = ((4 : Nat) : Int) from rfl,← Int.natCast_add,ofInt_natCast,Nat.mod_eq_of_lt (by omega)]⟩
  obtain ⟨off,hoff,rfl,rfl,hxs,haddr⟩ := hjoff
  rw [hxs,haddr] at helems
  have hsmall : off ≤ 4 := by rcases hoff with h|h <;> omega
  have hdiv : off % 4 = 0 := by rcases hoff with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have hrowlane := row_lane t
  have hlan : lane t < 32 := Nat.mod_lt _ (by decide)
  have hb' : ℓ.Buffer (output ℓ+8*linear t+off) 4 :=
    KLaunch.Buffer.sub hc.outputBuffer (by omega) (by omega)
  have hal : (output ℓ+8*linear t+off) % 4 = 0 := by have := hc.outputAlignment; omega
  obtain ⟨fps',he',hg⟩ := elems_buffer (c := t.1.val) (t := t.2.val) (k := 4) (m := 1)
    hc.admits hd.globals (by decide) hb' hal
  have hElem : (ℓ.env d t.1 t.2).elems (.sp .global) 4 1 (output ℓ+8*linear t+off) = some fps := helems
  rw [hElem] at he'
  cases he'
  have hsingle := hElem
  rw [Env.elems_one] at hsingle
  obtain ⟨fp',_,hfp'⟩ := Option.map_eq_some_iff.mp hsingle
  subst fps
  obtain rfl := List.mem_singleton.mp hfp
  obtain ⟨f,hf,hlen,hbytes⟩ := hg 0 (by decide)
  have hf' : f = fp := Option.some.inj hf.symm
  subst f
  refine ⟨off,hoff,hrow,hlen,fun j hj => ?_⟩
  let l := fp[j]'(by omega)
  have hl : fp[j]? = some l := List.getElem?_eq_getElem (by omega)
  rw [hl]
  exact (by simpa using hbytes j l hl : ℓ.allocLoc 1 (output ℓ+8*linear t+off+j) = some l).symm

/-- Output writes have a launch-determined envelope, even for arbitrary
table contents returned by global loads, and past failed lines (`Prog.Later`). -/
theorem output_stores (hdec : decodeKernelText text = .ok d) (hd : Decoded d)
    (hc : Contract ℓ d sh) {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
    {X : Exec (ids (Thread ℓ) Nat Nat Loc) E} (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (hex : (ℓ.prog d).Executes runs X) (had : X.Admitted) :
    ∀ t i k j fp (o : Op Empty .thread), (i,k,j,.acc ⟨fp,o⟩) ∈ positions (runs t) →
      o.writes → ∀ l ∈ fp, OutputByte ℓ l := by
  intro t i k j fp o hm hw l hl
  obtain ⟨r,st,hr,hst,hr',_⟩ := positions_pair hm hm
  obtain ⟨endState,g⟩ := hL t
  have hall : ∀ r ∈ runs t, ∀ st ∈ r.own, Ev.acc ⟨fp,o⟩ ∈ st → OutputByte ℓ l := by
    apply all_steps (P := fun r => ∀ st ∈ r.own, Ev.acc ⟨fp,o⟩ ∈ st → OutputByte ℓ l) g (by simp)
    intro pre s r' z hpre hrun hv st hst he
    obtain ⟨off,hoff,hrow,hlen,hbytes⟩ := store_layout hdec hd hc hL hex had hpre hrun hv hst he hw
    obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp hl
    have hb' : b < 4 := hlen ▸ (List.getElem?_eq_some_iff.mp hb).1
    have hs : off ≤ 4 := by rcases hoff with h|h <;> omega
    have hlan : lane t < 32 := Nat.mod_lt _ (by decide)
    have hrbound := row_lane t
    refine ⟨8*linear t+off+b,by omega,?_⟩
    simpa only [Nat.add_assoc] using (hbytes b hb').symm.trans hb
  exact hall r (List.mem_of_getElem? hr) st (List.mem_of_getElem? hst) (List.mem_of_getElem? hr')

end Lachesis.SealKV
