import Proofs.Kit.Walk
import Tests.LoadBuffering
import Proofs.Kit.Events

/-!
# Two guarded stores beyond faults

The same decoded program that has a checked execution with effects past two failures has
no stuck ordinary execution. First show all writes are ordinary
numbers. This bounds each loaded byte independently of its provenance. Replay the deterministic
suffix for each possible byte. No such suffix contains a global store, hence both loads read
the zero initial value and neither thread fails.
-/

namespace Lachesis.LoadBuffering.Guarded

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000

open Replay

abbrev T := RTh guardedSample.2
abbrev L := RLoc guardedSample.2
abbrev S := TState Front.Reg
abbrev Rec := StepOut L

private def e (t : T) := guardedProg.env t
private def var (t : T) : String := if t.val = 0 then "x" else "y"
private def addr (t : T) := ((guardedFile.R.V.vars.find? (·.name == var t)).map (·.base)).getD 0
private def byte (t : T) :=
  guardedSample.2.loc ((Runner.locsOf guardedFile.R.d 400 (Runner.domOf guardedFile)).idxOf (.byte (var t) none 0))
private def ld (t : T) (v : Val) : Ev L := .acc ⟨[byte t],.read (.strong .relaxed .gpu) .ret v⟩

private def dst (t : T) := match (e t).code[(e t).start.pc]? with
  | some (_,.ld _ _ _ [d] _) => d
  | _ => 0

private theorem code : ∀ t, (e t).code[(e t).start.pc]? =
    some (none,.ld (.strong .relaxed .gpu) (.sp .global) 1 [dst t] (.imm (addr t))) := by native_decide

private theorem bytes : ∀ t, (e t).bytes (.sp .global) 1 1 (addr t) = some [byte t] := by native_decide

private def plain : Ev L → Bool
  | .acc ⟨_,.write ..⟩ | .exit => true
  | .acc ⟨fp,.read _ .ret _⟩ => fp.all fun l => guardedProg.space l == .global
  | _ => false

private def simple (t : T) (g : Guard Front.Reg) (i : Instr Front.Reg) : Bool :=
  match i with
  | .ld .. => decide (∃ u : T, (g,i) = (none,.ld (.strong .relaxed .gpu) (.sp .global) 1 [dst u] (.imm (addr u))) ∧
      (e t).bytes (.sp .global) 1 1 (addr u) = some [byte u])
  | .st .. | .alu .. | .exit => true
  | _ => false

private theorem plain_step {t : T} {s z : S} {r : Rec} (h : Valid (e t) s r z) :
    r.unit = [] ∧ ∀ x ∈ r.own.flatten, plain x := by
  have body : ∀ t, ((e t).code.all fun x => simple t x.1 x.2) = true := by native_decide
  have hv₀ := h
  unfold Valid at h
  split at h
  next g i hc =>
    have hi := List.all_eq_true.mp (body t) _ (List.mem_of_getElem? hc)
    change simple t g i = true at hi
    rcases post_of_step h with ⟨_,_,_,hv⟩ | ⟨_,rfl,_⟩
    · cases i <;> try contradiction
      case ld =>
        simp only [simple,decide_eq_true_eq] at hi
        obtain ⟨u,hi,hu⟩ := hi
        rw [hi] at hc
        obtain ⟨fp,v,n,rfl,hfp,_⟩ := valid_ld hc hv₀
        have : fp = [byte u] := Option.some.inj (hfp.symm.trans hu)
        simp [plain,this,show ∀ u, guardedProg.space (byte u) = .global by native_decide]
      case st =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨_,_,_,_,_,_,h⟩ := hv
        cases h
        simp [plain]
      case alu =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨_,_,_,_,h⟩ := hv
        cases h
        simp
      case exit => cases hv; simp [plain]
    · simp
  next => contradiction

private theorem plain_run {t : T} {s z : S} {rs : List Rec} (h : Run (e t) s rs z) :
    ∀ r ∈ rs, r.unit = [] ∧ ∀ x ∈ r.own.flatten, plain x := by
  induction rs generalizing s with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨u,hv,hr⟩ := h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact plain_step hv
    · exact ih hr q hq


variable {E : Type} {rs : T → List Rec} {G : Exec (ids T Nat Nat L) E}

private theorem all_plain (hr : guardedProg.Runs rs) (hx : guardedProg.Executes rs G) (w : E) :
    (∃ l, G.ev w = .init l (guardedProg.init l)) ∨
    ∃ t i k x, G.ev w = .own t (t,i) k x ∧ plain x := by
  have ok : ∀ t, ∀ r ∈ rs t, r.unit = [] ∧ ∀ x ∈ r.own.flatten, plain x :=
    fun t => plain_run (t := t) (hr.1 t).choose_spec
  obtain ⟨name,_,_,hn,_⟩ := hx
  rcases Prog.name_cases hn (fun t _ r h => (ok t r (List.mem_of_getElem? h)).1) w with
    ⟨l,_,hv⟩ | ⟨t,i,k,j,x,_,h,hv⟩
  · exact .inl ⟨_,hv⟩
  simp only [ownAt,Option.bind_eq_some_iff] at h
  obtain ⟨r,hr,es,hs,hj⟩ := h
  exact .inr ⟨t,i,k,x,hv,(ok t r (List.mem_of_getElem? hr)).2 x
    (List.mem_flatten.mpr ⟨es,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)⟩

private theorem numbers (hr : guardedProg.Runs rs) (hx : guardedProg.Executes rs G) (w : E) :
    (∀ l, G.In w l → guardedProg.space l = .global ∨ guardedProg.space l = .shared → (G.wv w).obj = false) ∧
      (G.wv w).owed = false := by
  rcases all_plain hr hx w with ⟨l,he⟩ | ⟨t,i,k,x,he,hp⟩
  · have hi : ∀ l, ((guardedProg.space l = .global ∨ guardedProg.space l = .shared) →
        (guardedProg.init l).obj = false) ∧ (guardedProg.init l).owed = false := by native_decide
    rw [Exec.wv,he]
    refine ⟨fun q hq => ?_,(hi l).2⟩
    simp only [Exec.In,Exec.fp,he,List.mem_singleton] at hq
    exact hq ▸ (hi l).1
  unfold plain at hp
  split at hp <;> try contradiction
  all_goals rw [Exec.wv,Exec.acc?,he]; exact ⟨fun _ _ _ => rfl,rfl⟩

private theorem data (hr : guardedProg.Runs rs) (hx : guardedProg.Executes rs G) (ha : G.Admitted)
    {t : T} {v : Val} (h : ownAt rs t 0 0 0 = some (ld t v)) : ∃ x, v = .num x := by
  have hw := numbers hr hx
  obtain ⟨name,_,cov,ev,_⟩ := hx
  obtain ⟨r,pos⟩ := cov (.own t 0 0 0) (by simp [Prog.evAt,h])
  have read := Prog.ev_own ev pos h
  have hr' : G.Reads r := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have hi : ¬G.IsInit r := by simp [Exec.IsInit,read]
  obtain ⟨n,hn⟩ := (ha.wf.rv_wf r hr').number (by
    intro w l rf
    obtain ⟨_,_,hl,hl'⟩ := ha.wf.rf_wf w l r rf
    apply (hw w).1 l hl
    have hq : l = byte t := by simpa [Exec.In,Exec.fp,read,ld,Ev.fp] using hl'
    exact .inl (hq.symm ▸ (show ∀ t, guardedProg.space (byte t) = .global by native_decide) t))
  have eq : G.rv r = v := by rw [Exec.rv,Exec.acc?,read]; rfl
  exact ⟨n,eq.symm.trans hn⟩


private def suffix (t : T) (n : Nat) := walk (e t) (((e t).start.set (dst t) n).adv) 9

private def localWrite (t : T) (i : Nat) (r : Rec) : Bool :=
  match r.own with
  | [] | [[.exit]] => true
  | [[.acc ⟨fp,.write .weak _⟩]] =>
    i == 3 && fp.all fun l => guardedProg.space l == .shared && guardedProg.home l == guardedProg.cta t
  | _ => false

/-- Executable only after bounding the actual loaded byte. No assumptions on its source. -/
private theorem suffixes : ∀ t (n : Fin 256),
    ((suffix t n).any fun (qs,ok) => qs.length ≤ 9 && (n.val != 0 || ok.isNone) &&
      qs.zipIdx.all fun (r,i) => localWrite t i r) = true := by native_decide

private theorem suffix_of {t : T} {n : Nat} {xs : List Rec} {z : S}
    (hn : n < 256) (hr : Run (e t) (((e t).start.set (dst t) n).adv) xs z) :
    xs.length ≤ 9 ∧ (n = 0 → ¬Prog.NoStep (e t) z) ∧ ∀ i r, xs[i]? = some r → localWrite t i r := by
  obtain ⟨⟨qs,ok⟩,hw,hp⟩ := (Option.any_eq_true _ _).mp (suffixes t ⟨n,hn⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at hp
  obtain ⟨pre,prog⟩ := walk_of hw hr
  refine ⟨pre.length_le.trans hp.1.1,?_,fun i r hi => ?_⟩
  · intro h no
    have empty := Option.isNone_iff_eq_none.mp (hp.1.2.resolve_left (not_not.mpr h))
    cases (empty.symm.trans (prog no).2)
  obtain ⟨l,rfl⟩ := pre
  have qi : (xs ++ l)[i]? = some r := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose,hi]
  exact List.all_eq_true.mp hp.2 (r,i) (mem_zipIdx_of_getElem? qi)

private theorem ready (t : T) : ¬Prog.NoStep (e t) (e t).start := by
  intro h
  apply h.2 ⟨[[ld t (.num 0)]],[]⟩ ((e t).start.set (dst t) 0).adv
  exact ld_steps (code t) rfl (bytes t) (.num 0) 0

private theorem trace (hr : guardedProg.Runs rs) (hx : guardedProg.Executes rs G) (ha : G.Admitted)
    {t : T} {z : S} (h : Run (e t) (e t).start (rs t) z) :
    (rs t).length ≤ 10 ∧
      ((rs t = [] ∧ ¬Prog.NoStep (e t) z) ∨
        ∃ n xs, rs t = ⟨[[ld t (.num n)]],[]⟩ :: xs ∧ (n = 0 → ¬Prog.NoStep (e t) z) ∧
          ∀ i r, xs[i]? = some r → localWrite t i r) := by
  cases hs : rs t with
  | nil =>
    rw [hs] at h
    have hz : z = (e t).start := h
    exact ⟨by decide, .inl ⟨rfl,hz.symm ▸ ready t⟩⟩
  | cons r xs =>
    rw [hs] at h
    obtain ⟨u,hv,hg⟩ := h
    obtain ⟨fp,v,m,rfl,hfp,hl,rfl⟩ := valid_ld (code t) hv
    have eq := Option.some.inj (hfp.symm.trans (bytes t))
    subst fp
    obtain ⟨n,rfl⟩ := data hr hx ha (t := t) (v := v) (by simp [ownAt,hs,ld])
    simp only [Loaded] at hl
    subst m
    obtain ⟨le,nz,steps⟩ := suffix_of (t := t) (Nat.mod_lt n (by decide : 0 < 256)) hg
    refine ⟨Nat.succ_le_succ le,.inr ⟨n,xs,rfl,fun hn => nz ?_,steps⟩⟩
    simp [hn]


private inductive Site (t : T) : Nat → Nat → Nat → Ev L → Prop
  | load (v : Nat) : Site t 0 0 0 (ld t (.num v))
  | store (fp : List L) (v : Nat)
      (where_ : ∀ l ∈ fp, guardedProg.space l = .shared ∧ guardedProg.home l = guardedProg.cta t) :
      Site t 4 0 0 (.acc ⟨fp,.write .weak v⟩)
  | exit {i k j} : Site t i k j .exit

private theorem only {k j : Nat} {a x : Ev L}
    (h : (([[a]][k]?).bind (·[j]?)) = some x) : k = 0 ∧ j = 0 ∧ a = x := by
  cases k <;> cases j <;> simp_all

private theorem sites (hr : guardedProg.Runs rs) (hx : guardedProg.Executes rs G) (ha : G.Admitted)
    {t : T} {i k j : Nat} {x : Ev L} (h : ownAt rs t i k j = some x) : Site t i k j x := by
  rcases (trace hr hx ha (t := t) (hr.1 t).choose_spec).2 with ⟨he,-⟩ | ⟨n,xs,he,_,loc⟩
  · simp [ownAt,he] at h
  cases i with
  | zero =>
    simp only [ownAt,he,List.getElem?_cons_zero,Option.bind_some] at h
    obtain ⟨rfl,rfl,rfl⟩ := only h
    exact .load n
  | succ i =>
    unfold ownAt at h
    rw [he,List.getElem?_cons_succ] at h
    obtain ⟨r,hq,h⟩ := Option.bind_eq_some_iff.mp h
    have hm := loc i r hq
    unfold localWrite at hm
    split at hm
    next hz => simp [hz] at h
    next hz =>
      rw [hz] at h
      obtain ⟨_,_,rfl⟩ := only h
      exact .exit
    next fp v hw =>
      rw [hw] at h
      obtain ⟨rfl,rfl,rfl⟩ := only h
      simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hm
      obtain ⟨rfl,hm⟩ := hm
      exact .store fp v hm
    next => contradiction

private theorem events (hr : guardedProg.Runs rs) (hx : guardedProg.Executes rs G) (ha : G.Admitted) (u : E) :
    (∃ l, G.ev u = .init l (guardedProg.init l)) ∨
    ∃ t i k j x, G.ev u = .own t (t,i) k x ∧ Site t i k j x := by
  have hx₀ := hx
  obtain ⟨name,_,_,hn,_⟩ := hx
  rcases Prog.name_cases hn (fun t _ _ h => (plain_run (t := t) (hr.1 t).choose_spec _ (List.mem_of_getElem? h)).1)
      u with ⟨l,_,he⟩ | ⟨t,i,k,j,x,_,h,hv⟩
  · exact .inl ⟨_,he⟩
  exact .inr ⟨_,_,_,_,_,hv,sites hr hx₀ ha h⟩

private theorem initByte : ∀ t, guardedProg.space (byte t) = .global ∧ guardedProg.init (byte t) = .num 0 := by
  native_decide

private theorem source (hr : guardedProg.Runs rs) (hx : guardedProg.Executes rs G) (ha : G.Admitted)
    {w : E} {t : T} (hw : G.Writes w) (hm : G.In w (byte t)) :
    G.ev w = .init (byte t) (.num 0) := by
  rcases events hr hx ha w with ⟨l,he⟩ | ⟨u,i,k,j,x,he,hs⟩
  · simp only [Exec.In,Exec.fp,he,List.mem_singleton] at hm
    rwa [← hm,(initByte _).2] at he
  cases hs with
  | load n => simp [Exec.Writes,Exec.acc?,he,ld,Op.mapR,Op.writes] at hw
  | exit => simp [Exec.Writes,Exec.acc?,he] at hw
  | store fp n loc =>
    have hs := (loc (byte t) (by simpa [Exec.In,Exec.fp,he,Ev.fp] using hm)).1
    rw [(initByte t).1] at hs
    contradiction

private theorem value (hr : guardedProg.Runs rs) (hx : guardedProg.Executes rs G) (ha : G.Admitted)
    {r : E} {t : T} {n : Nat} (read : G.ev r = .own t (t,0) 0 (ld t (.num n))) : n = 0 := by
  have hr' : G.Reads r := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have hi : ¬G.IsInit r := by simp [Exec.IsInit,read]
  have fp : G.fp r = [byte t] := by rw [Exec.fp,read]; rfl
  obtain ⟨w,rf⟩ := ha.wf.rf_total r (byte t) hr' (by simp [Exec.In,fp])
  obtain ⟨hw,_,hm,_⟩ := ha.wf.rf_wf w _ _ rf
  have he := source hr hx ha hw hm
  have eq := ha.rv_eq hr' (w := w) (by simpa [Exec.In,fp] using rf)
    (by rw [Exec.fp,he,fp]) (.inr ⟨0,8,by rw [Exec.wv,he],by simp [fp,hx.space,(initByte t).1,Space.bits],by simp⟩)
  have hv : G.rv r = .num n := by rw [Exec.rv,Exec.acc?,read]; rfl
  rw [hv,Exec.wv,he] at eq
  exact Val.num.inj eq

private theorem quiet : ∀ t, ∀ gi ∈ (guardedProg.env t).code, gi.2.quiet = true := by native_decide

theorem ordinary : ¬guardedProg.OrdinaryFailure := by
  intro bad
  obtain ⟨rs,hr,⟨t,z,h,hz,_⟩,E,G,hx,ha⟩ := bad.stuck quiet
  rcases (trace hr hx ha (t := t) h).2 with ⟨_,nh⟩ | ⟨n,xs,he,nh,_⟩
  · exact nh hz
  obtain ⟨r,hv⟩ := hx.own_event (t := t) (i := 0) (k := 0) (j := 0) (x := ld t (.num n)) (by simp [ownAt,he])
  exact nh (value hr hx ha hv) hz

#print axioms ordinary


/-- No ordinary read overlaps a noninitial write. -/
private theorem isolated (hr : guardedProg.Runs rs) (hx : guardedProg.Executes rs G) (ha : G.Admitted)
    {w r : E} (hw : G.Writes w) (hi : ¬G.IsInit w) (hd : G.Reads r) : ¬G.Overlap w r := by
  rintro ⟨l,hw',hr'⟩
  rcases events hr hx ha r with ⟨u,he⟩ | ⟨t,i,k,j,x,he,hs⟩
  · simp [Exec.Reads,Exec.acc?,he] at hd
  cases hs with
  | load n =>
    simp only [Exec.In,Exec.fp,he,ld,Ev.fp,List.mem_singleton] at hr'
    subst l
    exact hi ⟨_,_,source hr hx ha hw hw'⟩
  | store _ _ _ => simp [Exec.Reads,Exec.acc?,he,Op.mapR,Op.reads] at hd
  | exit => simp [Exec.Reads,Exec.acc?,he] at hd

private theorem unique (hr : guardedProg.Runs rs) (hx : guardedProg.Executes rs G) (ha : G.Admitted)
    {w b : E} {l : L} (hw : G.Writes w) (hi : ¬G.IsInit w) (hb : ¬G.IsInit b)
    (hw' : G.In w l) (hb' : G.In b l) : w = b := by
  have hc : Function.Injective guardedProg.cta := by
    have hh : ∀ a b, guardedProg.cta a = guardedProg.cta b → a = b := by native_decide
    exact fun a b => hh a b
  have hu : ∀ t (i : Nat) r, (rs t)[i]? = some r → r.unit = [] := fun t _ r h => (plain_run (t := t) (hr.1 t).choose_spec r (List.mem_of_getElem? h)).1
  have hx' := hx
  obtain ⟨name,inj,_,hn,_⟩ := hx
  have same : ∀ z, ¬G.IsInit z → G.In z l → ∃ t, name z = .own t 4 0 0 ∧ guardedProg.home l = guardedProg.cta t := by
    intro z hnz hz
    rcases Prog.name_cases hn hu z with ⟨_,_,he⟩ | ⟨t,i,k,j,x,hnm,h,he⟩
    · exact (hnz ⟨_,_,he⟩).elim
    cases sites hr hx' ha h with
    | exit => simp [Exec.In,Exec.fp,he,Ev.fp] at hz
    | load _ =>
      have hd : G.Reads z := by rw [Exec.Reads,Exec.acc?,he]; rfl
      exact (isolated hr hx' ha hw hi hd ⟨l,hw',hz⟩).elim
    | store fp v loc => exact ⟨_,hnm,(loc l (by simpa [Exec.In,Exec.fp,he,Ev.fp] using hz)).2⟩
  obtain ⟨t,ht,h₁⟩ := same w hi hw'
  obtain ⟨u,hb,h₂⟩ := same b hb hb'
  exact inj (by rw [ht,hb,hc (h₁.symm.trans h₂)])

private theorem accessed (hr : guardedProg.Runs rs) (hx : guardedProg.Executes rs G) (ha : G.Admitted)
    {u : E} {l : L} (hi : ¬G.IsInit u) (hl : G.In u l) :
    (∃ t, l = byte t) ∨
      (guardedProg.space l = .shared ∧ G.originCta u = G.home l ∧ ¬G.Reads u) := by
  rcases events hr hx ha u with ⟨_,he⟩ | ⟨t,i,k,j,x,he,hs⟩
  · exact (hi ⟨_,_,he⟩).elim
  cases hs with
  | load _ => exact .inl ⟨t,by simpa [Exec.In,Exec.fp,he,ld,Ev.fp] using hl⟩
  | store fp v loc =>
    obtain ⟨sp,own⟩ := loc l (by simpa [Exec.In,Exec.fp,he,Ev.fp] using hl)
    have home : G.home = guardedProg.home := by obtain ⟨_,_,_,_,_,_,_,_,ho,_⟩ := hx; exact ho
    exact .inr ⟨sp,by rw [Exec.originCta,he]; exact (hx.own_cta he).trans (by rw [home,own]),
      by simp [Exec.Reads,Exec.acc?,he,Op.mapR,Op.reads]⟩
  | exit => simp [Exec.In,Exec.fp,he,Ev.fp] at hl

private theorem right (hr : guardedProg.Runs rs) (hx : guardedProg.Executes rs G) (ha : G.Admitted) : ¬G.Faulty := by
  have shape : ∀ u, G.issueOf u = none ∧ ¬G.mbUpdate u ∧
      (∀ a ∈ G.acc? u, a.2.defined = true) ∧ (G.strong u → ¬G.IsInit u) := by
    intro u
    rcases events hr hx ha u with ⟨_,he⟩ | ⟨t,i,k,j,x,he,hs⟩
    · simp [Exec.issueOf,Exec.mbUpdate,Exec.upd?,Exec.acc?,Exec.strong,Exec.scope?,he]
    cases hs <;> simp [Exec.issueOf,Exec.mbUpdate,Exec.upd?,Exec.acc?,Exec.IsInit,he,ld,
      Op.mapR,Op.defined,Val.obj]
  apply Exec.not_faulty
  · rintro ⟨l,a,b,hw,_,hi,hj,hl,hm,hu,hat,_⟩
    exact Exec.ne_of_conflict hw hi hu hat (unique hr hx ha hw hi hj hl hm)
  · rintro r ⟨_,w,l,rf,hl⟩
    obtain ⟨hw,hd,hm,hn⟩ := ha.wf.rf_wf w _ _ rf
    rcases accessed hr hx ha hd.not_init hn with ⟨t,rfl⟩ | ⟨_,_,he⟩
    · rw [Exec.wv,source hr hx ha hw hm] at hl; cases hl.1
    · exact he hd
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
      have ht : guardedProg.space l = .global ∨ guardedProg.space l = .shared := by
        rcases accessed hr hx ha ni hn with ⟨t,rfl⟩ | h'
        · exact .inl (initByte t).1
        · exact .inr h'.1
      rw [(numbers hr hx w).1 l hm ht] at ho; contradiction
    · rw [hx.space] at sp
      rcases accessed hr hx ha ((shape u).2.2.2 hs) hl with ⟨t,rfl⟩ | h
      · rw [(initByte t).1] at sp; contradiction
      · rw [h.1] at sp; contradiction
  · rintro ⟨_,w,_,_,_,h,_⟩; rw [(shape w).1] at h; contradiction
  · rintro ⟨u,l,(rem|⟨_,_,_,he,_⟩),_⟩
    · have sp := rem.2.2.1
      rcases accessed hr hx ha rem.not_init rem.2.1 with ⟨t,rfl⟩ | h
      · simp [hx.space,(initByte t).1] at sp
      · exact rem.2.2.2 h.2.1
    · rw [(shape u).1] at he; contradiction
  · rintro ⟨w,hw,_⟩; rw [(numbers hr hx w).2] at hw; contradiction
  · intro bad
    obtain ⟨t,r,mem,s,hs,h⟩ := hx.failed_iff.1 bad
    cases (Run.quiet (quiet t) (hr.1 t).choose_spec r mem).symm.trans (StepOut.fails_iff.2 ⟨s,hs,h⟩)

theorem no_hang : ¬guardedProg.Hangs := by
  rintro ⟨rs,hsched,E,G,D,_,hx,⟨_,blocked,_,⟨u,hu,hnd⟩,_⟩,_,hend⟩
  have hr := Prog.Runs.of_post hsched hend
  obtain ⟨b,⟨_,hb,_⟩,_⟩ := (((blocked.2 u hu).1 hnd).resolve_right (Exec.KeptBack.none u)).2
  rcases all_plain hr hx b with ⟨_,he⟩ | ⟨t,i,k,x,he,hp⟩
  · simp [Exec.blocks,Exec.acc?,he] at hb
  unfold plain at hp
  split at hp <;> try contradiction
  all_goals simp [Exec.blocks,Exec.acc?,he,Op.mapR,Op.blocks] at hb

/-- All three conjuncts of safety before counting effects past failures. -/
theorem originally_safe :
    ¬guardedProg.OrdinaryFailure ∧
    (∃ n, ∀ rs, guardedProg.Runs rs →
      ∀ (E : Type) (G : Exec (ids T Nat Nat L) E), guardedProg.Executes rs G → G.Admitted →
        (∀ t, (rs t).length ≤ n) ∧ ¬G.Wrong ∧ (guardedProg.Complete rs → ¬G.Faulty)) ∧
    ¬guardedProg.Hangs := by
  refine ⟨ordinary,⟨10,fun rs hr _ G hx ha => ?_⟩,no_hang⟩
  have good := right hr hx ha
  exact ⟨fun t => (trace hr hx ha (t := t) (hr.1 t).choose_spec).1,fun h => good (.inl h),fun _ => good⟩

#print axioms originally_safe

theorem cycle : guardedProg.FaultCycle := guarded.ordinary_or_cycle.resolve_left ordinary

#print axioms cycle

end Lachesis.LoadBuffering.Guarded
