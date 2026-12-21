import Proofs.Kit.Barriers.Phase.Entrance
import Proofs.Kit.Barriers.Trace.Blocks
import Proofs.Kit.Matrix.Handoff

/-!
# Object reads are inside the selected record prefix

A later read of an object cannot already be present when a blocking
record is pending. This relies on its being an effect and a read.
It would not be valid for a weak initialization.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog

variable {Th Cta Clu L U E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L U} {G : Exec (ids Th Cta Clu L) E} {runs : Th → List (StepOut L)}
  {limit : Th → Nat} {D : E → Prop} {H : Exec (ids Th Cta Clu L) {e // D e}}

def CutReads (G : Exec (ids Th Cta Clu L) E) (limit : Th → Nat) :=
  ∀ {e t n k fp s u y}, G.ev e = .own t (t,n) k (.acc ⟨fp,.read s u y⟩) → G.obj e → n < limit t

theorem CutReads.full (he : P.ExecutesUpTo runs G) :
    CutReads G (fun t => (runs t).length) := by
  intro e t n k fp s u y ev _
  exact he.own_lt ev

theorem CutReads.stall (he : P.Executes runs G) (hang : G.HangAt D)
    (hp : G.RestrictsTo D H)
    (ends : ∀ t, limit t = (runs t).length ∨
      ∃ b m k y, G.ev b = .own t (t,m) k y ∧ G.WaitsAt D b ∧ limit t = m+1) :
    CutReads H limit := by
  intro e t n k fp s u y ev obj
  have raw := hp.own_iff.mp ev
  rcases ends t with eq | ⟨b,m,i,y,atB,hb,eq⟩
  · rw [eq]; exact he.upTo.own_lt raw
  rw [eq]
  apply Nat.lt_succ_of_le
  refine le_of_not_gt fun late => hb.1 ?_
  refine he.upTo.done_before hang ⟨_,_,_,_,atB⟩ (he.upTo.order atB raw (.inl late)) e.property
    (.inr (.inl ?_)) (fun h => h.2 (by simp [Exec.Reads,Exec.acc?,raw,Op.mapR,Op.reads]))
  cases u <;> simp [Exec.obj,Exec.acc?,raw,ev,Op.mapR,Op.obj] at obj ⊢ <;> assumption

end Lachesis.Flow.Barriers

/-!
## A signal or parity query has a real position in the report

Allocation and data effects must avoid the word. The remaining
classification below applies even to a probe whose acquire is
absent. It needs no phase number or agreement of the control paths.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog

variable {Th Cta Clu L U E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L U} {G : Exec (ids Th Cta Clu L) E} {runs : Th → List (StepOut L)}
  {name : E → Name Th L} {f : Report Th L} {e : E}

/-- Only accesses to the barrier object, or the launch's own initial
byte, can overlap this reserved storage. -/
def Reserved {I : Ids} (G : Exec I E) (bytes : List I.Loc) : Prop :=
  ∀ {e l}, G.In e l → l ∈ bytes → G.Reads e ∨ G.Writes e →
    G.IsInit e ∨ G.IsMbarInit e ∨ G.mbUpdate e ∨ ∃ x ∈ G.acc? e, x.2.query

namespace Report

theorem query_own {I : Ids} {G : Exec I E} (query : ∃ x ∈ G.acc? e, x.2.query) :
    ∃ t r k fp s b v, G.ev e = .own t r k (.acc ⟨fp,.read s (.test (.parity b)) v⟩) ∨
      G.ev e = .own t r k (.acc ⟨fp,.read s (.wait (.parity b)) v⟩) := by
  cases he : G.ev e with
  | unit _ x =>
    obtain ⟨_,o⟩ := x
    cases o <;> simp [Exec.acc?,he,Op.query] at query
  | own t r k x =>
    cases x with
    | acc x =>
      obtain ⟨fp,o⟩ := x
      cases o with
      | read s use v =>
        cases use with
        | ret => simp [Exec.acc?,he,Op.mapR,Op.query] at query
        | test c | wait c =>
          cases c <;> simp [Exec.acc?,he,Op.mapR,Op.query] at query
          first | exact ⟨t,r,k,fp,s,_,v,.inl rfl⟩ | exact ⟨t,r,k,fp,s,_,v,.inr rfl⟩
      | _ => simp [Exec.acc?,he,Op.mapR,Op.query] at query
    | _ => simp [Exec.acc?,he] at query
  | init => simp [Exec.acc?,he] at query

theorem query_read {I : Ids} {G : Exec I E} (query : ∃ x ∈ G.acc? e, x.2.query) : ¬G.Writes e := by
  obtain ⟨_,_,_,_,_,_,_,he|he⟩ := query_own query
  all_goals simp [Exec.Writes,Exec.acc?,he,Op.mapR,Op.writes]

variable (hf : f.Valid runs name G)
  (hn : ∀ a, P.evAt runs (name a) = some ((G.ev a).mapE name))

include hf hn

private theorem asked (inside : CutReads G f.limit)
    (query : ∃ x ∈ G.acc? e, x.2.query) :
    ∃ t n w u, (n,.wait w u) ∈ f.marks t ∧ G.fp e = f.atWord t w ∧
      Chart.Source G t n e ∧ G.strong e ∧ G.obj e := by
  obtain ⟨t,r,k,fp,s,b,v,he|he⟩ := query_own query
  all_goals
    obtain ⟨n,j,rfl,_,hr⟩ := Prog.own_name hn he
    obtain ⟨row,hr,h⟩ := Option.bind_eq_some_iff.mp hr
    have lt : n < f.limit t := inside he
      (by simp [Exec.obj,Exec.acc?,he,Op.mapR,Op.obj,Cond.obj])
    have emits := hf.emits _ _ _ hr lt
  · obtain ⟨w,p,fp',rfl⟩ := emits.probes h
    exact ⟨t,n,w,_,mem.mpr ⟨lt,List.mem_filter.mpr ⟨p,rfl⟩⟩,by rw [Exec.fp,he]; exact fp',
      ⟨e,_,_,he,.inl rfl⟩,by simp [Exec.strong,Exec.scope?,Exec.acc?,he,Op.mapR,Op.scope?],
      by simp [Exec.obj,Exec.acc?,he,Op.mapR,Op.obj,Cond.obj]⟩
  obtain ⟨_,fp',eq,w,u,p⟩ := emits.waits h trivial
  have strength := (Op.read.inj eq).1
  subst s
  exact ⟨t,n,w,u,mem.mpr ⟨lt,List.mem_filter.mpr ⟨p,rfl⟩⟩,
    by rw [Exec.fp,he]; exact fp'.trans (emits.reads _ _ p).byte,
    ⟨e,_,_,he,.inl rfl⟩,by simp [Exec.strong,Exec.scope?,Exec.acc?,he,Op.mapR,Op.scope?],
    by simp [Exec.obj,Exec.acc?,he,Op.mapR,Op.obj,Cond.obj]⟩

theorem access (inj : Function.Injective name)
    (inside : CutReads G f.limit)
    (use : G.mbUpdate e ∨ ∃ x ∈ G.acc? e, x.2.query) :
    ∃ t n w p, (n,p) ∈ f.marks t ∧ G.fp e = f.atWord t w ∧ Chart.Source G t n e ∧
      G.strong e ∧ G.obj e ∧ ((∃ u, p = .post w u) ∨ ∃ u, p = .wait w u) := by
  rcases use with mb | query
  · obtain ⟨u,hu,hc,ho⟩ : ∃ u, G.upd? e = some u ∧ contribution u ∧ u.obj := by
      rcases mb with ⟨_,_,h⟩|h <;> exact ⟨_,h,trivial,rfl⟩
    obtain ⟨t,n,w,lt,need,send,he⟩ := event_record hn hu (fun t n r hr use =>
      hf.emits t n r hr (hf.includes t n (List.getElem?_eq_some_iff.mp hr).1 use)) hc
    have mark : (n,Pulse.post w u) ∈ f.marks t :=
      mem.mpr ⟨hf.includes _ _ lt need,List.mem_filter.mpr ⟨send,rfl⟩⟩
    have posted : (f.chart f.marks name (fun _ _ => t) (fun _ => 0)).post t n = some e :=
      (post_iff inj).mpr he
    obtain ⟨upd,source,fp⟩ := signal hf inj hn mark posted
    refine ⟨t,n,w,_,mark,fp,source,?_,(upd.modifies ho).obj,.inl ⟨u,rfl⟩⟩
    obtain ⟨_,_,_,_,hit,_⟩ := upd
    rw [Exec.strong,Exec.scope?]
    split <;> first | rfl | rw [hit]; rfl
  obtain ⟨t,n,w,u,mem,fp,src,strong,obj⟩ := asked hf hn inside query
  exact ⟨t,n,w,_,mem,fp,src,strong,obj,.inr ⟨u,rfl⟩⟩

end Report

end Lachesis.Flow.Barriers

/-!
## The initial value reaches each kind of use

An own object operation is ordinary. The unit's signal uses D-INIT
through its issue. The extra ordering premise is needed only on the
Tensor Core issue, where ordinary program order would be insufficient.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog Front

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {v : String} {b n : Nat}
  {a i y z : E}

theorem Chart.Source.here (B : (ℓ.prog d).ExecutesUpTo runs G)
    (source : Source G t n a) (home : G.fp a = LocalWord.fp v t.1 (.mb b))
    (obj : G.obj a) : G.ctaOf a = t.1.val ∧ G.proxy a = .generic := by
  obtain ⟨e,k,o,he,rfl|issue⟩ := source
  · exact ⟨B.own_cta he,Exec.proxy_own he⟩
  cases ha : G.ev a with
  | unit j u =>
    have h : u.op.obj := by simpa [Exec.obj,Exec.acc?,ha] using obj
    simp [Exec.issueOf,ha] at issue
    subst j
    have fp : u.fp = LocalWord.fp v t.1 (.mb b) := by simpa [Exec.fp,ha] using home
    have nomap : u.op.operand? = none := by
      cases hop : u.op with
      | read _ use _ => cases use; simp_all [Op.obj]
      | _ => simp [Op.operand?]
    refine ⟨?_,by simp [Exec.proxy,ha,h,nomap]⟩
    obtain ⟨_,_,_,_,_,ct,_,_,hm,_⟩ := B
    simp only [Exec.ctaOf,Exec.thOf,ha,he,ct,hm]
    cases hf : u.fp.find? (G.space · = .shared) with
    | none => rfl
    | some l =>
      have mem := List.mem_of_find?_eq_some hf
      rw [fp,LocalWord.fp] at mem
      split at mem
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        rfl
      contradiction
  | _ => simp [Exec.issueOf,ha] at issue

/-- The signal, if issued by tcgen05, is separated from a preceding
entry by the appropriate path. Other uses need no such obligation. -/
def Fenced (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (entry : BarId) : Prop :=
  ∀ ⦃c y a i⦄, G.In y (.bar c entry) → G.Reads y → G.po y i → G.mbUpdate a → G.issueOf a = some i →
    G.tcgen05 i → G.BasePath y i

theorem reaches {c : Nat} {entry : BarId} (ha : G.Admitted) (ht : Fenced G entry)
    (hz : G.IsMbarInit z) (same : G.fp z = G.fp a)
    (obj : G.obj a) (path : G.BasePath z y) (atY : G.In y (.bar c entry))
    (po : G.po y i) (read : G.Reads y) (plain : G.tcgen05 y = false) (use : G.mbUpdate a ∨ ∃ x ∈ G.acc? a, x.2.query)
    (next : a = i ∨ G.issueOf a = some i) : G.Cause z a := by
  have ordinary (hi : G.tcgen05 i = false) :=
    path.trans (Exec.CausalPo.ordinary po plain hi).base
  rcases next with rfl | issue
  · obtain ⟨_,_,_,_,_,he⟩ := hz
    obtain ⟨t,r,k,o,he'⟩ : G.IsThread a := by
      cases h : G.ev a with
      | own => exact ⟨_,_,_,_,h⟩
      | _ => simp [Exec.po,h] at po
    have normal : G.tcgen05 a = false := by
      rcases use with ⟨⟨_,_,hu⟩ | hu⟩ | ⟨x,hx,hq⟩
      · exact Exec.tcgen05_upd rfl hu
      · exact Exec.tcgen05_upd rfl hu
      cases o with
      | acc o =>
        obtain ⟨_, op⟩ := o
        simp only [Exec.acc?, he', Option.mem_def, Option.some.injEq] at hx
        subst hx
        cases op <;> simp_all [Exec.tcgen05, Op.query, Op.mapR]
      | _ => simp [Exec.acc?, he'] at hx
    exact ha.base_cause (ordinary normal) (Exec.proxy_own he) (Exec.proxy_own he')
  refine .inr (.inr ⟨hz,obj,fun l => by rw [Exec.In,Exec.In,same],⟨i,issue,?_⟩⟩)
  cases ht' : G.tcgen05 i
  · exact Exec.BasePath.reach (ordinary ht')
  have mb : G.mbUpdate a := use.resolve_right fun query => by
    obtain ⟨_,_,_,_,_,_,_,h|h⟩ := Report.query_own query <;> simp [Exec.issueOf,h] at issue
  exact Exec.BasePath.reach (path.trans (ht atY read po mb issue ht'))

end Lachesis.Flow.Barriers

/-!
## From publication and isolation to the phase invariant

An object may so far have only an initialization or a probe, with
no active seat or blocking observation. Obtain the actual initializer
from the access. An untouched word in the unexecuted remainder of
a script does not need one.
-/

namespace Lachesis.Exec.Protocol

open Flow.Barriers

variable {I : Ids} {E J W A : Type} {G : Exec I E} {f : Layout W A E} {w : W}
  {mode : W → Mode} {T : List (Stamp W A)}
  (acc : f.Accounts mode T G) (cert : Stamp.Checked mode T)

include acc cert in

theorem Layout.Accounts.modifies {e : E} (arr : (f.plan mode T).Arr w e) :
    ∃ u, Modifies G e u := by
  obtain ⟨_,_,x,hx,_,_,hk,hs⟩ := arr
  exact ⟨_,(acc.update hx hk (cert.update hx hk) hs).modifies (Mode.upd_obj ..)⟩

include acc cert in
theorem Layout.Accounts.plain {e : E} (arr : (f.plan mode T).Arr w e) : G.tcgen05 e = false := by
  obtain ⟨_,_,x,hx,_,_,hk,hs⟩ := arr
  exact (acc.update hx hk (cert.update hx hk) hs).plain

include acc cert in
theorem Layout.Accounts.returns {e : E} (adm : G.Admitted) (wait : (f.plan mode T).Wait w e) :
    ∃ c, Return G e c := by
  obtain ⟨_,x,hx,_,_,hw,he⟩ := wait
  rcases acc.test cert hx hw he with ⟨_,h⟩ | ⟨_,_,_,_,_,_,_,h⟩ <;> exact ⟨_,h.returns adm⟩

include acc cert in
theorem Layout.Accounts.read {e : E} (adm : G.Admitted)
    (use : (f.plan mode T).Arr w e ∨ (f.plan mode T).Wait w e) : G.Reads e := by
  rcases use with arr | wait
  · exact (acc.modifies cert arr).choose_spec.reads
  exact (acc.returns cert adm wait).choose_spec.reads

variable {p : J → Plan W E} {keep : W → Bool} {bytes : J → W → List I.Loc} {j : J}

theorem Located.shared (loc : Located p G bytes keep) (born : E → Prop)
    (kept : keep w)
    (update : ∀ {e}, (p j).Arr w e → ∃ u, Update G e u)
    (touch : ∃ e l, G.In e l ∧ l ∈ bytes j w ∧ (G.Reads e ∨ G.IsMbarInit e))
    (reserve : Reserved G (bytes j w))
    (info : ∀ {z}, born z → G.IsMbarInit z ∧ G.fp z = bytes j w ∧
      G.wv z = ((p j).mode w).state 0 ∅)
    (uniq : ∀ {x y}, born x → born y → x = y)
    (fresh : ∀ {x l}, G.IsMbarInit x → G.In x l → l ∈ bytes j w → born x)
    (seen : ∀ {e l}, G.Reads e → G.In e l → l ∈ bytes j w →
      ∃ z, born z ∧ G.Cause z e ∧ G.strong e ∧
        G.proxy e = .generic ∧ G.ctaOf e = G.ctaOf z) :
    ∃ z, (p j).Word G w z ∧ born z := by
  obtain ⟨e,l,hit,hl,event⟩ := touch
  obtain ⟨z,birth⟩ : ∃ z, born z := by
    rcases event with read | init
    · obtain ⟨z,h,_⟩ := seen read hit hl
      exact ⟨z,h⟩
    exact ⟨e,fresh init hit hl⟩
  obtain ⟨⟨_,_,_,_,_,hz⟩,fp,state⟩ := info birth
  have first {a} (ha : G.Reads a) (hs : G.SameFp a z) :
      G.Cause z a ∧ G.strong a ∧ G.proxy a = .generic ∧ G.ctaOf a = G.ctaOf z := by
    obtain ⟨y,hy,r⟩ := seen ha ((hs l).mpr (by rw [In,fp]; exact hl)) hl
    exact uniq hy birth ▸ r
  refine ⟨z,loc.word kept update ⟨l,hl⟩ fp
    (by simp [Writes,acc?,hz,Op.mapR,Op.writes]) (by simp [Reads,acc?,hz,Op.mapR,Op.reads])
    state ?_ (fun _ ha hs _ => ⟨.inr (first ha hs).1,(first ha hs).2.1,(first ha hs).2.2.1⟩)
    (fun _ _ ha hs hb ht => ScopeIncludes.of_cta ((first ha hs).2.2.2.trans (first hb ht).2.2.2.symm)),birth⟩
  rintro a hw ⟨l,al,zl⟩
  rw [In,fp] at zl
  rcases reserve al zl (.inr hw) with hi | h | (⟨_,_,h⟩|h) | query
  · exact .inl ⟨hi,not_init_own hz⟩
  · exact .inr (.inl (uniq (fresh h al zl) birth))
  · exact .inr (.inr ⟨_,h,trivial⟩)
  · exact .inr (.inr ⟨_,h,trivial⟩)
  exact (Report.query_read query hw).elim

end Lachesis.Exec.Protocol

/-!
## Recover every access by overlap with one reserved byte

The initializer uses a full report. A query needs only the record
of each object read. Presence of an event still requires it to be
in the execution, which can itself be a restriction. The report chooses neither the thread of an event
nor the barrier on which it occurs.
-/

namespace Lachesis.Flow.Barriers.Blocks

open Exec.Protocol Prog Front

variable {Q E : Type} {d : KDecoded} {ℓ : KLaunch}
  {s : Description Q} {v : String} {finish : Q}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {j : Fin ℓ.nctas} {b : Nat} {z e : E} {l : Loc} {keep : LocalWord → Bool}
  (h : Blocks s d ℓ v finish)
  (placed : ∀ t, f.atWord t = LocalWord.fp v t.1)
  (B : Exec.Protocol.Prefix (ℓ.prog d) runs G)
  (hf : f.Valid runs name G)
  (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
  (full : ∀ t, f.limit t = (runs t).length)

include h placed B

theorem installed (hz : f.Installed G s.crew (h.thread j) b z) :
    G.IsMbarInit z ∧ G.fp z = LocalWord.fp v j (.mb b) ∧ G.ctaOf z = j.val := by
  obtain ⟨r,i,_,_,_,_,_,_,he⟩ := hz
  exact ⟨⟨_,_,_,_,_,he⟩,by rw [Exec.fp,he,placed]; rfl,B.events.own_cta he⟩

include hf hn full

omit B in
theorem fresh (hz : G.IsMbarInit z) (hit : G.In z l) (byte : l ∈ LocalWord.fp v j (.mb b)) :
    f.Installed G s.crew (h.thread j) b z := by
  obtain ⟨t,_,_,_,_,he⟩ := hz
  obtain ⟨o,fp,root⟩ := Report.Valid.root hf hn (full t) he
  simp only [Exec.In,Exec.fp,he,Ev.fp,fp,placed] at hit
  obtain ⟨j',r,i,hr,hi,rfl⟩ := h.cover t
  obtain ⟨eq,same⟩ := LocalWord.apart hit byte
  obtain rfl := Fin.ext (a := j') (b := j) eq
  cases same
  exact ⟨r,i,hr,hi,root⟩

omit full in
theorem touches (inside : CutReads G f.limit) (inj : Function.Injective name)
    (reserve : Reserved G (LocalWord.fp v j (.mb b))) (kept : keep (.mb b))
    (he : G.Reads e) (hit : G.In e l) (byte : l ∈ LocalWord.fp v j (.mb b)) :
    G.strong e ∧ G.proxy e = .generic ∧ G.ctaOf e = j.val ∧ G.obj e ∧
      G.fp e = LocalWord.fp v j (.mb b) ∧ (G.mbUpdate e ∨ ∃ x ∈ G.acc? e, x.2.query) ∧
      ∃ r i n p, r < s.crew.roles ∧ i < s.crew.size r ∧
        (n,p) ∈ (f.marks (h.thread j r i)).filter (selected keep ∘ Prod.snd) ∧
        ((∃ u, p = .post (.mb b) u) ∨ ∃ u, p = .wait (.mb b) u) ∧ Chart.Source G (h.thread j r i) n e := by
  rcases reserve hit byte (.inl he) with ⟨_,_,init⟩ | ⟨_,_,_,_,_,root⟩ | use
  · simp [Exec.Reads,Exec.acc?,init] at he
  · simp [Exec.Reads,Exec.acc?,root,Op.mapR,Op.reads] at he
  obtain ⟨t,n,w,p,mark,fp,src,strong,obj,effect⟩ := Report.access hf hn inj inside use
  rw [placed] at fp
  rw [Exec.In,fp] at hit
  obtain ⟨j',r,i,hr,hi,rfl⟩ := h.cover t
  obtain ⟨eq,rfl⟩ := LocalWord.apart hit byte
  obtain rfl := Fin.ext (a := j') (b := j) eq
  obtain ⟨cta,proxy⟩ := src.here B.events fp obj
  refine ⟨strong,proxy,cta,obj,fp,use,r,i,n,p,hr,hi,List.mem_filter.mpr ⟨mark,?_⟩,effect,src⟩
  rcases effect with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact kept

end Lachesis.Flow.Barriers.Blocks

/-!
## All initializers, independent of later control flow

The projection on the full tape can account for a speculated weak
initialization beyond the first pending wait. Only these facts
about the physical bytes are needed by an independent account
on a shorter, possibly data-dependent, path.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog Front

variable {Q R E : Type} {d : KDecoded} {ℓ : KLaunch}
  {s : Description Q} {v : String} {finish : Q} {a : Schedule R LocalWord Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {entry : LocalWord} {m : Nat} {use : LocalWord → Bool}

def Initializes (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (v : String) (j : Fin ℓ.nctas) (b : Nat) (z : E) :=
  G.IsMbarInit z ∧ ∃ l, G.In z l ∧ l ∈ LocalWord.fp v j (.mb b)

structure Initializers (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (v : String) (mode : LocalWord → Mode) : Prop where
  info : ∀ {j b z}, Initializes (ℓ := ℓ) G v j b z → G.fp z = LocalWord.fp v j (.mb b) ∧
    G.wv z = (mode (.mb b)).state 0 ∅ ∧ G.ctaOf z = j.val
  unique : ∀ {j b x y}, Initializes (ℓ := ℓ) G v j b x → Initializes (ℓ := ℓ) G v j b y → x = y

theorem Blocks.initializers (h : Blocks s d ℓ v finish) (B : Exec.Protocol.Prefix (ℓ.prog d) runs G)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (hf : f.Valid runs name G) (full : ∀ t, f.limit t = (runs t).length)
    (placed : ∀ t, f.atWord t = LocalWord.fp v t.1)
    (win : Nat → Nat → Fin 32) (setup : Prepared s.crew s.sketch.start a entry m)
    (starts : ∀ j r i, r < s.crew.roles → i < s.crew.size r →
      f.Starts (h.thread j r i) use ((s.crew.lane r i (i == Blocks.wins (ℓ := ℓ) win j r)).first a s.sketch.start).2.2) :
    Initializers (ℓ := ℓ) G v a.mode := by
  have found {j b z} (hz : Initializes (ℓ := ℓ) G v j b z) :
      f.Installed G s.crew (h.thread j) b z := by
    obtain ⟨fresh,_,hit,byte⟩ := hz
    exact h.fresh placed hf hn full fresh hit byte
  have bound (j : Fin ℓ.nctas) (r : Nat) (hr : r < s.crew.roles) :
      Blocks.wins (ℓ := ℓ) win j r < s.crew.size r := by rw [h.widths r hr]; exact (win j r).isLt
  refine ⟨?_,fun {j b x y} hx hy =>
    Report.Installed.unique hf setup (starts j) (bound j) inj hn (found hx) (found hy)⟩
  intro j b z hz
  obtain ⟨_,fp,cta⟩ := h.installed placed B (found hz)
  refine ⟨fp,?_,cta⟩
  obtain ⟨r,i,hr,hi,n,lt,c,init,ev⟩ := found hz
  have seed := (starts j r i hr hi).has lt init
  have atRoot : (b,c.val) ∈ s.crew.roots s.sketch.start (opening a).1 := by
    refine List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,?_⟩
    rw [← setup.same r hr _ (bound j _ hr)]
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,mem_seeds.mpr seed⟩
  rw [(setup.mode _ _ atRoot).2]
  simp [Exec.wv,Exec.acc?,ev]

end Lachesis.Flow.Barriers
