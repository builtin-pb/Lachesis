import Proofs.Kit.Barriers.Dispatch.Mailbox
import Proofs.Kit.Barriers.Trace.Phases

/-!
# Why an acquiring wait is present even before an ordinary load

A passive read is not an effect for the execution-precedence rule.
Use the acquire's own enablement. This works on a stall restriction
as well as on complete events of a prefix of the thread runs.
-/

namespace Lachesis

namespace Flow.Barriers.Blocks

open Exec.Protocol Prog Front

variable {Q R E : Type} {d : KDecoded} {ℓ : KLaunch}
  {s : Description Q} {v : String} {finish : Q} {a : Schedule R LocalWord Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc} {use : LocalWord → Bool}
  {h : Blocks s d ℓ v finish} {win : Nat → Nat → Fin 32}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {tr : Fin ℓ.nctas → Script a}

theorem Selected.handoff
    (account : h.Selected a use win tape G name (fun t => (runs t).length) f tr)
    (B : Exec.Protocol.Prefix (ℓ.prog d) runs G)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {z : Mailbox}
    (ok : z.Scanned (s.crew.memberAt (ℓ := ℓ) win t).inp.base (tape t))
    (kept : use (.mb z.full)) (align : z.full%8 = 0)
    {g i d₁ d₂ src}
    (line : d.body[((tape t).st i).pc]? = some (g,.ld .weak (.sp .shared) 8 [d₁,d₂] src))
    {b k e} (ev : G.ev b = .own t (t,i) k e) :
    let marks u := (f.marks u).filter (selected use ∘ Prod.snd)
    let chart := f.chart marks name (h.thread t.1) (wins (ℓ := ℓ) win t.1)
    let code := (tr t.1).trace.map Stamp.toPacket
    let p := (chart.layout s.crew code G).plan a.mode (tr t.1).trace
    ∃ q m u, p.Wait (.mb z.full) q ∧ G.po q b ∧ G.ev q = .own t (t,m) 1 u ∧ i = m+1 := by
  intro marks chart code p
  have len := B.events.own_lt ev
  obtain ⟨m,bit,u,rfl,hit⟩ := Mailbox.before h ok len line
  obtain ⟨q,seen⟩ := B.events.acquire_before ev (.inl (Nat.lt_succ_self _))
    (show ownAt runs t m 1 0 = _ from hit) rfl rfl
  obtain ⟨_,hf,limit,placed,_,_,accounts,_⟩ := account
  obtain ⟨_,reads,idx,_⟩ := accounts t.1
  let l := Loc.byte v (some (t.1,none)) z.full
  have byte : l ∈ LocalWord.fp v t.1 (.mb z.full) := by simp [l,LocalWord.fp,align]
  have inQ : G.In q l := by simp only [Exec.In,Exec.fp,seen,Ev.fp]; exact byte
  exact ⟨q,m,_,h.acquire placed hf hn (limit.symm ▸ CutReads.full B.events) kept inQ byte seen trivial reads idx,
    B.events.order seen ev (.inl (Nat.lt_succ_self _)),seen,rfl⟩

end Flow.Barriers.Blocks

end Lachesis

/-!
## All the effects of the units that have been issued

A restriction has its own event names. The issuer's presence suffices
for every event of this unit, without any totality on the suffix.
-/

namespace Lachesis.Prog

open Exec.Protocol

variable {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
  {P : Prog Th Cta Clu L R} {name : E → Name Th L}

def Units (P : Prog Th Cta Clu L R) (runs : Th → List (StepOut L)) (name : E → Name Th L) :=
  ∀ {t n k i}, name i = .own t n 0 k →
    ∀ j, (P.evAt runs (.unit t n k j)).isSome → ∃ e, name e = .unit t n k j

def Issued (P : Prog Th Cta Clu L R) (runs : Th → List (StepOut L))
    (G : Exec (ids Th Cta Clu L) E) :=
  Prefix P runs G ∧ ∃ name, Function.Injective name ∧ P.Units runs name ∧
    ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name)

theorem Executes.issued (he : P.Executes runs G) : P.Issued runs G := by
  refine ⟨.full he,?_⟩
  obtain ⟨name,inj,total,hn,_⟩ := he
  exact ⟨name,inj,fun _ j => total _,hn⟩

theorem Executes.issuedAt (he : P.Executes runs G) {D : E → Prop} (hh : G.HangAt D)
    {H : Exec (ids Th Cta Clu L) {e // D e}} (hp : G.RestrictsTo D H) : P.Issued runs H := by
  refine ⟨.stall he hh hp,?_⟩
  obtain ⟨name,inj,total,hn,_⟩ := he
  refine ⟨fun x => name x.val,fun _ _ h => Subtype.ext (inj h),?_,fun e => ?_⟩
  · intro t n k i issue j valid
    obtain ⟨e,pos⟩ := total (.unit t n k j) valid
    have source : G.issueOf e = some i.val := by
      cases h : G.ev e with
      | unit a b =>
        obtain ⟨_,_,_,_,_,_,eq,_,_,src,_⟩ := unit_name hn h
        cases pos.symm.trans eq
        rw [Exec.issueOf,h,inj (src.trans issue.symm)]
      | _ =>
        have hit := hn e
        simp [evAt,pos,h,Event.mapE,Option.bind_eq_some_iff,Option.map_eq_some_iff] at hit
    exact ⟨⟨e,hh.2.2.1 e i.val i.property source⟩,pos⟩
  rw [hn,← hp.1 e,Event.mapE_mapE]; rfl

end Lachesis.Prog

/-! ## Identify a cancellation issue by its actual record -/

namespace Lachesis.Flow.Barriers.Mailbox

open Front Prog Exec.Protocol

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}

theorem asking_at {n k j r : Nat} (checked : tests e.code)
    (event : rs[n]?.bind (fun out => out.own[k]?.bind (·[j]?)) = some (.issue (.tryCancel r))) :
    ∃ a mb, e.code[(x.st n).pc]? = some (none,.tryCancel a mb true) := by
  obtain ⟨out,hr,list,hl,hit⟩ := (show ∃ out, rs[n]? = some out ∧
      ∃ list : List (Ev L), out.own[k]? = some list ∧ list[j]? = some (.issue (.tryCancel r)) by
    simpa only [Option.bind_eq_some_iff] using event)
  have valid := x.step hr
  unfold Valid at valid
  split at valid
  · rename_i g i line
    obtain ⟨c,step⟩ := valid
    by_cases present : ∃ a mb cm, i = .tryCancel a mb cm
    · obtain ⟨a,mb,cm,rfl⟩ := present
      have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 _ (List.mk_mem_zipIdx_iff_getElem?.mpr line)
      have shape : g = none ∧ cm = true := by simpa using h
      exact ⟨a,mb,by rw [shape.1,shape.2] at line; exact line⟩
    push Not at present
    exact (step_noCancel present step _ (List.mem_of_getElem? hl) r (List.mem_of_getElem? hit)).elim
  contradiction

end Lachesis.Flow.Barriers.Mailbox

/-!
## All the events of one single-destination cancellation

The two unit names yield the payload and completion on the full
event set of a prefix or the events done in a stall.
-/

namespace Lachesis.Prog

variable {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
  {P : Prog Th Cta Clu L R} {name : E → Name Th L} {t : Th} {n r : Nat}
  {xs fp : List L} {v : Val} {i w a : E}
  (inj : Function.Injective name)
  (all : P.Units runs name)
  (hn : ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name))
  (record : (runs t)[n]? = some ⟨[[.issue (.tryCancel r)]],
    [[⟨xs,.write .weak r⟩,.signal fp (.mb 0 (-16)) v]]⟩)

include hn record

theorem request_name {k o} (ev : G.ev i = .own t (t,n) k o) :
    name i = .own t n 0 0 ∧ k = 0 ∧ o = .issue (.tryCancel r) := by
  obtain ⟨m,j,eq,atI,hit⟩ := own_name hn ev
  obtain rfl := (Prod.mk.inj eq).2
  simp only [ownAt,record,Option.bind_some] at hit
  cases k <;> cases j <;> simp at hit
  exact ⟨atI,rfl,hit.symm⟩

theorem request_units {b} (issue : name i = .own t n 0 0)
    (ev : G.ev a = .unit i b) :
    (name a = .unit t n 0 0 ∧ b = ⟨xs,.write .weak r⟩) ∨
      (name a = .unit t n 0 1 ∧ b = .signal fp (.mb 0 (-16)) v) := by
  obtain ⟨_,_,_,j,_,y,nm,atR,hit,atI,eq⟩ := unit_name hn ev
  cases atI.symm.trans issue
  rw [record] at atR
  cases atR
  simp only [List.getElem?_cons_zero,Option.bind_some] at hit
  rcases j with _|_|j
  · cases hit
    left
    refine ⟨nm,?_⟩
    rcases b with ⟨_,op⟩
    cases op <;> simp [Op.mapR] at eq ⊢
    exact eq
  · cases hit
    right
    refine ⟨nm,?_⟩
    rcases b with ⟨_,op⟩
    cases op <;> simp [Access.signal,Op.mapR] at eq ⊢
    exact eq
  simp at hit

include inj all in
theorem request_pair (issue : name i = .own t n 0 0) :
    ∃ w a, name w = .unit t n 0 0 ∧ name a = .unit t n 0 1 ∧
      G.ev w = .unit i ⟨xs,.write .weak r⟩ ∧
      G.ev a = .unit i (.signal fp (.mb 0 (-16)) v) ∧
      ∀ y, G.issueOf y = some i → G.WriteOnly y → y = w := by
  obtain ⟨w,hw⟩ := all issue 0 (by simp [evAt,record])
  obtain ⟨a,ha⟩ := all issue 1 (by simp [evAt,record])
  have unit {u j} (atU : name u = .unit t n 0 j) : ∃ b, G.ev u = .unit i b := by
    cases h : G.ev u with
    | unit b op =>
      obtain ⟨_,_,_,_,_,_,eq,_,_,src,_⟩ := unit_name hn h
      cases eq.symm.trans atU
      cases inj (src.trans issue.symm)
      exact ⟨_,rfl⟩
    | _ =>
      have := hn u
      simp [evAt,atU,record,h,Event.mapE,Option.map_eq_some_iff] at this
  obtain ⟨_,atW⟩ := unit hw
  obtain ⟨_,atA⟩ := unit ha
  refine ⟨w,a,hw,ha,?_,?_,?_⟩
  · rcases request_units hn record issue atW with ⟨_,rfl⟩|⟨bad,_⟩
    · exact atW
    cases hw.symm.trans bad
  · rcases request_units hn record issue atA with ⟨bad,_⟩|⟨_,rfl⟩
    · cases ha.symm.trans bad
    exact atA
  intro y iy wo
  cases h : G.ev y with
  | unit j op =>
    obtain rfl : j = i := by simpa [Exec.issueOf,h] using iy
    rcases request_units hn record issue h with ⟨hit,_⟩|⟨_,rfl⟩
    · exact inj (hit.trans hw.symm)
    exact (wo.2 (by simp [Exec.Reads,Exec.acc?,h,Access.signal,Op.reads])).elim
  | _ => simp [Exec.issueOf,h] at iy

end Lachesis.Prog
