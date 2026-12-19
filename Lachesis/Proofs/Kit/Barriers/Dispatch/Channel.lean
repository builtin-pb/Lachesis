import Proofs.Kit.Barriers.Phase.Packets
import Proofs.Kit.Barriers.Dispatch.Releases
import Proofs.Kit.Barriers.Dispatch.Response

/-!
# The data client of a selected response stream

Use the original chart, tapes and source classifier. A response is local
to one CTA and has one transaction completion. Every consuming lane
returns the slot. The producer is elected on one role. Other streams,
with different callers, can reuse the separate position lemmas.
-/

namespace Lachesis.Flow.Barriers.Mailbox

open Exec.Protocol Prog Front

variable {E : Type} {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

structure Channel (ℓ : KLaunch) (d : KDecoded)
    (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) where
  Q : Type
  R : Type
  kernel : Description Q
  stop : Q
  region : String
  block : Blocks kernel d ℓ region stop
  box : Mailbox
  empty : LocalWord
  sender : Nat
  schedule : Schedule R LocalWord Nat
  kept : LocalWord → Bool
  win : Nat → Nat → Fin 32
  tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)
  name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc
  report : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc
  script : Fin ℓ.nctas → Script schedule
  selectedRun : block.Selected schedule kept win tape G name (fun t => (runs t).length) report script
  scans : ∀ t, box.Scanned (kernel.crew.memberAt (ℓ := ℓ) win t).inp.base (tape t)
  tests : Mailbox.tests d.body
  origins : ∀ t, (kernel.crew.memberAt (ℓ := ℓ) win t).inp.source = requestSources (.mb box.full) empty
  aligned : box.full%8 = 0
  keptFull : kept (.mb box.full)
  mode : schedule.mode (.mb box.full) = .transfer 1 16
  returns : Chart.Returns kernel.crew empty
  elected : Chart.Elected kernel.crew (.mb box.full) (.mb 0 (-16))
  cycle : Recycle schedule (.mb box.full) empty sender kernel.crew.roles
  inj : Function.Injective name
  named : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name)

namespace Channel
variable (u : Channel ℓ d runs G) (j : Fin ℓ.nctas)

def ready := LocalWord.mb u.box.full

def bytes := span u.region j u.box.offset 16

def code := (u.script j).trace.map Stamp.toPacket

noncomputable def chart :=
  u.report.chart (fun t => (u.report.marks t).filter (selected u.kept ∘ Prod.snd))
    u.name (u.block.thread j) (Blocks.wins (ℓ := ℓ) u.win j)

noncomputable def plan := ((u.chart j).layout u.kernel.crew (u.code j) G).plan u.schedule.mode (u.script j).trace

theorem reads : (u.chart j).Reads u.kernel.crew (u.code j) runs G :=
  (u.selectedRun.2.2.2.2.2.2.1 j).2.1

theorem indexed :
    u.kernel.crew.Indexed (u.chart j).winner (u.code j) u.schedule.mode (u.script j).trace :=
  (u.selectedRun.2.2.2.2.2.2.1 j).2.2.1

theorem located : Located u.plan G (fun j => LocalWord.fp u.region j) u.kept :=
  u.selectedRun.2.2.2.2.2.2.2

theorem slots : ((u.plan j).mode u.ready).slots = 2 := by
  change (u.schedule.mode (.mb u.box.full)).slots = 2
  rw [u.mode]
  rfl

theorem finalUpdate : (u.schedule.mode u.ready).upd 1 = .mb 0 (-16) := by
  rw [ready,u.mode]
  rfl

theorem contact {i r n p} (hit : (n,p) ∈ (u.chart j).marks r i) :
    let t := u.block.thread j r i
    n < (runs t).length ∧ ∃ g z, d.body[((u.tape t).st n).pc]? = some (g,z) ∧
      g.eval ((ℓ.prog d).env t) ((u.tape t).st n) = some true ∧
      requestSources u.ready u.empty (g,z) p := by
  intro t
  have mem : (n,p) ∈ u.report.marks t := (List.mem_filter.mp hit).1
  have lt := (Report.mem.mp mem).1
  rw [u.selectedRun.2.2.1] at lt
  rw [u.selectedRun.2.2.2.2.2.1] at mem
  obtain ⟨g,z,line,good,src⟩ := contact_source mem
  rw [u.origins] at src
  exact ⟨lt,g,z,line,good,src⟩

end Channel

end Lachesis.Flow.Barriers.Mailbox

/-!
## The issue, response write and completion of one request

Index by the phase at its signal. Require unit coverage at every
issued operation, including on the restriction in a stall.
-/

namespace Lachesis.Flow.Barriers.Mailbox.Channel

open Exec.Protocol Prog Front

variable {E : Type} {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

section

variable (u : Channel ℓ d runs G)
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {j : Fin ℓ.nctas} {m n r : Nat} {i w a : E}

structure Actual : Prop where
  part : Exec.Protocol.Prefix (ℓ.prog d) runs G
  units : (ℓ.prog d).Units runs u.name
  admitted : G.Admitted
  rules : ∀ j, (u.plan j).Rules G

noncomputable def index (t : Fin ℓ.nctas × Fin ℓ.nthreads)
    (q : (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat) : Nat := by
  classical
  exact if h : ∃ e, u.name e = .unit t q.2 0 1 then (G.rv h.choose).phase else 0

/-- The one instruction at a seat. Its mark and position are used in
the inter-request argument. -/
structure Issue (j : Fin ℓ.nctas) (m : Nat) (i : E) where
  t : Fin ℓ.nctas × Fin ℓ.nthreads
  n : Nat
  a : E
  w : E
  r : Nat
  cta : t.1 = j
  event : G.ev i = .own t (t,n) 0 (.issue (.tryCancel r))
  send : (u.plan j).arr u.ready m 1 a
  signal : G.issueOf a = some i
  write : G.ev w = .unit i ⟨u.bytes j,.write .weak r⟩
  unique : ∀ y, G.issueOf y = some i → G.WriteOnly y → y = w
  atW : u.name w = .unit t n 0 0
  number : u.index t (t,n) = m
  place : (u.chart j).Contribution u.kernel.crew (u.code j) (u.script j) u.ready 1 m t n
  line : ∃ x mb, d.body[((u.tape t).st n).pc]? = some (none,.tryCancel x mb true)

variable {u}

theorem Issue.thread (A : u.Issue j m i) :
    A.t = (u.chart j).thread u.sender ((u.chart j).winner u.sender) :=
  A.place.owner (u.indexed j) u.cycle (by rw [u.mode]; exact u.elected)

theorem Issue.previous (A : u.Issue j m i) (B : (ℓ.prog d).ExecutesUpTo runs G)
    (pos : 0 < m) : (∃ q, (u.plan j).wait u.ready m q ∧ G.po q i) ∧
      ∃ q, (u.plan j).wait u.empty m q ∧ G.po q i :=
  A.place.receives (u.reads j) (u.indexed j) u.cycle B A.event pos

variable (H : u.Actual)
include H

theorem Actual.number (arr : (u.plan j).arr u.ready m 1 a)
    (an : u.name a = .unit t n 0 1) : u.index t (t,n) = m := by
  unfold index
  split
  · rename_i ex
    rw [u.inj (ex.choose_spec.trans an.symm)]
    exact ((H.rules j).good H.admitted a).arr arr |>.phase
  rename_i absent
  exact (absent ⟨a,an⟩).elim

theorem Actual.placed {k o} (ev : G.ev i = .own t (t,n) k o)
    {v} (recAt : (runs t)[n]? = some ⟨[[.issue (.tryCancel r)]],
      [[⟨u.bytes t.1,.write .weak r⟩,.signal (LocalWord.fp u.region t.1 u.ready) (.mb 0 (-16)) v]]⟩)
    (line : ∃ x mb, d.body[((u.tape t).st n).pc]? = some (none,.tryCancel x mb true)) :
    Nonempty (u.Issue t.1 (u.index t (t,n)) i) := by
  obtain ⟨name,rfl,rfl⟩ := request_name u.named recAt ev
  obtain ⟨w,a,wn,an,write,sig,only⟩ := request_pair u.inj H.units u.named recAt name
  let l := Loc.byte u.region (some (t.1,none)) u.box.full
  have byte : l ∈ LocalWord.fp u.region t.1 u.ready := by simp [ready,LocalWord.fp,l,u.aligned]
  have hit : G.In a l := by simp only [Exec.In,Exec.fp,sig]; exact byte
  obtain ⟨m,k,arr⟩ := u.located.places (j := t.1) (w := u.ready) (a := a) (u := .mb 0 (-16))
    (by rw [Exec.upd?,Exec.acc?,sig]; rfl) trivial u.keptFull hit byte
  have bound := (H.rules t.1).bounds arr
  rw [u.slots] at bound
  have seat : k = 1 := by
    by_contra ne
    have zero : k = 0 := by omega
    subst k
    obtain ⟨_,_,_,_,bad,_⟩ := (H.rules t.1).update arr
    change G.acc? a = some ⟨_,.rmw _ ((u.schedule.mode (.mb u.box.full)).upd 0) _ _⟩ at bad
    rw [u.mode,Exec.acc?,sig] at bad
    cases bad
  subst k
  have num := H.number arr an
  rw [num]
  obtain ⟨z,s,j,hw,hm,cov,here,src⟩ := Chart.sending_at (u.reads t.1) (u.indexed t.1) arr
  have iss : G.issueOf a = some i := by rw [Exec.issueOf,sig]
  obtain ⟨rfl,rfl⟩ := src.unique ⟨i,_,_,ev,.inr iss⟩
  exact ⟨⟨_,_,_,_,_,rfl,ev,arr,iss,write,only,wn,num,⟨z,hw,hm,cov,here⟩,line⟩⟩

end

/-! ## Each request corresponds to exactly one completion seat, and conversely -/

section

variable {u : Channel ℓ d runs G} {j : Fin ℓ.nctas} {m n r : Nat} {i a : E} (H : u.Actual)
include H

theorem Actual.home (t : Fin ℓ.nctas × Fin ℓ.nthreads) :
    G.clu (G.cta t) = t.1.val := by
  obtain ⟨_,_,_,_,_,cta,clu,_⟩ := H.part.events
  rw [clu,cta]
  simp [KLaunch.prog,KLaunch.clusters,u.block.single,Clusters.clu]

theorem Actual.request (h : G.Request u.index j.val m i) : Nonempty (u.Issue j m i) := by
  obtain ⟨t,q,k,r,ev,cta,rfl⟩ := h
  obtain ⟨n,b,rfl,_,event⟩ := own_name u.named ev
  obtain rfl := Fin.ext ((H.home t).symm.trans cta)
  obtain ⟨addr,mb,line⟩ := asking_at (x := u.tape t) u.tests event
  obtain ⟨_,_,recAt⟩ := Mailbox.issue u.block (u.scans t) (H.part.events.own_lt ev) line
  exact H.placed ev recAt ⟨_,_,line⟩

theorem Actual.signal (arr : (u.plan j).arr u.ready m 1 a) :
    ∃ i, G.issueOf a = some i ∧ G.Request u.index j.val m i := by
  obtain ⟨x,t,n,_,_,_,atX,src⟩ := Chart.sending_at (u.reads j) (u.indexed j) arr
  obtain ⟨l,k,_,_,rfl,mark⟩ := atX.place
  let t := u.block.thread j x.role l
  have cta : t.1 = j := rfl
  rw [u.finalUpdate] at mark
  obtain ⟨lt,g,z,line,_,checked⟩ := u.contact j (List.mem_of_getElem? mark)
  obtain ⟨rfl,b,mb,rfl⟩ := requestSources.issue checked
  obtain ⟨op,_,recAt⟩ := Mailbox.issue u.block (u.scans t) lt line
  obtain ⟨i,k,o,ev,relation⟩ := src
  obtain ⟨name,rfl,rfl⟩ := request_name u.named recAt ev
  have read := ((H.rules j).update arr).modifies (Mode.upd_obj ..) |>.reads
  have id : G.issueOf a = some i := relation.resolve_left (by
    rintro rfl
    simp [Exec.Reads,Exec.acc?,ev] at read)
  refine ⟨i,id,t,(t,n),0,op,ev,H.home t,?_⟩
  cases h : G.ev a with
  | unit b z =>
    have eq : b = i := by simpa [Exec.issueOf,h] using id
    subst b
    rcases request_units u.named recAt name h with ⟨_,rfl⟩ | ⟨pos,_⟩
    · simp [Exec.Reads,Exec.acc?,h,Op.reads] at read
    exact H.number arr pos
  | _ => simp [Exec.issueOf,h] at id

theorem Actual.previous (A : u.Issue j (m+1) i) :
    ∃ b, Nonempty (u.Issue j m b) := by
  obtain ⟨⟨q,ret,_⟩,_⟩ := A.previous H.part.events (Nat.succ_pos m)
  have seat : 1 < ((u.plan j).mode u.ready).slots := by rw [u.slots]; decide
  obtain ⟨a,arr,_⟩ := ((H.rules j).good H.admitted q).wait ret |>.reached m (by omega) 1 seat
  obtain ⟨b,_,ask⟩ := H.signal arr
  exact ⟨b,H.request ask⟩

end

end Lachesis.Flow.Barriers.Mailbox.Channel

/-!
## Which events can touch the response area?

The exclusion premise concerns only the physical addresses reached by
other operations. It asks for no phase number, reads-from, agreement,
access ordering or scheduling property.
-/

namespace Lachesis.Flow.Barriers.Mailbox

open Exec.Protocol Prog Front

variable {E : Type} {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

/-- Origin only. No claim about the value or generation of the access. -/
inductive User (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) (j : Fin ℓ.nctas) (y : E) : Prop where
  | response {i t q k r} : t.1 = j → G.ev i = .own t q k (.issue (.tryCancel r)) →
      G.issueOf y = some i → G.WriteOnly y → User G tape j y
  | vector {t n k op a b src} : t.1 = j → G.ev y = .own t (t,n) k op →
      d.body[((tape t).st n).pc]? = some (none,.ld .weak (.sp .shared) 8 [a,b] src) → User G tape j y

def Separate (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) (region : String) (offset : Nat) :=
  ∀ (j : Fin ℓ.nctas) l, l ∈ span region j offset 16 →
    ∀ {y}, ¬G.IsInit y → G.IsMemOp y → G.In y l → User G tape j y

namespace Channel

variable {j : Fin ℓ.nctas} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {b n : Nat} {y : E}
  (u : Channel ℓ d runs G)

/-- Choose one actual immediately preceding acquire in the plan.
The interposed-wait argument works for any such choice. -/
def nextRead (t : Fin ℓ.nctas × Fin ℓ.nthreads) (n m : Nat) :=
  ∃ q op, (u.plan t.1).wait u.ready m q ∧ G.ev q = .own t (t,n-1) 1 op

noncomputable def age (y : E) : Nat := by
  classical
  exact match u.name y with
    | .unit t n .. => u.index t (t,n)
    | .own t n .. => if h : ∃ m, u.nextRead t n m then h.choose - 1 else 0
    | .init _ => 0

variable {u}

theorem Issue.written {i m} (A : u.Issue j m i) :
    User G u.tape j A.w ∧ G.Writes A.w ∧ u.age A.w = m := by
  have wo : G.WriteOnly A.w := by
    simp [Exec.WriteOnly,Exec.Writes,Exec.Reads,Exec.acc?,A.write,Op.writes,Op.reads]
  exact ⟨.response A.cta A.event (by rw [Exec.issueOf,A.write]) wo,wo.1,by
    simp [age,A.atW,A.number]⟩

variable (H : u.Actual)
include H

theorem Actual.vector {k op a b src}
    (ev : G.ev y = .own t (t,n) k op)
    (line : d.body[((u.tape t).st n).pc]? = some (none,.ld .weak (.sp .shared) 8 [a,b] src)) :
    ∃ fp z, op = .acc ⟨fp,.read .weak .ret z⟩ ∧ fp ⊆ u.bytes t.1 := by
  obtain ⟨_,_,_,_,_,_,atR,_⟩ := Mailbox.load u.block (u.scans t) (H.part.events.own_lt ev) line rfl
  obtain ⟨i,p,eq,_,own⟩ := own_name u.named ev
  obtain rfl := (Prod.mk.inj eq).2
  simp only [ownAt,atR,Option.bind_some] at own
  cases k with
  | succ k => simp at own
  | zero =>
    rw [bytes,Mailbox.split]
    rcases p with _|_|p
    · cases own
      exact ⟨_,_,rfl,List.subset_append_left ..⟩
    · cases own
      exact ⟨_,_,rfl,List.subset_append_right ..⟩
    simp at own

theorem Actual.writer (mem : User G u.tape j y) (wr : G.Writes y) :
    ∃ i, ∃ A : u.Issue j (u.age y) i, A.w = y := by
  cases mem with
  | @response i t q k r cta ev byI wo =>
    have req : G.Request u.index j.val (u.index t q) i :=
      ⟨_,_,_,_,ev,(H.home t).trans (congrArg Fin.val cta),rfl⟩
    obtain ⟨A⟩ := H.request req
    obtain rfl := A.unique y byI wo
    exact ⟨i,by rw [A.written.2.2]; exact ⟨A,rfl⟩⟩
  | vector _ ev line =>
    obtain ⟨_,_,rfl,_⟩ := H.vector ev line
    simp [Exec.Writes,Exec.acc?,ev,Op.writes] at wr

theorem Actual.byte {l} (hl : l ∈ u.bytes j) :
    G.space l = .shared ∧ G.home l = j.val := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨_,_,_,_,_,_,_,sp,hm,_⟩ := H.part.events
  rw [sp,hm]
  exact ⟨rfl,rfl⟩

theorem Actual.data (mem : User G u.tape j y) :
    G.ctaOf y = j.val ∧ G.originCta y = j.val ∧ G.Data y ∧ G.IsMemOp y ∧ (G.Reads y → ¬G.Writes y) := by
  cases mem with
  | response cta ev src wo =>
    obtain ⟨i,A,eq⟩ := H.writer (.response cta ev src wo) wo.1
    rw [← eq] at wo ⊢
    have home := (H.part.events.own_cta A.event).trans (congrArg Fin.val A.cta)
    have onCTA : G.ctaOf A.w = j.val := by
      obtain ⟨_,_,_,_,_,ct,_⟩ := H.part.events
      simp only [Exec.ctaOf,Exec.thOf,A.write,A.event]
      cases h : (u.bytes j).find? (G.space · = .shared) with
      | none => rw [ct]; exact congrArg Fin.val A.cta
      | some l => exact (H.byte (List.mem_of_find?_eq_some h)).2
    exact ⟨onCTA,by rw [Exec.originCta,A.write]; exact home,.unit_write A.write,.inr wo.1,
      fun rd => (wo.2 rd).elim⟩
  | vector cta ev line =>
    obtain ⟨_,_,rfl,_⟩ := H.vector ev line
    have home := (H.part.events.own_cta ev).trans (congrArg Fin.val cta)
    exact ⟨home,by rw [Exec.originCta,ev]; exact home,.read ev,
      .inl (by simp [Exec.Reads,Exec.acc?,ev,Op.reads]),
      by simp [Exec.Writes,Exec.acc?,ev,Op.writes]⟩

end Channel

end Lachesis.Flow.Barriers.Mailbox
