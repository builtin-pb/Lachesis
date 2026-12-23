import Proofs.Kit.Barriers.Dispatch.Channel
import Proofs.Kit.Barriers.Dispatch.Halves

/-! # Locate the actual acquire of each of the two ordinary reads -/

namespace Lachesis.Flow.Barriers.Mailbox.Channel

open Exec.Protocol Prog Front

variable {E : Type} {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

/-- A channel's user reads no map. -/
theorem user_proxy {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {j : Fin ℓ.nctas} {y : E}
    (ty : User G tape j y) : G.proxy y ≠ .tensormap := by
  cases ty with
  | response _ _ _ wo => exact wo.1.proxy_ne
  | vector _ ev _ => simp [Exec.proxy,ev]

section

variable {u : Channel ℓ d runs G} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {y : E} {k n a b : Nat} {op : Ev Loc} {src : Src Nat}
  (H : u.Actual)
  (ev : G.ev y = .own t (t,n) k op)
  (line : d.body[((u.tape t).st n).pc]? = some (none,.ld .weak (.sp .shared) 8 [a,b] src))

include H ev line

theorem Actual.before :
    ∃ q m o, n = m+1 ∧ G.ev q = .own t (t,m) 1 o ∧
      (u.plan t.1).wait u.ready (u.age y+1) q ∧ G.po q y := by
  obtain ⟨q,m,v,⟨n',wait⟩,_,event,rfl⟩ := u.selectedRun.handoff H.part
    u.named (u.scans t) u.keptFull u.aligned line ev
  have yes : ∃ l, u.nextRead t (m+1) l := ⟨n',q,v,wait,event⟩
  obtain ⟨n,k,eq,name,_⟩ := own_name u.named ev
  have num := (Prod.mk.inj eq).2
  subst n
  unfold age
  rw [name]
  simp only [dite_eq_left yes]
  obtain ⟨z,o,ret,atZ⟩ := yes.choose_spec
  change G.ev z = .own t (t,m) 1 o at atZ
  have pos := (Chart.receipt (u.reads t.1) (u.indexed t.1) u.cycle u.returns ret atZ).1
  rw [Nat.sub_add_cancel pos]
  exact ⟨z,m,o,rfl,atZ,ret,H.part.events.order atZ ev (.inl (by omega))⟩

end

/-- A response is in the asynchronous proxy: its bytes are shared. -/
theorem Actual.async {u : Channel ℓ d runs G} (H : u.Actual) {j : Fin ℓ.nctas} {m : Nat} {i : E} (A : u.Issue j m i) :
    G.proxy A.w = .async :=
  Exec.proxy_async A.write rfl (by rw [Exec.asyncOp,A.event]) rfl fun _ hl => by rw [(H.byte hl).1]; decide

/-- A lane's `fence.proxy.async.shared::cta` is a proxy fence of every response in its CTA's slot. -/
theorem Actual.fence {u : Channel ℓ d runs G} (H : u.Actual) {t : Fin ℓ.nctas × Fin ℓ.nthreads} {f x : E} {m}
    (atF : G.ev f = .own t (t,m) 0 (.fence (.proxy (.sp .shared)))) (hx : User G u.tape t.1 x) :
    G.proxy x = .generic ∨ G.ProxyFence f f x := by
  have uses := hx
  cases hx with
  | vector _ ev _ => exact .inl (by rw [Exec.proxy,ev])
  | response _ _ _ wo =>
    obtain ⟨i,A,eq⟩ := H.writer uses wo.1
    have same := H.part.events.own_cta atF
    refine .inr (.shared atF (eq ▸ H.async A) ((H.data uses).1.trans same.symm) fun l hl => ?_)
    rw [← eq,Exec.In,Exec.fp,A.write] at hl
    rw [same]; exact H.byte hl

/-! ## A release is a thread arrival after a covering proxy fence -/

section

variable {u : Channel ℓ d runs G} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {y : E} {k n a b : Nat} {op : Ev Loc} {src : Src Nat}

private theorem own_release {i p r l update}
    (mark : (p,.post u.empty update) ∈ (u.chart t.1).marks r l)
    (eq : (u.chart t.1).thread r l = t) (source : Chart.Source G t p i) :
    ∃ g sem sp d0 addr c tx, d.body[((u.tape t).st p).pc]? = some (g,.arrive sem sp d0 addr c tx) ∧
      p < (runs t).length ∧ ∃ k o, G.ev i = .own t (t,p) k o := by
  have contact := u.contact _ mark
  change u.block.thread t.1 r l = t at eq
  dsimp only at contact
  rw [eq] at contact
  obtain ⟨lt,g,z,line,yes,kind⟩ := contact
  obtain ⟨sem,sp,d0,addr,c,tx,rfl⟩ := requestSources.release kind
  refine ⟨_,_,_,_,_,_,_,line,lt,?_⟩
  obtain ⟨q,k,o,ev,rfl|unit⟩ := source
  · exact ⟨_,_,ev⟩
  exfalso
  have none : ((runs t)[p]).unit = [] := by
    obtain ⟨⟨v,m⟩,step⟩ := took line yes ((u.tape t).fault_free lt)
      ((u.tape t).step (List.getElem?_eq_getElem lt))
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,recAt,_⟩ := step
    rw [← recAt]
  cases hi : G.ev i with
  | unit b op =>
    obtain rfl : b = q := by simpa [Exec.issueOf,hi] using unit
    obtain ⟨_,_,_,_,_,_,_,row,access,issue,_⟩ := unit_name u.named hi
    obtain ⟨_,_,eqN,nm,_⟩ := own_name u.named ev
    cases eqN
    cases nm.symm.trans issue
    rw [List.getElem?_eq_getElem lt] at row
    cases row
    simp [none] at access
  | _ => simp [Exec.issueOf,hi] at unit

variable (H : u.Actual)
include H

theorem Actual.consume (ev : G.ev y = .own t (t,n) k op)
    (line : d.body[((u.tape t).st n).pc]? = some (none,.ld .weak (.sp .shared) 8 [a,b] src)) :
    (∃ q, (u.plan t.1).wait u.ready (u.age y+1) q ∧ G.po q y) ∧
    ∃ j, j < ((u.plan t.1).mode u.empty).slots ∧
      ∀ z, (u.plan t.1).arr u.empty (u.age y) j z → ∃ f, G.tcgen05 f = false ∧
        G.Surfaces y f ∧ (∀ {x}, User G u.tape t.1 x → G.proxy x = .generic ∨ G.ProxyFence f f x) ∧
        G.po y f ∧ G.po f z := by
  obtain ⟨q,m,o,eq,atQ,wait,po⟩ := H.before ev line
  obtain ⟨_,j,hj,release⟩ := Chart.receipt (u.reads t.1) (u.indexed t.1) u.cycle u.returns wait atQ
  refine ⟨⟨q,wait,po⟩,j,hj,?_⟩
  intro z arr
  obtain ⟨p,_,lt,⟨_,_,th,post⟩,loc⟩ := release z arr
  obtain ⟨_,_,_,_,_,_,_,turn,bound,_,_,atZ⟩ := own_release post th loc
  have later : n < p := by
    have ne : n ≠ p := by rintro rfl; cases line.symm.trans turn
    omega
  obtain ⟨l,le,small,recAt⟩ := Mailbox.after (u.scans t) line turn later bound
  have fence : ownAt runs t l 0 0 = some (.fence (.proxy (.sp .shared))) := by rw [ownAt,recAt]; rfl
  have op := ((H.rules t.1).update arr).modifies (Mode.upd_obj ..)
  obtain ⟨f,atF⟩ := H.part.earlier atZ op.obj op.reads (.inl small) fence
  exact ⟨f,by rw [Exec.tcgen05,atF],.inl (by rw [Exec.proxy,ev]),H.fence atF,H.part.events.order ev atF (.inl le),H.part.events.order atF atZ (.inl small)⟩

end

/-! ## The response area satisfies the ordinary per-byte exchange theorem -/

section

variable {u : Channel ℓ d runs G} {j : Fin ℓ.nctas} {l : Loc} {a : E}
  (H : u.Actual)
include H

theorem Actual.bulk (hl : l ∈ u.bytes j) :
    (u.plan j).Bulk G u.ready u.empty 1 l (User G u.tape j) u.age := by
  refine ⟨by rw [u.slots]; decide,fun hx hy => (H.data hx).1.trans (H.data hy).1.symm,?_,?_,?_,?_⟩
  · intro x y tx ty _ _ wx wy eq
    obtain ⟨i,A,ax⟩ := H.writer tx wx
    obtain ⟨b,B,by'⟩ := H.writer ty wy
    have other := B.send
    rw (occs := .pos [1]) [← eq] at other
    have seat := (H.rules j).unique A.send other
    have iss : i = b := Option.some.inj (A.signal.symm.trans
      ((congrArg G.issueOf seat).trans B.signal))
    subst b
    have wo : G.WriteOnly B.w := by
      simp [Exec.WriteOnly,Exec.Reads,Exec.Writes,Exec.acc?,B.write,Op.reads,Op.writes]
    exact ax.symm.trans ((A.unique _ (by rw [Exec.issueOf,B.write]) wo).symm.trans by')
  · intro m a sent
    obtain ⟨i,_,req⟩ := H.signal sent
    obtain ⟨A⟩ := H.request req
    exact ⟨A.w,A.written.1,by rw [Exec.In,Exec.fp,A.write]; exact hl,A.written.2⟩
  · intro x tx _ wx
    obtain ⟨i,A,eq⟩ := H.writer tx wx
    refine ⟨i,?_,?_,?_,fun a h => ?_,A.previous H.part.events⟩
    · rw [← eq]
      exact ⟨Exec.obj_unit A.write,by rw [Exec.issueOf,A.write]⟩
    · rw [← eq]
      exact ⟨H.async A,i,by rw [Exec.issueOf,A.write],by rw [Exec.asyncOp,A.event]; rfl⟩
    · rw [Exec.tcgen05,A.event]; rfl
    rw [(H.rules j).unique h A.send]
    exact A.signal
  intro y ty _ rd
  cases ty with
  | response _ _ _ wo => exact (wo.2 rd).elim
  | vector eq ev line => subst j; exact H.consume ev line

theorem Actual.protected (only : Separate G u.tape u.region u.box.offset)
    (nc : ∀ e, ¬G.IsNc e) (hl : l ∈ u.bytes j) {done : Prop} : G.Protected l done := by
  have F := (H.bulk hl).exchange (H.rules j) H.admitted (fun h => (H.data h).2.2.2.2) user_proxy
  apply F.protect (H.rules j) H.admitted nc (only j l hl) (fun h => (H.data h).2.2.2.1)
    _ (fun h => (H.data h).2.2.1) (fun h _ => (H.data h).2.1.trans (H.byte hl).2.symm)
  · intro e mem wr
    obtain ⟨i,A,eq⟩ := H.writer mem wr
    rw [← eq]
    exact ⟨A.r,by rw [Exec.wv,Exec.acc?,A.write]⟩
  intro w e _ _ init inside
  obtain ⟨b,v,atW⟩ := init
  have eq : l = b := by simpa [Exec.In,Exec.fp,atW] using inside
  subst b
  obtain ⟨z,ev⟩ := H.part.initial l
  cases H.part.events.init_unique atW ev
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  rw [Exec.wv,ev]
  rfl

end

end Lachesis.Flow.Barriers.Mailbox.Channel

/-! ## A completed pair on the tape, identified by a reader's own count -/

namespace Lachesis.Flow.Barriers.Mailbox

open Exec.Protocol Prog Front

def turn {e : Env Nat Loc} {rs} (x : Tape e rs) (inp : Inputs) (w : LocalWord) (n : Nat) :=
  tally w n (contacts x inp 0 (untilLive x rs.length)) - 1

/-- A lane reads the two halves of the reply for its most recent acquire.
The caller sets the range of indices for which the replies are known. -/
def ReplyAt {e : Env Nat Loc} {rs} (x : Tape e rs) (inp : Inputs) (w : LocalWord)
    (pay : Nat → Nat) (i : Nat) : Prop :=
  ∀ {l h a}, e.code[(x.st i).pc]? = some (none,.ld .weak (.sp .shared) 8 [l,h] a) →
    let r := pay (turn x inp w i)
    x.st (i+1) = (((x.st i).set l (bits r 0 64)).set h (bits r 64 64)).adv

def Present {ℓ : KLaunch} {E : Type}
    (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (t : Fin ℓ.nctas × Fin ℓ.nthreads) (n : Nat) :=
  ∀ k o, ownAt runs t n 0 k = some o → ∃ y, G.ev y = .own t (t,n) 0 o

namespace Channel

variable {E : Type} {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {u : Channel ℓ d runs G} {j : Fin ℓ.nctas} {m : Nat} {i : E}
  (H : u.Actual)
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {n l h : Nat} {src : Src Nat}

def count (u : Channel ℓ d runs G) (t : Fin ℓ.nctas × Fin ℓ.nthreads) (n : Nat) :=
  turn (u.tape t) (u.kernel.crew.memberAt (ℓ := ℓ) u.win t).inp u.ready n

include H

theorem Actual.ordinal {y o k}
    (ev : G.ev y = .own t (t,n) k o)
    (line : d.body[((u.tape t).st n).pc]? = some (none,.ld .weak (.sp .shared) 8 [l,h] src)) :
    u.age y = u.count t n := by
  obtain ⟨q,p,o,eq,atQ,ret,_⟩ := H.before ev line
  obtain ⟨r,b,th,matchAge⟩ := Chart.ordinal (u.reads t.1) (u.indexed t.1) u.cycle ret atQ
  have marks : (u.chart t.1).marks r b = (u.report.marks t).filter (selected u.kept ∘ Prod.snd) :=
    congrArg (fun z => (u.report.marks z).filter (selected u.kept ∘ Prod.snd)) th.symm
  rw [marks] at matchAge
  rw [count,turn,←u.selectedRun.2.2.2.2.2.1 t,eq]
  rw [← Nat.add_sub_cancel (u.age y) 1, matchAge]
  apply congrArg (· - 1)
  unfold tally
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  rintro ⟨j,action⟩ _
  cases action <;> simp [waitsOn]
  simp [ready,selected]
  rintro _ rfl
  exact u.keptFull

omit H in
theorem pair (cta : t.1 = j) (lt : n < (runs t).length)
    (line : d.body[((u.tape t).st n).pc]? = some (none,.ld .weak (.sp .shared) 8 [l,h] src))
    (done : Present runs G t n)
    (correct : ∀ {y o}, G.ev y = .own t (t,n) 0 o → u.age y = m) :
    ∃ a b lo hi, (u.tape t).st (n+1) = ((((u.tape t).st n).set l lo).set h hi).adv ∧
      u.bytes j = G.fp a ++ G.fp b ∧
      (∀ y ∈ [a,b], User G u.tape j y ∧ G.Reads y ∧ ¬G.IsInit y ∧ (G.fp y).length = 8 ∧ u.age y = m) ∧
      Loaded 8 (G.rv a) lo ∧ Loaded 8 (G.rv b) hi := by
  obtain ⟨a,b,lo,hi,step,fp,reads,ll,lh⟩ := Mailbox.pair_reads (G := G) u.block (u.scans t) lt line done
  refine ⟨a,b,lo,hi,step,?_,?_,ll,lh⟩
  · rw [bytes,← cta]; exact fp
  intro y hy
  obtain ⟨rd,ni,len,_,_,ev⟩ := reads y hy
  exact ⟨.vector cta ev line,rd,ni,len,correct ev⟩

end Channel

end Lachesis.Flow.Barriers.Mailbox

/-!
## Relate the successful read on a repeat path to its predecessor

The query that took the loop edge is found by the local path check.
Both of its reads have an immediately preceding wait. Its position
places each read at the preceding issue, even if the physical counter
has already advanced by the time of a wait.
-/

namespace Lachesis.Flow.Barriers.Mailbox.Channel

open Exec.Protocol Prog Front

variable {E : Type} {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

section

variable {u : Channel ℓ d runs G} {j : Fin ℓ.nctas} {m : Nat} {i : E}
  (H : u.Actual)
include H

theorem Actual.successor (B : u.Issue j (m+1) i) :
    ∃ a b lo hi, u.bytes j = G.fp a ++ G.fp b ∧
      (∀ y ∈ [a,b], User G u.tape j y ∧ G.Reads y ∧ ¬G.IsInit y ∧
        (G.fp y).length = 8 ∧ u.age y = m) ∧
      Loaded 8 (G.rv a) lo ∧ Loaded 8 (G.rv b) hi ∧
      ((AluOp.pack 64).apply [lo,hi]).testBit clcSuccess := by
  obtain ⟨_,⟨A⟩⟩ := H.previous B
  have same := A.thread.trans B.thread.symm
  have pa := A.place
  obtain ⟨_,_,first⟩ := A.line
  obtain ⟨_,_,last⟩ := B.line
  rw [same] at pa first
  have lt := Chart.Contribution.before (u.reads j) (u.indexed j) u.cycle pa B.place (Nat.lt_succ_self _)
  have len := H.part.events.own_lt B.event
  obtain ⟨n,l,h,src,lower,upper,line⟩ := Mailbox.read_after (x := u.tape B.t) u.tests first last rfl lt len
  have issued : (∃ x, G.issueOf x = some i) ∧ ¬G.Writes i :=
    ⟨⟨_,B.signal⟩,by simp [Exec.Writes,Exec.acc?,B.event]⟩
  have done : Present runs G B.t n :=
    fun _ _ hit => H.part.prior B.event (.inr issued) (.inl upper) hit
  have correct : ∀ {y op}, G.ev y = .own B.t (B.t,n) 0 op → u.age y = m := by
    intro y op ev
    obtain ⟨q,p,o,eq,atQ,ret,_⟩ := H.before ev line
    have ne : A.n ≠ p := by
      rintro rfl
      obtain ⟨_,_,row⟩ := Mailbox.issue u.block (u.scans B.t) (lt_trans lt len) first
      exact Nat.one_ne_zero (request_name u.named row atQ).2.1
    rw [B.cta] at ret
    exact Nat.succ.inj ((Chart.Contribution.after (u.reads j) (u.indexed j) u.cycle
      pa ret atQ (by omega)).2 B.place (by omega))
  obtain ⟨a,b,lo,hi,step,eq,read,ld,hd⟩ := pair (u := u) B.cta (lt_trans upper len) line done correct
  exact ⟨a,b,lo,hi,eq,read,ld,hd,Mailbox.tested (x := u.tape B.t) u.tests line step last rfl upper len⟩

end

/-!
## Consequences of an actual selected stream

Neither the guard on a retry nor a promise of success is a client
premise. The only non-protocol hypotheses are separation, coherent
reads, and membership in the schedule relation of the model.
-/

section

variable {u : Channel ℓ d runs G}
  (H : u.Actual) (only : Separate G u.tape u.region u.box.offset)
  (nc : ∀ y, ¬G.IsNc y) (hs : (ℓ.prog d).Scheduled runs)
include H only

theorem Actual.replies (j : Fin ℓ.nctas) :
    ℓ.Replies G u.index j.val (u.plan j) u.ready u.empty 1 (u.bytes j) (User G u.tape j) u.age := by
  refine ⟨H.rules j,by rw [u.slots]; decide,?_,?_,fun h => (H.data h).2.2.2.2,?_,?_,H.signal,?_⟩
  · intro l hl
    exact ⟨by rw [(H.byte hl).1]; rfl,H.bulk hl,only j l hl⟩
  · intro y ty
    obtain ⟨_,_,_,_,_,_,clu,_⟩ := H.part.events
    rw [Exec.cluOf,(H.data ty).1,clu]
    simp [KLaunch.prog,KLaunch.clusters,u.block.single,Clusters.clu]
  · exact user_proxy
  · intro m i req
    obtain ⟨A⟩ := H.request req
    exact ⟨_,_,_,_,_,A.event,A.send,A.signal,A.write,A.written.1,A.written.2.2,A.unique⟩
  intro m i req
  obtain ⟨B⟩ := H.request req
  obtain ⟨⟨q,ret,po⟩,_⟩ := B.previous H.part.events (Nat.succ_pos _)
  exact ⟨q,ret,po,H.successor B⟩

include nc hs

theorem Actual.no_retry : ¬G.RetryCancel := by
  apply KLaunch.Replies.no_retry (W := LocalWord) H.admitted nc hs H.part.events u.index
  intro c m i req
  obtain ⟨t,_,_,_,_,cta,_⟩ := req
  rw [H.home] at cta
  subst c
  exact ⟨_,_,_,_,_,_,_,H.replies only t.1⟩

theorem Actual.bound {j : Fin ℓ.nctas} {m i} (req : G.Request u.index j.val m i) : m ≤ ℓ.nctas := by
  have all (r c : Nat) (yes : (ℓ.prog d).answer r = some (some c)) : c ∈ Finset.range ℓ.nctas := by
    obtain ⟨coord,rfl⟩ := answer_inside (K := ℓ.clusters) yes
    exact Finset.mem_range.mpr coord.linear.1
  simpa using ((H.replies only j).serial H.admitted nc hs H.part.events).bound
    H.admitted hs H.part.events all req

end

end Lachesis.Flow.Barriers.Mailbox.Channel
