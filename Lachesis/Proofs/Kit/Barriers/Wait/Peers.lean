import Proofs.Kit.Barriers.Trace.Report
import Proofs.Kit.Barriers.Trace.Last

/-!
# Posts in a stall restriction

Use the same event names before and after restricting to the events
done. The model completes all the units issued before the stall.
At a named barrier the last mark and a post share a record.
-/

namespace Lachesis.Flow.Barriers.Report

open Exec.Protocol Prog

variable {Q Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {D : E → Prop} {H : Exec (ids Th Cta Clu L) {e // D e}}
  {f : Report Th L} {name : E → Name Th L} {use : Th → List (Nat × Pulse)}
  {th : Nat → Nat → Th} {win : Nat → Nat} {c : Crew Q} {code : EventList}
  {r i n m j : Nat} {t : Th} {w : LocalWord} {u : Upd} {b : E}
  (he : P.Executes runs G) (hang : G.HangAt D) (hp : G.RestrictsTo D H)
  (inj : Function.Injective name)
  (hc : ∀ x, (P.evAt runs x).isSome → ∃ a, name a = x)
  (hn : ∀ a, P.evAt runs (name a) = some ((G.ev a).mapE name))
  (hf : f.Valid runs (name ∘ Subtype.val) H)

include hp hn in

theorem restriction (a : {e // D e}) :
    P.evAt runs ((name ∘ Subtype.val) a) = some ((H.ev a).mapE (name ∘ Subtype.val)) := by
  rw [Function.comp_apply,hn,← hp.1 a,Event.mapE_mapE]

include he hp inj hn hf in
theorem named_stall (before : ∀ a, G.po a b → D a) (hm : (n,.wait w none) ∈ f.marks t)
    (hit : let v := f.read t n
           G.ev b = .own t (t,n) v.stage (.acc ⟨v.fp,v.access⟩)) :
    ∃ a, (f.chart (E := {e // D e}) use (name ∘ Subtype.val) th win).post t n = some a ∧
      (f.read t n).test = .past (H.rv a).phase := by
  obtain ⟨a,post,eq,_⟩ := namedPost (use := use) (th := th) (win := win) hf
    (inj.comp Subtype.val_injective) (restriction hp hn) hm (fun _ lt rec => by
      obtain ⟨a,ha⟩ := he.own_event rec
      have done := before a (he.upTo.order ha hit (.inr ⟨rfl,lt⟩))
      exact ⟨⟨a,done⟩,hp.own_iff.mpr ha⟩)
  exact ⟨a,post,eq⟩

include hang inj hc hn hf

theorem done (hm : (n,.post w u) ∈ f.marks t)
    (prior : ∀ {a k o}, G.ev a = .own t (t,n) k o → D a) :
    ∃ a, (f.chart (E := {e // D e}) use (name ∘ Subtype.val) th win).post t n = some a := by
  obtain ⟨_,hr,post,rec⟩ := checked hf hm
  have send := rec.sends _ _ post
  have present : (P.evAt runs ((f.entry t n).name t n)).isSome := by
    generalize f.entry t n = z at send ⊢
    cases send with
    | own atOwn _ => simp [Entry.name,evAt,ownAt,hr,atOwn]
    | signal _ atUnit => simp only [Entry.name,evAt,hr,Option.bind_some,atUnit]; rfl
  obtain ⟨a,ha⟩ := hc _ present
  obtain ⟨_,⟨e,_,_,ev,h⟩,_⟩ := send.event hn hr ha
  have d : D a := h.elim (fun eq => eq.symm ▸ prior ev) (hang.2.2.1 a e (prior ev))
  exact ⟨⟨a,d⟩,(post_iff (inj.comp Subtype.val_injective)).mpr ha⟩

variable (within : ∀ t, use t ⊆ f.marks t)
include within

theorem exited (all : ∀ a, G.thOf a = some (th r i) → D a)
    (full : (use (th r i)).map Prod.snd = code.flatMap (c.portion win r i)) :
    (f.chart (E := {e // D e}) use (name ∘ Subtype.val) th win).Posted r i (code.flatMap (c.portion win r i)).length := by
  refine ⟨by rw [← full,List.length_map]; exact le_rfl,?_⟩
  intro _ _ _ _ _ mark
  exact done hang inj hc hn hf (within _ (List.mem_of_getElem? mark))
    (fun h => all _ (by simp [Exec.thOf,h]; rfl))

include he hp in
theorem preceding {tst : Option Bool} (before : ∀ a, G.po a b → D a)
    (obs : Observed (use (th r i)) (code.flatMap (c.portion win r i)))
    (mark : (use (th r i))[j]? = some (m,.wait w tst))
    (hit : let t := th r i; let v := f.read t m
           G.ev b = .own t (t,m) v.stage (.acc ⟨v.fp,v.access⟩)) :
    (f.chart (E := {e // D e}) use (name ∘ Subtype.val) th win).Posted r i j := by
  refine ⟨(List.getElem?_eq_some_iff.mp mark).1.le,?_⟩
  intro _ n v p lt send
  rcases obs.compare send mark lt with earlier | ⟨rfl,_,_,_,eq⟩
  · exact done hang inj hc hn hf (within _ (List.mem_of_getElem? send))
      (fun ha => before _ (he.upTo.order ha hit (.inl earlier)))
  cases eq
  obtain ⟨a,post,_⟩ := named_stall (use := use) (th := th) (win := win) he hp inj hn hf before
    (within _ (List.mem_of_getElem? mark)) hit
  exact ⟨_,post⟩

end Lachesis.Flow.Barriers.Report

/-!
## Phase waits at the stopping record

The record classification also works backwards. A parity or named
wait has a mark, mapped to a unique position on this lane. Even a
pending wait gives an earlier access in the admitted restriction.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog

variable {Q Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {D : E → Prop} {H : Exec (ids Th Cta Clu L) {e // D e}}
  {f : Report Th L} {name : E → Name Th L}
  {th : Nat → Nat → Th} {win : Nat → Nat} {c : Crew Q} {code : EventList}
  {r i n : Nat} {w : LocalWord} {t : Option Bool} {b : E}
  {T : List (Stamp LocalWord Nat)} {mode : LocalWord → Mode}
  {q : Stamp LocalWord Nat}

structure Chart.Stopped {U : Type} (a : Chart Th L U) (c : Crew Q) (code : EventList)
    (G : Exec (ids Th Cta Clu L) E) (T : List (Stamp LocalWord Nat))
    (b : E) (q : Stamp LocalWord Nat) (i n : Nat) (t : Option Bool) : Prop where
  mem : q ∈ T
  lane : i < c.size q.role
  act : q.action = .wait t
  mark : (a.marks q.role i)[c.pos a.winner code q i 0]? = some (n,.wait q.word t)
  hit : a.present G (a.thread q.role i) n b

namespace Report

variable (he : P.Executes runs G) (hang : G.HangAt D) (hp : G.RestrictsTo D H)
  (inj : Function.Injective name)
  (hn : ∀ a, P.evAt runs (name a) = some ((G.ev a).mapE name))
  (hf : f.Valid runs (name ∘ Subtype.val) H)

variable (R₀ : (f.chart (E := {e // D e}) f.marks (name ∘ Subtype.val) th win).Reads c code runs H)
  (I : c.Indexed win code mode T)

include hn hf R₀ I in
theorem stopped {k fp s cond y} (hr : r < c.roles) (hi : i < c.size r)
    (ev : G.ev b = .own (th r i) (th r i,n) k (.acc ⟨fp,.read s (.wait cond) y⟩))
    (test : phaseTest cond) (lt : n < f.limit (th r i)) :
    ∃ q : Stamp LocalWord Nat, ∃ t, q.role = r ∧ (f.chart (E := {e // D e}) f.marks (name ∘ Subtype.val) th win).Stopped c code G T b q i n t := by
  obtain ⟨j,u,eq,_,hit⟩ := Prog.own_name hn ev
  cases eq
  obtain ⟨l,hl,hx⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨hk,hfp,ha,w,t,hw⟩ := (hf.emits _ _ _ hl lt).waits hx test
  have mark : (n,.wait w t) ∈ f.marks (th r i) := mem.mpr ⟨lt,List.mem_filter.mpr ⟨hw,rfl⟩⟩
  obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp mark
  have obs := R₀.lane hr hi
  obtain ⟨q,hq,rfl,rfl,act,rfl⟩ := I.from_wait hr hi (obs.get hm)
  rw [hk,hfp,ha] at ev
  exact ⟨q,t,rfl,hq,hi,act,hm,ev⟩

variable (paused : (f.chart (E := {e // D e}) f.marks (name ∘ Subtype.val) th win).Stopped c code G T b q i n t) (hb : G.WaitsAt D b)

include he hp hf paused hb in
theorem probe (bit : Bool) (test : t = some bit) :
    ∃ a k sc u,
      H.ev a = .own (th q.role i) (th q.role i,n) k
        (.acc ⟨f.atWord (th q.role i) q.word,.read (.strong .relaxed sc) (.test (.parity bit)) u⟩) := by
  obtain ⟨_,hr,hm,rec⟩ := checked hf (List.mem_of_getElem? paused.mark)
  obtain ⟨_,k,j,sc,u,lt,hs⟩ := (rec.reads _ _ hm).ifBit bit test
  have h : ownAt runs (th q.role i) n k j = some (.acc ⟨f.atWord (th q.role i) q.word,
      .read (.strong .relaxed sc) (.test (.parity bit)) u⟩) := by
    rw [ownAt,hr,Option.bind_some]
    exact hs
  obtain ⟨a,ha⟩ := he.own_event h
  have d := hb.2.2 a (he.upTo.order ha paused.hit (.inr ⟨rfl,lt⟩))
  exact ⟨⟨a,d⟩,k,sc,u,hp.own_iff.mpr ha⟩

include he hang hp inj hn hf R₀ I paused hb in
theorem pending :
    let a := f.chart (E := {e // D e}) f.marks (name ∘ Subtype.val) th win
    let layout := a.layout c code H
    let p := layout.plan mode T
    ((p.Active q.word ∨ (mode q.word).named = false ∧ ∃ a k sc bit u,
        H.ev a = .own (th q.role i) (th q.role i,n) k
          (.acc ⟨f.atWord (th q.role i) q.word,.read (.strong .relaxed sc) (.test (.parity bit)) u⟩)) →
      ∃ z, p.Word H q.word z ∧ ∀ l, H.In z l ↔ l ∈ f.atWord (th q.role i) q.word) →
    ((mode q.word).named = false → ∀ x ∈ T, q.Prior x → 0 < x.width → NeedsMeeting code x.toPacket →
      (c.localPulses x.toPacket (win x.role) i).length = 0 → ¬layout.Whole x) →
    (∀ x ∈ T, x.rank < q.rank → layout.Whole x) →
    Layout.Pending G D H layout mode T b q := by
  intro a layout p home other advance
  have hm := List.mem_of_getElem? paused.mark
  have named (ht : q.action = .wait none) (x) (prev : Stamp.Previous T x q) :
      ∃ k e, x.covers k ∧ layout.send x k = some e ∧ Acquire G b (.past (H.rv e).phase) := by
    obtain rfl := Action.wait.inj (paused.act.symm.trans ht)
    obtain ⟨e,hp',hv⟩ := named_stall (use := f.marks) (th := th) (win := win)
      he hp inj hn hf hb.2.2 hm paused.hit
    obtain ⟨k,hk,h⟩ := Chart.ticket R₀ I paused.mem paused.lane ht prev paused.mark hp'
    exact ⟨k,e,hk,h,paused.hit.acquired hv⟩
  have cut {m e} (src : Chart.Source H (th q.role i) m e) (lt : n < m) : False := by
    obtain ⟨a,k,o,ev,_⟩ := src
    have po := he.upTo.order paused.hit (hp.own_iff.mp ev) (.inl lt)
    have evb := paused.hit
    unfold Chart.present at evb
    have acq : G.acq b := by simp [Exec.acq,Exec.acc?,evb,ReadAt.access,Op.acq]
    exact hb.1 (hang.2.1 b a a.property (.inl ⟨.inl hb.2.1,po,.inl acq⟩))
  refine ⟨paused.mem,⟨t,paused.act⟩,?_,?_,named,
    fun h => Chart.blocked R₀ I paused.mem paused.lane paused.mark cut (other h),
    advance⟩
  · have seen : ∃ z, p.Word H q.word z ∧ ∀ l, H.In z l ↔ l ∈ f.atWord (th q.role i) q.word := by
      apply home
      cases t with
      | none =>
        obtain ⟨x,prev,_⟩ := I.cert.named paused.mem paused.act
        obtain ⟨k,e,hk,hs,_⟩ := named paused.act x prev
        exact .inl ⟨e,.inl ⟨_,k,x,prev.member,prev.word,rfl,hk,hs⟩⟩
      | some bit =>
        obtain ⟨e,k,sc,u,h⟩ := probe he hp hf paused hb bit rfl
        have named := I.cert.test paused.mem paused.act
        refine .inr ⟨?_,e,k,sc,bit,u,h⟩
        cases hu : (mode q.word).named <;> simp [hu] at named ⊢
    obtain ⟨z,word,fp⟩ := seen
    refine ⟨z,word,?_⟩
    have ev := paused.hit
    unfold Chart.present at ev
    obtain ⟨_,_,h,rec⟩ := checked hf hm
    have eq := (rec.reads _ _ h).byte
    intro l
    rw [fp,Exec.In,Exec.fp,ev]
    change l ∈ (f.read (th q.role i) n).fp ↔ _
    rw [eq]
  intro bit act
  exact paused.hit.acquired ((R₀.waits hm).2 _ (Action.wait.inj (paused.act.symm.trans act)))

end Report

end Lachesis.Flow.Barriers

/-!
## Identifying a common wait across lanes

The local observation positions can differ because one lane was
elected. Only the earlier waits need to be matched. The matching can
come from a common instruction position or an interval proof. An
embedding suffices for one direction of the comparison.
-/

namespace Lachesis.Flow.Barriers.Chart

open Exec.Protocol Prog

variable {Q Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}

section

variable {c : Crew Q} {code : EventList} {T : List (Stamp LocalWord Nat)} {mode : LocalWord → Mode}
  {f : Chart Th L E} {x y : Stamp LocalWord Nat} {r i j n m : Nat}

structure Occurs (f : Chart Th L E) (c : Crew Q) (code : EventList)
    (T : List (Stamp LocalWord Nat)) (r i n : Nat) (x : Stamp LocalWord Nat) : Prop where
  mem : x ∈ T
  role : x.role = r
  lane : i < c.size r
  mark : ∃ t, x.action = .wait t ∧
    (f.marks r i)[c.pos f.winner code x i 0]? = some (n,.wait x.word t)

def Waiting (f : Chart Th L E) (r i n : Nat) :=
  ∃ w t, (n,.wait w t) ∈ f.marks r i

def Follows (f : Chart Th L E) (r i j : Nat) (S : Nat → Nat → Prop) :=
  ∀ {n m k}, S n m → k < n → f.Waiting r i k → ∃ l, l < m ∧ f.Waiting r j l ∧ S k l

variable (R : f.Reads c code runs G) (I : c.Indexed f.winner code mode T)
include R I

theorem locateWait (hr : r < c.roles) (hi : i < c.size r) (hw : f.Waiting r i n) :
    ∃ x, f.Occurs c code T r i n x := by
  obtain ⟨w,t,h⟩ := hw
  obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨x,hx,hrole,rfl,act,rfl⟩ := I.from_wait hr hi ((R.lane hr hi).get hp)
  exact ⟨x,hx,hrole,hi,t,act,hp⟩

theorem Occurs.lt (a : f.Occurs c code T r i n x) (b : f.Occurs c code T r i m y) (lt : n < m) :
    x.rank < y.rank := by
  obtain ⟨hx,rfl,hi,t,act,h⟩ := a
  obtain ⟨hy,same,_,u,waits,k⟩ := b
  rcases Nat.lt_trichotomy x.rank y.rank with lt' | eq | gt
  · exact lt'
  · obtain rfl := I.same hx hy eq
    rw [h] at k
    cases k
    omega
  have hj := (I.waiting hy (same.symm ▸ hi) waits).2
  have before := I.earlier (k := 0) hy hj same gt
  exfalso
  exact ((seen R I hx hi).compare k h before).elim (Nat.not_lt_of_ge lt.le) (by simp)

theorem Occurs.prior (a : f.Occurs c code T r i n x) (b : f.Occurs c code T r j m y)
    (lt : y.rank < x.rank) : ∃ k, k < n ∧ f.Occurs c code T r i k y ∧ f.Waiting r i k := by
  obtain ⟨hx,rfl,hi,t,act,h⟩ := a
  obtain ⟨hy,same,_,u,waits,_⟩ := b
  obtain ⟨test,hj⟩ := I.waiting hy (i := i) (by rw [same]; exact hi) waits
  rw [same] at test
  obtain ⟨k,mark,earlier⟩ := (seen R I hx hi).prior h (I.earlier hy hj same lt) test
  exact ⟨k,earlier,⟨hy,same,hi,u,waits,mark⟩,_,_,List.mem_of_getElem? mark⟩

theorem Occurs.le {x y : Stamp LocalWord Nat} {n m : Nat} {S : Nat → Nat → Prop} (hr : r < c.roles) (matchEarlier : f.Follows r i j S)
    (a : f.Occurs c code T r i n x) (b : f.Occurs c code T r j m y) (related : S n m) :
    x.rank ≤ y.rank := by
  by_contra! lt
  obtain ⟨k,hk,cross,wait⟩ := Occurs.prior R I a b lt
  obtain ⟨l,hl,other,rel⟩ := matchEarlier related hk wait
  obtain ⟨z,hz⟩ := locateWait R I hr b.lane other
  have h := Occurs.le hr matchEarlier cross hz rel
  exact (Occurs.lt R I hz b hl).not_ge h
termination_by x.rank

end

/-!
## One earliest pending instruction per role

By the time each role reaches its first outstanding phase wait all
contributions of that role before the wait must be done. No comparison
between instruction positions of different roles is needed.
-/

section

variable {D : E → Prop} {H : Exec (ids Th Cta Clu L) {e // D e}}
  {c : Crew Q} {code : EventList} {T : List (Stamp LocalWord Nat)} {mode : LocalWord → Mode}

variable (f : Chart Th L {e // D e}) (c : Crew Q) (code : EventList)

def Through (r k : Nat) : Prop :=
  ∀ i, i < c.size r → f.Posted r i (offset code (c.portion f.winner r i) k)

variable {f c code}

/-- The board order is used once to find an answer. -/
theorem first (R : f.Reads c code runs H) (I : c.Indexed f.winner code mode T)
    (eligible : Stamp LocalWord Nat → Prop)
    (next : ∀ r, r < c.roles → f.Through c code r code.length ∨
      ∃ q, q.role = r ∧ eligible q ∧ f.Through c code r q.rank)
    (any : ∃ q, eligible q) :
    ∃ q, eligible q ∧ ∀ x ∈ T, x.rank < q.rank → (f.layout c code H).Whole x := by
  classical
  obtain ⟨q',hq'⟩ := any
  have existsRank : ∃ k, ∃ q, eligible q ∧ q.rank = k := ⟨_,q',hq',rfl⟩
  obtain ⟨q,hq,eq⟩ := Nat.find_spec existsRank
  refine ⟨q,hq,?_⟩
  intro x hx prior
  apply provided R I hx
  intro i hi
  rcases next x.role (Crew.fits.role_lt _ _ (I.fits x hx)) with all | ⟨y,_,hy,posts⟩
  · exact ⟨_,(List.getElem?_eq_some_iff.mp (I.entry hx)).1,all i hi⟩
  have lt : x.rank < y.rank := prior.trans_le (eq.trans_le (Nat.find_min' existsRank ⟨y,hy,rfl⟩))
  exact ⟨_,lt,posts i hi⟩

end

end Lachesis.Flow.Barriers.Chart

/-!
## Supplying a role at a pending phase wait

Use a local comparison of actual wait records. This is independent
of how the kernel establishes the common positions for its warps.
Another lane can have returned from this wait already. Only its
earlier effects have to be done.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog

variable {Q Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {D : E → Prop} {H : Exec (ids Th Cta Clu L) {e // D e}}
  {f : Report Th L} {name : E → Name Th L}
  {th : Nat → Nat → Th} {win : Nat → Nat} {c : Crew Q} {code : EventList}
  {r i j n m : Nat} {w : LocalWord} {t : Option Bool} {b : E}
  {T : List (Stamp LocalWord Nat)} {mode : LocalWord → Mode}
  {q : Stamp LocalWord Nat}

def AtPhase (G : Exec (ids Th Cta Clu L) E) (u : Th) (n : Nat) (b : E) : Prop :=
  ∃ k fp s cond y, G.ev b = .own u (u,n) k (.acc ⟨fp,.read s (.wait cond) y⟩) ∧ phaseTest cond

/-- The common wait positions of any two lanes are ordered the same
way. No condition on the relative lengths of their actual prefixes. -/
def Matches (G : Exec (ids Th Cta Clu L) E) (u v : Th) (rel : Nat → Nat → Prop) :=
  ∀ {n m k e}, rel n m → k < n → AtPhase G u k e → ∃ l a, l < m ∧ AtPhase G v l a ∧ rel k l

namespace Report

variable (he : P.Executes runs G) (hang : G.HangAt D) (hp : G.RestrictsTo D H)
  (inj : Function.Injective name)
  (hc : ∀ x, (P.evAt runs x).isSome → ∃ a, name a = x)
  (hn : ∀ a, P.evAt runs (name a) = some ((G.ev a).mapE name))
  (hf : f.Valid runs (name ∘ Subtype.val) H)
  (obs : (f.chart (E := {e // D e}) f.marks (name ∘ Subtype.val) th win).Reads c code runs H)
  (I : c.Indexed win code mode T)

include he hf in
theorem phase_of_mark {u : Th} (h : (n,.wait w t) ∈ f.marks u) :
    ∃ b, AtPhase G u n b := by
  obtain ⟨_,hr,hi,rec⟩ := checked hf h
  have rd := rec.reads _ _ hi
  obtain ⟨b,ev⟩ := he.own_event (show ownAt runs u n (f.read u n).stage 0 =
    some (.acc ⟨(f.read u n).fp,(f.read u n).access⟩) by rw [ownAt,hr,Option.bind_some]; exact rd.present)
  refine ⟨b,_,_,_,_,_,ev,?_⟩
  cases t with
  | some bit => rw [(rd.ifBit bit rfl).1]; trivial
  | none =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := rd.ifNamed rfl
    rw [eq]; trivial

include hn hf obs I in
theorem atPhase (hr : r < c.roles) (hi : i < c.size r) (atB : AtPhase G (th r i) n b)
    (inside : n < f.limit (th r i)) :
    ∃ x : Stamp LocalWord Nat, ∃ t, x.role = r ∧
      (f.chart (E := {e // D e}) f.marks (name ∘ Subtype.val) th win).Stopped c code G T b x i n t := by
  obtain ⟨k,fp,s,cond,y,ev,test⟩ := atB
  exact stopped hn hf obs I hr hi ev test inside

include he hn hf obs I in
theorem follows {S : Nat → Nat → Prop} (hr : r < c.roles) (hj : j < c.size r)
    (rel : Matches G (th r i) (th r j) S) :
    (f.chart (E := {e // D e}) f.marks (name ∘ Subtype.val) th win).Follows r i j
      (fun n m => S n m ∧ n < f.limit (th r i) ∧ m < f.limit (th r j)) := by
  intro n m k related earlier prev
  obtain ⟨w,t,mark⟩ := prev
  obtain ⟨e,atE⟩ := phase_of_mark he hf mark
  obtain ⟨l,a,lt,atA,other⟩ := rel related.1 earlier atE
  obtain ⟨x,u,rfl,hx⟩ := atPhase hn hf obs I hr hj atA (lt.trans related.2.2)
  exact ⟨l,lt,⟨_,_,List.mem_of_getElem? hx.mark⟩,other,earlier.trans related.2.1,lt.trans related.2.2⟩

include he hn hf obs I in
theorem sameWait {S : Nat → Nat → Prop} (hr : r < c.roles) (hi : i < c.size r)
    (hj : j < c.size r) (rel : Matches G (th r i) (th r j) S)
    (back : Matches G (th r j) (th r i) (flip S))
    {a} (atA : AtPhase G (th r j) m a)
    (left : n < f.limit (th r i)) (right : m < f.limit (th r j)) (matchAt : S n m)
    (occ : (f.chart (E := {e // D e}) f.marks (name ∘ Subtype.val) th win).Occurs c code T r i n q) :
    ∃ u, (f.chart (E := {e // D e}) f.marks (name ∘ Subtype.val) th win).Stopped c code G T a q j m u := by
  obtain ⟨x,u,rfl,hx⟩ := atPhase hn hf obs I hr hj atA right
  have oc : (f.chart (E := {e // D e}) f.marks (name ∘ Subtype.val) th win).Occurs c code T x.role j m x :=
    ⟨hx.mem,rfl,hj,u,hx.act,hx.mark⟩
  have le := Chart.Occurs.le obs I hr (follows he hn hf obs I hr hj rel) occ oc ⟨matchAt,left,right⟩
  have ge := Chart.Occurs.le obs I hr (follows he hn hf obs I hr hi back) oc occ ⟨matchAt,right,left⟩
  obtain rfl := I.same occ.mem hx.mem (le.antisymm ge)
  exact ⟨u,hx⟩

end Report

end Lachesis.Flow.Barriers
