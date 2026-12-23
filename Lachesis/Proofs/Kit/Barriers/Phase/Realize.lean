import Proofs.Kit.Protocol.Last
import Proofs.Kit.Protocol.Window
import Proofs.Kit.Barriers.Phase.Induction

/-!
# From projected packets to admitted executions

A seat need not be present. The same interface applies on the restriction
of a proposed hang. The only facts supplied about an earlier wait come
from the projection on one role, including a change of elected lane.
-/

namespace Lachesis.Exec.Protocol

variable {I : Ids} [I.One] {W A E : Type} {G : Exec I E} {mode : W → Mode}
  {T : List (Stamp W A)} {x y q : Stamp W A} {a b : E}

/-- Actual events at the positions designated by the role projections.
Each realized seat has one event. An acquire can have many participating
lanes and can be absent from a prefix altogether. -/
structure Layout (W A E : Type) where
  send : Stamp W A → Nat → Option E
  wait : Stamp W A → E → Prop

/-- Selecting the words needed to publish initialization retains
*all* contributions and waits on a selected word. -/
def Plan.select {U : Type} (p : Plan W E) (key : U → W) : Plan U E where
  mode := p.mode ∘ key
  arr := p.arr ∘ key
  wait := p.wait ∘ key

namespace Layout

def plan (f : Layout W A E) (mode : W → Mode) (T : List (Stamp W A)) : Plan W E where
  mode := mode
  arr w m k e := ∃ x ∈ T, x.word = w ∧ x.phase = m ∧ x.covers k ∧ f.send x k = some e
  wait w m e := ∃ x ∈ T, x.word = w ∧ x.phase = m ∧ x.waits ∧ f.wait x e

/-- Only local record and word facts. No induction over phases. -/
structure Accounts (f : Layout W A E) (mode : W → Mode) (T : List (Stamp W A))
    (G : Exec I E) : Prop where
  finite : Set.Finite {e | ¬G.IsInit e}
  valid : ∀ w, (mode w).Valid
  injective : ∀ {x y k l a}, x ∈ T → y ∈ T → x.word = y.word → x.covers k → y.covers l →
    f.send x k = some a → f.send y l = some a → x = y ∧ k = l
  update : ∀ {x k a n u}, x ∈ T → x.covers k → x.action = .send n u → f.send x k = some a → Update G a u
  parity : ∀ {x b t}, x ∈ T → x.action = .wait (some t) → f.wait x b → Acquire G b (.parity t)
  named : ∀ {x y b}, x ∈ T → x.action = .wait none → f.wait x b → Stamp.Previous T y x →
    ∃ k a, y.covers k ∧ f.send y k = some a ∧ G.Cause a b ∧ Acquire G b (.past (G.rv a).phase)
  priorSend : ∀ {x q k a}, x ∈ T → q ∈ T → q.Prior x → x.covers k → f.send x k = some a →
    ∃ b, f.wait q b ∧ G.Before b a
  priorWait : ∀ {x q b}, x ∈ T → q ∈ T → q.Prior x → x.waits → f.wait x b →
    ∃ r, f.wait q r ∧ G.po r b

structure Projects (f : Layout W A E) (mode : W → Mode) (T : List (Stamp W A))
    (G : Exec I E) : Prop extends f.Accounts mode T G where
  word : ∀ w, (f.plan mode T).Active w → ∃ z, (f.plan mode T).Word G w z

def Whole (f : Layout W A E) (x : Stamp W A) : Prop :=
  ∀ k, x.covers k → ∃ a, f.send x k = some a

variable {f : Layout W A E}

theorem whole (C : Stamp.Checked mode T) (hx : x ∈ T)
    (h : (f.plan mode T).Filled x.word x.phase) : f.Whole x := by
  intro k hk
  obtain ⟨a, y, hy, hw, hm, hc, he⟩ := h k (C.bounds hx hk)
  have := C.owner hy hx hc hk hw hm
  subst y
  exact ⟨_, he⟩

theorem supplied (C : Stamp.Checked mode T) (hq : q ∈ T) (hw : q.waits)
    (earlier : ∀ x ∈ T, x.rank < q.rank → f.Whole x) {m} (hm : m < q.phase) :
    (f.plan mode T).Filled q.word m := by
  intro k hk
  obtain ⟨y, hy, hword, hphase, hyk, hr⟩ := C.supply hq hw hm hk
  obtain ⟨a, he⟩ := earlier y hy hr k hyk
  exact ⟨a, y, hy, hword, hphase, hyk, he⟩

namespace Accounts

variable (R : f.Accounts mode T G) (C : Stamp.Checked mode T)

include R C

theorem test (hx : x ∈ T) (hw : x.waits) (he : f.wait x b) :
    (f.plan mode T).Test G x.word x.phase b := by
  obtain ⟨t, ht⟩ := hw
  rw [C.test hx ht] at ht
  cases hn : (mode x.word).named with
  | false =>
    simp only [hn, Bool.false_eq_true, ite_false] at ht
    exact .inl ⟨hn, R.parity hx ht he⟩
  | true =>
    simp only [hn, ite_true] at ht
    obtain ⟨y,prev,count⟩ := C.named hx ht
    obtain ⟨k,a,hk,ha,hc,hb⟩ := R.named hx ht he prev
    exact .inr ⟨hn,y.phase,k,a,count,⟨y,prev.member,prev.word,rfl,hk,ha⟩,hc,hb⟩

/-- For reuse, a single present contributor suffices. The induction
hypothesis is invoked only at a wait strictly before that contributor. -/
theorem follow (path : Stamp.Depends T q x) (hq : q ∈ T) (hx : x ∈ T)
    {k} (hk : x.covers k) (he : f.send x k = some a) (ih : (f.plan mode T).Earlier G a) :
    ∃ r, (f.plan mode T).wait q.word q.phase r ∧ G.Before r a := by
  induction path generalizing a k with
  | direct prior =>
    obtain ⟨r, hr, hbef⟩ := R.priorSend hx hq prior hk he
    exact ⟨r, ⟨q,hq,rfl,rfl,prior.waits,hr⟩, hbef⟩
  | @via x y r hr prior hy pos hw hm _ rec =>
    obtain ⟨s, hs, hsa⟩ := R.priorSend hx hr prior hk he
    have hreach := ih _ _ s ⟨r,hr,rfl,rfl,prior.waits,hs⟩ hsa
    have hseat := C.bounds hy (Stamp.covers.left pos)
    rw [hw] at hseat
    obtain ⟨e', hax, hbefore, _⟩ := hreach _ hm _ hseat
    obtain ⟨z', hz', hzw', hzm', hzk', hez'⟩ := hax
    have eq := C.owner hz' hy hzk' (Stamp.covers.left pos) (hzw'.trans hw.symm) hzm'
    subst z'
    have hea := hbefore.trans hsa
    obtain ⟨p,hp,hpe⟩ := rec hy (Stamp.covers.left pos) hez' (fun w m u hu h => ih w m u hu (h.trans hea))
    exact ⟨_, hp, hpe.trans hea⟩

theorem floor (ha : G.Admitted) (hx : x ∈ T) (hw : x.waits) (he : f.wait x b)
    (hn : (mode x.word).named = false) {j} (hm : x.phase = j+2)
    (ih : (f.plan mode T).Earlier G b) {k} (hk : k < (mode x.word).slots) :
    ∃ a, (f.plan mode T).arr x.word j k a ∧ G.Cause a b := by
  obtain ⟨q,hq,hword,hphase,hprior⟩ := C.floor hx hw hn hm
  obtain ⟨r,hr,hpo⟩ := R.priorWait hx hq hprior hw he
  have ordinary : ∀ {y e}, y ∈ T → Stamp.waits y → f.wait y e → y.word = x.word →
      Acquire G e (.parity (y.phase % 2 == 0)) := by
    intro y e hy hyw hye hy'
    exact ((R.test C hy hyw hye).resolve_right fun h =>
      Bool.false_ne_true (hn.symm.trans (hy' ▸ h.1))).2
  have har := ordinary hq hprior.waits hr hword
  have hbr := har.returns ha
  have hrb : G.Before r b := .single (.inl (.inl ⟨.inl hbr.blocks, hpo, .inl hbr.acq⟩))
  obtain ⟨a,ha',_,ho,_⟩ := ih x.word (j+1) r ⟨q,hq,hword,hphase,hprior.waits,hr⟩
    hrb j (Nat.lt_succ_self _) k hk
  obtain ⟨_,_,_,_,_,_,he₁⟩ := har
  obtain ⟨_,_,_,_,_,_,he₂⟩ := ordinary hx hw he rfl
  have hp := (CausalPo.ordinary hpo (by simp [tcgen05,he₁]) (by simp [tcgen05,he₂])).base
  exact ⟨a,ha',.inr (.inl ⟨r,ho,hp.reach.one_proxy (ha.base_ne hp)
    ((proxy_own he₁).trans (proxy_own he₂).symm) (.inl (proxy_own he₁))⟩)⟩

private theorem build {U : Type} (key : U → W)
    (home : ∀ i, (f.plan mode T).Active (key i) → ∃ z, (f.plan mode T).Word G (key i) z)
    (reuse : ∀ {i m k a}, (f.plan mode T).arr (key i) (m+1) k a →
      ((f.plan mode T).select key).Earlier G a →
      ∃ q, (f.plan mode T).wait (key i) (m+1) q ∧ G.Before q a)
    (floor : ∀ {i j q}, (f.plan mode T).wait (key i) (j+2) q → (mode (key i)).named = false →
      ((f.plan mode T).select key).Earlier G q → ∀ k, k < (mode (key i)).slots →
      ∃ a, (f.plan mode T).arr (key i) j k a ∧ G.Cause a q) :
    ((f.plan mode T).select key).Rules G := by
  refine ⟨R.finite,fun i => R.valid (key i),?_,?_,?_,?_,?_,?_,reuse,floor⟩
  · intro i hi
    obtain ⟨z,hz⟩ := home i hi
    exact ⟨z,hz.byte,hz.writes,hz.fresh,hz.value,hz.cover,hz.first,hz.arr,hz.wait,hz.strong⟩
  · rintro _ _ _ _ ⟨x,hx,hw,_,hk,_⟩
    have h := C.bounds hx hk
    rw [hw] at h
    exact h
  · rintro _ _ _ a b ⟨x,hx,hxw,hxm,hk,ha⟩ ⟨y,hy,hyw,hym,hl,hb⟩
    have := C.owner hy hx hl hk (hyw.trans hxw.symm) (hym.trans hxm.symm)
    subst y
    exact Option.some.inj (ha.symm.trans hb)
  · rintro _ _ _ _ _ a ⟨x,hx,hxw,hxm,hk,ha⟩ ⟨y,hy,hyw,hym,hl,hb⟩
    obtain ⟨rfl, eq⟩ := R.injective hx hy (hxw.trans hyw.symm) hk hl ha hb
    exact ⟨hxm.symm.trans hym,eq⟩
  · rintro _ _ _ _ ⟨x,hx,hw,_,hk,he⟩
    have hh := R.update hx hk (C.update hx hk) he
    rw [hw] at hh
    exact hh
  · rintro _ _ _ ⟨x,hx,hw,rfl,hw',he⟩
    have hh := R.test C hx hw' he
    rw [hw] at hh
    exact hh

/-- First, use only the named barriers whose participants return
on the same role before reentering. No mbarrier placements are needed. -/
theorem rendezvous (w : W) (hn : (mode w).named)
    (home : (f.plan mode T).Active w → ∃ z, (f.plan mode T).Word G w z)
    (again : ∀ x ∈ T, x.word = w → 0 < x.width → 0 < x.phase →
      ∃ q ∈ T, q.word = w ∧ q.phase = x.phase ∧ q.Prior x) :
    ((f.plan mode T).select (fun _ : Unit => w)).Rules G := by
  apply R.build C _ (fun _ => home)
  · rintro _ _ _ _ ⟨x,hx,hw,hm,hk,he⟩ _
    obtain ⟨q,hq,hw',hm',hp⟩ := again x hx hw hk.positive (by omega)
    obtain ⟨b,hb,hbefore⟩ := R.priorSend hx hq hp hk he
    exact ⟨b,⟨q,hq,hw',hm'.trans hm,hp.waits,hb⟩,hbefore⟩
  · intro i _ _ _ h
    exact (Bool.false_ne_true (h.symm.trans hn)).elim

end Accounts

namespace Projects

variable (R : f.Projects mode T G) (C : Stamp.Checked mode T)

include R C

theorem rules (ha : G.Admitted) : (f.plan mode T).Rules G := by
  refine R.toAccounts.build C id R.word ?_ ?_
  · simp only [id_eq]
    rintro _ m _ a ⟨x,hx,rfl,hm,hk,he⟩ ih
    obtain ⟨q,hq,hw,hn,path⟩ := C.reuse hx hk.positive (by omega)
    rw [← hm, ← hw, ← hn]
    exact R.follow C path hq hx hk he ih
  · rintro _ j _ ⟨x,hx,rfl,hm,hw,he⟩ hn ih k hk
    exact R.floor C ha hx hw he hn hm ih hk

/-- For a stalled waiter, use a *filled* phase at each hop. A lane may
post before a warp meeting, provided a contribution to that very same
phase needs the meeting. Only the local obstruction is a premise. -/
theorem missing (ha : G.Admitted) (hq : q ∈ T) (hw : q.waits)
    (hn : (mode q.word).named = false)
    (blocked : ∀ x ∈ T, q.Prior x → 0 < x.width → ¬(f.plan mode T).Filled x.word x.phase) :
    ¬(f.plan mode T).Filled q.word q.phase := by
  intro filled
  have seats : ∀ k, k < (mode q.word).slots → ∃ y ∈ T,
      y.word = q.word ∧ y.phase = q.phase ∧ y.covers k := by
    intro k hk
    obtain ⟨_,y,hy,hy',hm,hk',_⟩ := filled k hk
    exact ⟨y,hy,hy',hm,hk'⟩
  obtain ⟨x,hx,hword,hphase,hpos,path⟩ := C.guard hq hw hn seats
  have all : (f.plan mode T).Filled x.word x.phase := by rwa [hword,hphase]
  clear hword hphase
  induction path with
  | direct prior => exact blocked _ hx prior hpos all
  | @via x y r hr prior hy pos word phase _ rec =>
    obtain ⟨a,he⟩ := whole C hx all _ (Stamp.covers.left hpos)
    obtain ⟨s,hs,hsa⟩ := R.priorSend hx hr prior (Stamp.covers.left hpos) he
    have hreach := (R.rules C ha).earlier ha a _ _ s ⟨r,hr,rfl,rfl,prior.waits,hs⟩ hsa
    refine rec hy pos ?_
    intro k hk
    rw [word] at hk ⊢
    obtain ⟨e,h,_⟩ := hreach _ phase k hk
    exact ⟨_,h⟩

end Projects
end Layout

end Lachesis.Exec.Protocol

/-!
## Independent schedules in the same launch

A schedule may span several CTAs. Instances of the schedule need no
common path length, start time, number of active threads or last tile.
Word isolation is established against the entire execution in each
instance, including writes by all other instances.
-/

namespace Lachesis.Exec.Protocol

variable {I : Ids} [I.One] {E W J : Type} {G : Exec I E}

def Plan.family (p : J → Plan W E) : Plan (J × W) E where
  mode w := (p w.1).mode w.2
  arr w := (p w.1).arr w.2
  wait w := (p w.1).wait w.2

theorem Plan.Rules.family {p : J → Plan W E} (finite : Set.Finite {e | ¬G.IsInit e})
    (ok : ∀ j, (p j).Rules G) : (Plan.family p).Rules G := by
  refine ⟨finite, fun w => (ok w.1).valid w.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j,w⟩ hw
    obtain ⟨z,hz⟩ := (ok j).word w hw
    exact ⟨z,hz.byte,hz.writes,hz.fresh,hz.value,hz.cover,hz.first,hz.arr,hz.wait,hz.strong⟩
  · exact fun {w _ _ _} h => (ok w.1).bounds (w := w.2) h
  · exact fun {w _ _ _ _} h => (ok w.1).unique (w := w.2) h
  · exact fun {w _ _ _ _ _} h => (ok w.1).seat (w := w.2) h
  · exact fun {w _ _ _} h => (ok w.1).update (w := w.2) h
  · exact fun {w _ _} h => (ok w.1).test (w := w.2) h
  · exact fun {w _ _ _} h ih => (ok w.1).reuse (w := w.2) h (fun u => ih (w.1,u))
  · exact fun {w _ _} h hn ih => (ok w.1).floor (w := w.2) h hn (fun u => ih (w.1,u))

/-- A finite path with its derived stamp list. Proofs on lanes can take
the stamp list arbitrarily, using only the recovered index and certificate. -/
structure Script {Q W A : Type} (d : Schedule Q W A) where
  trace : List (Stamp W A)
  path : d.Path d.start (trace.map Stamp.toPacket)
  checked : Stamp.Checked d.mode trace

/-- The verified scripts account for the entire execution, including
updates from asynchronous completions. The index can denote any
partition for which words are proved separate. -/
def Schedule.Placed {Q W A : Type} (d : Schedule Q W A) (G : Exec I E) : Prop :=
  ∃ (J : Type) (tr : J → Script d) (f : J → Layout W A E),
    (∀ j, (f j).Projects d.mode (tr j).trace G) ∧
    ∀ e, G.mbUpdate e → ∃ j w, ((f j).plan d.mode (tr j).trace).Arr w e

theorem Schedule.Placed.no_window {Q A : Type} {d : Schedule Q W A} (records : d.Placed G)
    (ha : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e}) : ¬G.UnwaitedPhase := by
  obtain ⟨J,tr,f,projected,cover⟩ := records
  have rules j := (projected j).rules (tr j).checked ha
  apply (Plan.Rules.family finite rules).no_window ha
  intro a hu
  obtain ⟨j,w,hw⟩ := cover a hu
  exact ⟨(j,w),hw⟩

variable {Q A : Type} [DecidableEq Q] [DecidableEq W] [DecidableEq A]

theorem Schedule.scripts (d : Schedule Q W A) (valid : ∀ w, (d.mode w).Valid) {fuel}
    (ok : d.accept fuel) {l : J → List (Packet W A)} (paths : ∀ j, d.Path d.start (l j)) :
    ∃ t : J → Script d, ∀ j, (t j).trace.map Stamp.toPacket = l j := by
  choose T ht hc using fun j => d.certified valid ok (paths j)
  exact ⟨fun j => ⟨T j, (ht j).symm ▸ paths j, hc j⟩,ht⟩

end Lachesis.Exec.Protocol

/-!
## Pending phase waits

Only earlier packets in the stamped script have to be supplied.
A least wait per role and a least packet among these waits suffice.
-/

namespace Lachesis.Exec.Protocol.Layout

variable {I : Ids} [I.One] {W A E : Type} {G : Exec I E} {D : E → Prop}
  {H : Exec I {e // D e}} {f : Layout W A {e // D e}}
  {mode : W → Mode} {T : List (Stamp W A)} {q : Stamp W A}
  {b : E}

structure Pending (G : Exec I E) (D : E → Prop) (H : Exec I {e // D e})
    (f : Layout W A {e // D e}) (mode : W → Mode) (T : List (Stamp W A))
    (b : E) (q : Stamp W A) : Prop where
  mem : q ∈ T
  wait : q.waits
  -- At a parity wait the preceding test supplies the word, even if
  -- the blocking record itself has not entered the restriction.
  word : ∃ z, (f.plan mode T).Word H q.word z ∧ ∀ l, G.In b l ↔ H.In z l
  parity : ∀ t, q.action = .wait (some t) → Acquire G b (.parity t)
  named : q.action = .wait none → ∀ x, Stamp.Previous T x q →
    ∃ k a, x.covers k ∧ f.send x k = some a ∧ Acquire G b (.past (H.rv a).phase)
  blocked : (mode q.word).named = false → ∀ x ∈ T, q.Prior x → 0 < x.width →
    ¬(f.plan mode T).Filled x.word x.phase
  supply : ∀ x ∈ T, x.rank < q.rank → f.Whole x

theorem Pending.answer (p : Pending G D H f mode T b q) (h : H.Admitted)
    (r : f.Projects mode T H) (cert : Stamp.Checked mode T) :
    G.AnswersLast H b := by
  have fill {m : Nat} (lt : m < q.phase) := supplied (f := f) cert p.mem p.wait p.supply lt
  have rules := r.rules cert h
  obtain ⟨z,hw,fp⟩ := p.word
  obtain ⟨t,ht⟩ := p.wait
  rw [cert.test p.mem ht] at ht
  cases hn : (mode q.word).named with
  | false =>
    simp only [hn,Bool.false_eq_true,ite_false] at ht
    exact rules.parity_answer h hw hn fp (p.parity _ ht)
      (fun j hj => fill (by omega)) (r.missing cert h p.mem p.wait hn (p.blocked hn))
  | true =>
    simp only [hn,ite_true] at ht
    obtain ⟨x,prev,hj⟩ := cert.named p.mem ht
    obtain ⟨k,a,hk,he,hb⟩ := p.named ht _ prev
    have arr : (f.plan mode T).arr q.word x.phase k a := ⟨x,prev.member,prev.word,rfl,hk,he⟩
    exact rules.bar_answer h hw hn fp arr hb (fill (by omega))

end Lachesis.Exec.Protocol.Layout

/-! ## Phase and delivery of any one selected contribution -/

namespace Lachesis.Exec.Protocol.Layout

variable {I : Ids} [I.One] {W R E : Type} {G : Exec I E} {mode : W → Mode}
  {T : List (Stamp W R)} {x : Stamp W R} {k n : Nat} {a q : E} {w : W}
  {f : Layout W R E}

theorem phase (rules : (f.plan mode T).Rules G) (ha : G.Admitted) (hx : x ∈ T)
    (hk : x.covers k) (he : f.send x k = some a) :
    (G.rv a).phase = x.phase :=
  ((rules.good ha _).arr (w := x.word) (m := x.phase) (p := k) ⟨x,hx,rfl,rfl,hk,he⟩).phase

theorem delivered (cert : Stamp.Checked mode T) (rules : (f.plan mode T).Rules G) (ha : G.Admitted)
    (hx : x ∈ T) (hk : x.covers k) (he : x.word = w) (lt : x.phase < n)
    (wait : (f.plan mode T).wait w n q) :
    ∃ a, f.send x k = some a ∧ G.Before a q ∧ G.Obs a q ∧ G.Sync a q ∧ G.tcgen05 a = false ∧
      G.tcgen05 q = false := by
  subst w
  obtain ⟨a,arr,done⟩ := ((rules.good ha _).wait wait).reached _ lt k (cert.bounds hx hk)
  have plain := rules.arr_plain arr
  obtain ⟨y,hy,hw,hm,hy',hit⟩ := arr
  obtain rfl := cert.owner hy hx hy' hk hw hm
  exact ⟨_,hit,done.1,done.2.1,done.2.2,plain,rules.wait_plain ha ⟨_,wait⟩⟩

end Lachesis.Exec.Protocol.Layout
