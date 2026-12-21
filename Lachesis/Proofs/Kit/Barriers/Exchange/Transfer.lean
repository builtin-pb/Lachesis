import Proofs.Kit.Barriers.Phase.Realize
import Proofs.Kit.Matrix.Handoff
import Proofs.Kit.ByLocation
import Proofs.Kit.Round

/-!
# What a release can publish

Follow *actual* arrivals, even when the publishing instruction is
optional or its effect is asynchronous. A payload starts at its point
(below), which may be a completion, and an issue edge can occur only at
the target end. Relaying a payload requires an ordinary path between them.
-/

namespace Lachesis.Exec

variable {I : Ids} {E W A : Type} {G : Exec I E} {x a b y : E}

/-- A target can be ordinary or a path's last step from what it reaches (`EndEdge`), an effect of the issue reached
among them. -/
def Incoming (G : Exec I E) (b y : E) : Prop :=
  ∃ i, Relation.ReflGen G.BasePath b i ∧ Relation.ReflGen G.EndEdge i y

/-- An access carried to `s`, then on an ordinary path to `b`, reaches what `b` enters. -/
theorem Incoming.reach {s : E} (hx : Relation.ReflGen G.CarriedBy x s) (hs : Relation.ReflGen G.BasePath s b)
    (e : G.Incoming b y) : G.BaseCause x y := by
  obtain ⟨i,hi,hy⟩ := e
  refine ⟨s,i,hx,hy,?_⟩
  cases hs with
  | refl => exact hi
  | single e =>
    cases hi with
    | refl => exact .single e
    | single f => exact .single (e.trans f)

namespace Protocol.Plan

variable {P : Plan W E} {w u : W} {m n r k : Nat} {payload : E → Prop}

/-- For every realization of the indicated seat there is a point
meeting the specification on an ordinary path to it. The seat need not
have happened yet. -/
def Publishes (P : Plan W E) (G : Exec I E) (w : W) (m : Nat) (payload : E → Prop) : Prop :=
  ∃ k, k < (P.mode w).slots ∧ ∀ a, P.arr w m k a → ∃ x, payload x ∧ Relation.ReflGen G.BasePath x a

def Enters (P : Plan W E) (G : Exec I E) (w : W) (n : Nat) (y : E) : Prop :=
  ∃ b, P.wait w n b ∧ G.Incoming b y

variable (R : P.Rules G) (h : G.Admitted)
include R h

theorem Publishes.receive (p : P.Publishes G w m payload) (q : P.wait w n b) (lt : m < n) :
    ∃ x, payload x ∧ G.BasePath x b := by
  obtain ⟨k,bound,exit⟩ := p
  obtain ⟨a,ha,_,ho,hs⟩ := ((R.good h b).wait q).reached m lt k bound
  obtain ⟨e,he,out⟩ := exit a ha
  refine ⟨e,he,?_⟩
  cases out with
  | refl => exact ho.path h hs
  | single o => exact o.trans (ho.path h hs)

theorem Publishes.relay (p : P.Publishes G w m payload) (lt : m < n)
    (hk : k < (P.mode u).slots)
    (link : ∀ a, P.arr u r k a → ∃ b, P.wait w n b ∧ G.BasePath b a) :
    P.Publishes G u r payload := by
  refine ⟨k,hk,?_⟩
  intro a ha
  obtain ⟨b,hb,step⟩ := link a ha
  obtain ⟨x,hx,out⟩ := p.receive R h hb lt
  exact ⟨x,hx,.single (out.trans step)⟩

theorem Publishes.deliver (p : P.Publishes G w m payload) (target : P.Enters G w n y) (lt : m < n) :
    ∃ x, payload x ∧ G.Incoming x y := by
  obtain ⟨b,hb,i,hi,hy⟩ := target
  obtain ⟨x,hx,out⟩ := p.receive R h hb lt
  refine ⟨x,hx,i,.single ?_,hy⟩
  cases hi with
  | refl => exact out
  | single e => exact out.trans e

theorem Publishes.order (p : P.Publishes G w m (· = x)) (target : P.Enters G w n y) (lt : m < n) :
    G.BaseCause x y := by
  obtain ⟨_,rfl,ordered⟩ := p.deliver R h target lt
  exact Incoming.reach .refl .refl ordered

end Protocol.Plan

namespace Protocol.Layout

variable {f : Layout W A E} {mode : W → Mode} {T : List (Stamp W A)}
  {p q : Stamp W A} {k : Nat} {payload : E → Prop}

/-- Use a seat from the checker's inverse. Only the local operation
at that position has to be identified by the client. -/
theorem publish (C : Stamp.Checked mode T) (hp : p ∈ T) (hk : p.covers k)
    (source : ∀ a, f.send p k = some a → ∃ x, payload x ∧ Relation.ReflGen G.BasePath x a) :
    (f.plan mode T).Publishes G p.word p.phase payload := by
  refine ⟨k,C.bounds hp hk,?_⟩
  rintro a ⟨z,hz,hw,hm,hk',ha⟩
  have := C.owner hz hp hk' hk hw hm
  subst z
  exact source a ha

theorem enter (hq : q ∈ T) (hw : q.waits) (hb : f.wait q b) (path : G.Incoming b y) :
    (f.plan mode T).Enters G q.word q.phase y := ⟨b,⟨q,hq,rfl,rfl,hw,hb⟩,path⟩

end Protocol.Layout

end Lachesis.Exec

/-!
## The point at which a payload can be published

Choose the access itself for one proxy, its bulk completion for an
implicit crossing, or the explicit fence covering the access. This
point travels with a publication through subsequent handoffs.
-/

namespace Lachesis.Exec

variable {I : Ids} {E W : Type} {G : Exec I E} {x s y : E} {T : E → Prop}

/-- What reaching any intended recipient from the chosen event on an ordinary path (`Incoming`) proves. -/
def Forwards (G : Exec I E) (T : E → Prop) (x s : E) : Prop :=
  ∀ {y}, T y → x ≠ y → G.Incoming s y → G.Cause x y

theorem Forwards.direct (same : ∀ {y}, T y →
    G.proxy x = G.proxy y ∧ (G.proxy x = .generic ∨ G.ctaOf x = G.ctaOf y)) :
    G.Forwards T x x :=
  fun hy ne hc => .inl ⟨ne,.inl ⟨Incoming.reach .refl .refl hc,same hy⟩⟩

theorem Forwards.cross (crossing : ∀ {y}, T y → G.Cross s x y)
    (same : ∀ {y}, T y → G.proxy x = G.proxy y → G.proxy x = .generic ∨ G.ctaOf x = G.ctaOf y) :
    G.Forwards T x s := by
  intro y hy ne after
  refine .inl ⟨ne,?_⟩
  by_cases eq : G.proxy x = G.proxy y
  · obtain ⟨u,hx,hu⟩ := (crossing hy).start
    exact .inl ⟨Incoming.reach hx hu after,eq,same hy eq⟩
  obtain ⟨i,hi,he⟩ := after
  exact .inr ((crossing hy).fenced eq hi he)

namespace Protocol.Plan

theorem Publishes.cause {P : Plan W E} {w : W} {m n : Nat} (R : P.Rules G) (h : G.Admitted)
    (p : P.Publishes G w m (G.Forwards T x)) (target : P.Enters G w n y)
    (hy : T y) (ne : x ≠ y) (lt : m < n) : G.Cause x y := by
  obtain ⟨_,via,path⟩ := p.deliver R h target lt
  exact via hy ne path

end Protocol.Plan

end Lachesis.Exec

/-!
## Reuse at a single payload location

There may be many readers. Each of them contributes to the return.
Write-after-write order can come from acquiring the preceding fill,
or directly from the writer's own thread. Coverage uses an actual seat
of the generation read, even for a transfer split over several writes.
-/

namespace Lachesis.Exec.Protocol.Plan

variable {I : Ids} {E W : Type} {G : Exec I E} {P : Plan W E}
  {full empty : W} {T : E → Prop} {l : I.Loc} {age : E → Nat}

/-- Per-location evidence. A full or empty word may also serve other
locations. No requirement that a return already exists in this run. -/
structure Exchange (P : Plan W E) (G : Exec I E) (full empty : W) (l : I.Loc)
    (T : E → Prop) (age : E → Nat) : Prop where
  post : ∀ {e}, T e → G.In e l → G.Writes e →
    P.Publishes G full (age e) (G.Forwards T e) ∧ (0 < age e → P.Enters G empty (age e) e)
  use : ∀ {e}, T e → G.In e l → G.Reads e →
    P.Enters G full (age e+1) e ∧ P.Publishes G empty (age e) (G.Forwards T e) ∧
    P.Publishes G full (age e) (fun z => ∃ x, T x ∧ G.Writes x ∧ G.In x l ∧ x ≠ e ∧ G.Forwards T x z)
  again : ∀ {e}, T e → G.In e l → G.Writes e →
    P.Enters G full (age e) e ∨
    ∀ {x}, T x → G.In x l → G.Writes x → age x < age e → G.Cause x e
  same : ∀ {e x}, T e → T x → G.In e l → G.In x l → G.Writes e → G.Writes x →
    age e = age x → e = x ∨ G.SameUnit e x

namespace Exchange

variable (F : P.Exchange G full empty l T age) (R : P.Rules G) (h : G.Admitted)
include F R h

theorem previous {x e : E} (hx : T x) (he : T e) (hl : G.In x l) (hl' : G.In e l)
    (hw : G.Writes x) (hw' : G.Writes e) (hne : x ≠ e) (lt : age x < age e) : G.Cause x e := by
  exact (F.again he hl' hw').elim
    (fun p => (F.post hx hl hw).1.cause R h p he hne lt) (fun p => p hx hl hw lt)

theorem protect {done : Prop} (coherent : ∀ e, ¬G.IsNc e)
    (classify : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → T e)
    (mem : ∀ {e}, T e → G.IsMemOp e)
    (initial : ∀ {w e}, T e → G.In e l → G.IsInit w → G.In w l → (G.wv w).obj = false)
    (data : ∀ {e}, T e → G.Data e)
    (origin : ∀ {e}, T e → G.In e l → G.originCta e = G.home l)
    (num : ∀ {e}, T e → G.Writes e → ∃ n, G.wv e = .num n) :
    G.Protected l done := by
  refine Protected.of_data h coherent classify initial data origin num ?_ ?_
  · intro e x he hx hl hl' hw hne hd
    rcases mem hx with hr | hw'
    · obtain ⟨out,guard⟩ := F.post he hl hw
      obtain ⟨recv,back,_⟩ := F.use hx hl' hr
      rcases le_or_gt (age e) (age x) with le | lt
      · exact .inl (out.cause R h recv hx hne (Nat.lt_succ_of_le le))
      exact .inr (back.cause R h (guard (Nat.zero_lt_of_lt lt)) he hne.symm lt)
    rcases Nat.lt_trichotomy (age e) (age x) with lt | eq | gt
    · exact .inl (F.previous R h he hx hl hl' hw hw' hne lt)
    · exact ((F.same he hx hl hl' hw hw' eq).elim hne hd).elim
    exact .inr (F.previous R h hx he hl' hl hw' hw hne.symm gt)
  · intro e he hl hr
    obtain ⟨recv,_,pub⟩ := F.use he hl hr
    obtain ⟨_,⟨x,hx,hw,hxl,hn,via⟩,base⟩ := pub.deliver R h recv (Nat.lt_succ_self _)
    exact ⟨x,hx,hw,hxl,hn,via he hn base⟩

end Exchange

end Lachesis.Exec.Protocol.Plan

/-!
## Which generation a read observed

The general race proof tolerates a second access of one issuing
instruction. To identify the actual source we need uniqueness per
byte among that instruction's writes of this generation too.
-/

namespace Lachesis.Exec.Protocol.Plan.Exchange

variable {I : Ids} {E W : Type} {G : Exec I E} {P : Plan W E}
  {full empty : W} {T : E → Prop} {l : I.Loc} {age : E → Nat}
  (F : P.Exchange G full empty l T age) (R : P.Rules G) (h : G.Admitted)

include F R h

theorem current {w y : E} (hw : T w) (hy : T y) (wl : G.In w l) (yl : G.In y l)
    (wr : G.Writes w) (rd : G.Reads y) (wn : ¬G.IsInit w) (yn : ¬G.IsInit y)
    (nc : ¬G.IsNc y) (ne : w ≠ y) (eq : age w = age y)
    (writers : ∀ v, G.Writes v → G.In v l → ¬G.IsInit v → T v)
    (one : ∀ v, G.Writes v → G.In v l → T v → age v = age w → G.SameUnit v w → v = w) :
    G.rf w l y := by
  obtain ⟨recv,back,_⟩ := F.use hy yl rd
  have before := (F.post hw wl wr).1.cause R h recv hy ne (Nat.lt_succ_of_le eq.le)
  obtain ⟨v,hv⟩ := h.wf.rf_total _ _ rd yl
  have same : v = w := by
    refine rf_last h wr wl wn before yn nc ne ?_ hv
    intro a ha al distinct
    by_cases init : G.IsInit a
    · exact .inl init
    have t := writers a ha al init
    rcases Nat.lt_trichotomy (age a) (age w) with lt | same | gt
    · exact .inr (.inl (F.previous R h t hw al wl ha wr distinct lt))
    · exact (distinct ((F.same t hw al wl ha wr same).elim id (one a ha al t same))).elim
    · have later := eq.symm.trans_lt gt
      exact .inr (.inr (back.cause R h ((F.post t al ha).2 (Nat.zero_lt_of_lt later)) t
        (fun e => later.ne (congrArg age e)) later))
  exact same ▸ hv

end Lachesis.Exec.Protocol.Plan.Exchange

/-!
## A shared byte written by one bulk operation per generation

The issue can change threads. A partial execution can contain its
write without its signal. A signal must have the write it reports.
Each consumer has a seat on the return word. A proxy fence is needed
on this return path when leaving ordinary shared accesses.
-/

namespace Lachesis.Exec.Protocol.Plan

variable {I : Ids} {E W : Type}

structure Bulk (P : Plan W E) (G : Exec I E) (full empty : W) (k : Nat) (l : I.Loc)
    (T : E → Prop) (age : E → Nat) : Prop where
  slot : k < (P.mode full).slots
  localCTA : ∀ {x y}, T x → T y → G.ctaOf x = G.ctaOf y
  unique : ∀ {x y}, T x → T y → G.In x l → G.In y l →
    G.Writes x → G.Writes y → age x = age y → x = y
  source : ∀ {n a}, P.arr full n k a → ∃ x, T x ∧ G.In x l ∧ G.Writes x ∧ age x = n
  produce : ∀ {x}, T x → G.In x l → G.Writes x →
    ∃ i, G.IssueEdge i x ∧ G.IsBulk x ∧ G.tcgen05 i = false ∧
      (∀ a, P.arr full (age x) k a → G.issueOf a = some i) ∧
      (0 < age x → (∃ q, P.wait full (age x) q ∧ G.po q i) ∧
        ∃ q, P.wait empty (age x) q ∧ G.po q i)
  consume : ∀ {y}, T y → G.In y l → G.Reads y →
    (∃ q, P.wait full (age y+1) q ∧ G.po q y) ∧
    ∃ j, j < (P.mode empty).slots ∧ ∀ a, P.arr empty (age y) j a →
      ∃ f, G.ProxyCovers f y ∧ G.po y f ∧ G.po f a

namespace Bulk

variable {P : Plan W E} {G : Exec I E} {full empty : W} {k : Nat} {l : I.Loc}
  {T : E → Prop} {age : E → Nat} {n j : Nat} {a q x y : E} {w : W}
  (F : P.Bulk G full empty k l T age) (R : P.Rules G) (h : G.Admitted)

include R h in
theorem enter (wait : P.wait w n q) (po : G.po q y) (plain : G.tcgen05 y = false) :
    G.BasePath q y := by
  exact path_plain po (.inl (R.wait_plain h ⟨_,wait⟩)) plain

include F R

/-- A bulk write's completion forwards it to every recipient that reads no map (`nomap`). -/
theorem forward (nomap : ∀ {e}, T e → G.proxy e ≠ .tensormap) (tx : T x) (hit : G.In x l) (wr : G.Writes x)
    (arr : P.arr full (age x) k a) : G.Forwards T x a := by
  obtain ⟨i,⟨body,issued⟩,bulk,_,link,_⟩ := F.produce tx hit wr
  have ha := ((R.update arr).modifies (Mode.upd_obj ..)).obj
  intro y ty ne path
  exact Forwards.cross (T := T) (fun tz => .of wr.proxy_ne (nomap tz) (.inr ⟨bulk,body,.inl ⟨⟨i,issued,link _ arr⟩,ha⟩⟩))
    (fun tz _ => .inr (F.localCTA tx tz)) ty ne path

include h

omit F in
private theorem earlier {i : E} (plain : G.tcgen05 i = false) (edge : G.IssueEdge i x)
    (prior : ∃ q, P.wait w n q ∧ G.po q i) : P.Enters G w n x := by
  obtain ⟨q,hw,po⟩ := prior
  exact ⟨q,hw,i,.single (enter R h hw po plain),.single (.inl edge)⟩

theorem exchange (plain : ∀ {e}, T e → G.Reads e → ¬G.Writes e) (nomap : ∀ {e}, T e → G.proxy e ≠ .tensormap) :
    P.Exchange G full empty l T age := by
  refine ⟨?_,?_,?_,fun tx ty xl yl wr wr' eq => .inl (F.unique tx ty xl yl wr wr' eq)⟩
  · intro e tx hit wr
    obtain ⟨i,edge,_,ord,_,prior⟩ := F.produce tx hit wr
    exact ⟨⟨k,F.slot,fun a arr =>
      ⟨a,F.forward R nomap tx hit wr arr,.refl⟩⟩,fun pos => earlier R h ord edge (prior pos).2⟩
  · intro e ty hit rd
    obtain ⟨⟨q,wait,po⟩,j,hj,ret⟩ := F.consume ty hit rd
    have normal := tcgen05_read rd (plain ty rd)
    refine ⟨⟨q,wait,e,.single (enter R h wait po normal),.refl⟩,
      ⟨j,hj,?_⟩,⟨k,F.slot,?_⟩⟩
    · intro a arr
      obtain ⟨f,covers,load,back⟩ := ret a arr
      have pf : G.tcgen05 f = false := by
        rcases covers with ⟨_,_,_,_,ev,_⟩ | ⟨-,⟨_,_,_,ev⟩,-⟩ <;> simp [tcgen05,ev]
      exact ⟨f,Forwards.cross (fun tx => .of (nomap ty) (nomap tx) (.inl ⟨covers,(path_plain load (.inl normal) pf).reach⟩))
        (fun tx _ => .inr (F.localCTA ty tx)),
        .single (path_plain back (.inl pf) (R.arr_plain arr))⟩
    intro a arr
    obtain ⟨x,tx,xl,wr,eq⟩ := F.source arr
    have ne : x ≠ e := fun he => plain ty rd (he ▸ wr)
    exact ⟨a,⟨x,tx,wr,xl,ne,F.forward R nomap tx xl wr (eq.symm ▸ arr)⟩,.refl⟩
  · intro e tx xl wr
    by_cases pos : 0 < age e
    · obtain ⟨_,edge,_,ord,_,prior⟩ := F.produce tx xl wr
      exact .inl (earlier R h ord edge (prior pos).1)
    exact .inr fun _ _ _ lt => (pos (Nat.zero_lt_of_lt lt)).elim

/-- Recover the logical generation of *any* responder observed
by an ordinary read, even when the response is a vector. -/
theorem seen (plain : ∀ {e}, T e → G.Reads e → ¬G.Writes e) (nomap : ∀ {e}, T e → G.proxy e ≠ .tensormap)
    (ty : T y) (yn : ¬G.IsInit y) (nc : ¬G.IsNc y)
    (cover : ∀ v, G.Writes v → G.In v l → ¬G.IsInit v → T v)
    (rf : G.rf x l y) : T x ∧ age x = age y := by
  obtain ⟨_,rd,_,hit⟩ := h.wf.rf_wf _ _ _ rf
  obtain ⟨⟨q,wait,_⟩,_⟩ := F.consume ty hit rd
  obtain ⟨_,arr,_⟩ := ((R.good h q).wait wait).reached _ (Nat.lt_succ_self _) _ F.slot
  obtain ⟨z,tz,zl,wr,eq⟩ := F.source arr
  obtain ⟨_,⟨_,issued⟩,_⟩ := F.produce tz zl wr
  have ni : ¬G.IsInit z := by rintro ⟨_,_,init⟩; simp [Exec.issueOf,init] at issued
  have ne : z ≠ y := fun he => plain ty rd (he ▸ wr)
  have same := (F.exchange R h plain nomap).current R h tz ty zl hit wr rd ni yn nc ne eq cover
    (fun _ w a tv same _ => F.unique tv tz a zl w wr same)
  cases h.wf.rf_unique _ _ _ _ rf same
  exact ⟨tz,eq⟩

end Bulk

end Lachesis.Exec.Protocol.Plan
