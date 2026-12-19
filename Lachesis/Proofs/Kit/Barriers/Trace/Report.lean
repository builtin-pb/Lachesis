import Proofs.Kit.Barriers.Trace.Chart

/-!
# Local evidence of emission

Inspect just the record of a single instruction. The positions below
index the model's own and unit lists. The execution witnessing them may
be only a prefix, so its event name function need not be surjective.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog

/-- Location of a send in a single record, by performer, stage or
unit, then event number. -/
structure Entry where
  perf : Perf
  row : Nat
  col : Nat

def Entry.name {Th L : Type} (z : Entry) (t : Th) (n : Nat) : Name Th L :=
  match z.perf with
  | .thread => .own t n z.row z.col
  | .unit => .unit t n z.row z.col

variable {L : Type}

/-- Only the event at the given position must have this shape.
Other events, including all the data transferred, can vary. -/
inductive Sends (r : StepOut L) (fp : List L) (u : Upd) : Entry → Prop
  | own {k j sc ret v}
      (he : (r.own[k]?).bind (·[j]?) =
        some (.acc ⟨fp,.rmw (.strong (.relaxed,.release) sc) u ret v⟩))
      (nr : match ret with | some (.wait _) => False | _ => True) : Sends r fp u ⟨.thread,k,j⟩
  | signal {i j op v}
      (issue : (r.own[0]?).bind (·[i]?) = some (.issue op))
      (he : (r.unit[i]?).bind (·[j]?) = some (.signal fp u v)) : Sends r fp u ⟨.unit,i,j⟩

def contribution : Upd → Prop
  | .mb .. | .mbInc | .bar .. => True
  | _ => False

def phaseTest : Cond → Prop
  | .parity _ | .past _ => True
  | _ => False

/-- Either a prefix of a parity loop with a blocking acquire, or
a named sync. The latter also names a preceding own arrival. -/
structure ReadsAt (r : StepOut L) (fp : List L) (t : Option Bool) (z : Entry) (v : ReadAt L) : Prop where
  byte : v.fp = fp
  present : (r.own[v.stage]?).bind (·[0]?) = some (.acc ⟨v.fp,v.access⟩)
  ifBit : ∀ b, t = some b → v.test = .parity b ∧ ∃ k j : Nat, ∃ sc u, k < v.stage ∧
    (r.own[k]?).bind (·[j]?) = some (.acc ⟨fp,.read (.strong .relaxed sc) (.test (.parity b)) u⟩)
  ifNamed : t = none → ∃ k j sc m size weight u, z = ⟨.thread,k,j⟩ ∧ k < v.stage ∧
    (r.own[k]?).bind (·[j]?) = some (.acc ⟨fp,
      .rmw (.strong (.relaxed,.release) sc) (.bar (m, none) 0 size weight) none u⟩) ∧ v.test = .past u.phase

/-- The single-destination class has at most one arrival or completion
per instruction. An entry or read not used by the record is immaterial. -/
structure Emits (r : StepOut L) (atWord : LocalWord → List L) (ps : List Pulse)
    (z : Entry) (v : ReadAt L) : Prop where
  initializes : ∀ b n, .init b n ∈ ps → ∃ c : MbCount, c.val = n ∧
    r = ⟨[[.acc ⟨atWord (.mb b),.fresh c⟩]],[]⟩
  fresh : ∀ {k j : Nat} {fp c}, (r.own[k]?).bind (·[j]?) = some (.acc ⟨fp,.fresh c⟩) →
    ∃ b, .init b c.val ∈ ps
  probes : ∀ {k j : Nat} {fp s bit y},
    (r.own[k]?).bind (·[j]?) = some (.acc ⟨fp,.read s (.test (.parity bit)) y⟩) →
    ∃ w, .wait w (some bit) ∈ ps ∧ fp = atWord w ∧ s = .strong .relaxed v.scope
  sends : ∀ w u, .post w u ∈ ps → Sends r (atWord w) u z
  reads : ∀ w t, .wait w t ∈ ps → ReadsAt r (atWord w) t z v
  own : ∀ {k j fp s u b y}, (r.own[k]?).bind (·[j]?) = some (.acc ⟨fp,.rmw s u b y⟩) →
    contribution u → z = ⟨.thread,k,j⟩ ∧ ∃ w, .post w u ∈ ps
  unit : ∀ {i j fp s u b y}, (r.unit[i]?).bind (·[j]?) = some ⟨fp,.rmw s u b y⟩ →
    contribution u → z = ⟨.unit,i,j⟩ ∧ ∃ w, .post w u ∈ ps
  waits : ∀ {k j : Nat} {fp s b y}, (r.own[k]?).bind (·[j]?) = some (.acc ⟨fp,.read s (.wait b) y⟩) →
    phaseTest b → k = v.stage ∧ fp = v.fp ∧ Op.read s (.wait b) y = v.access ∧
      ∃ w t, .wait w t ∈ ps

variable {Th Cta Clu R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}
  {r : StepOut L} {t : Th} {n : Nat} {a : E} {z : Entry} {u : Upd} {fp : List L}
  (hn : ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name))

include hn

theorem Sends.event (h : Sends r fp u z) (hr : (runs t)[n]? = some r)
    (ha : name a = z.name t n) :
    Update G a u ∧ Chart.Source G t n a ∧ G.fp a = fp := by
  cases h with
  | @own k j sc ret v he nr =>
    have hm : ownAt runs t n k j = some (.acc ⟨fp,.rmw (.strong (.relaxed,.release) sc) u ret v⟩) := by
      rw [ownAt,hr,Option.bind_some]; exact he
    have hm' := Prog.ev_own hn (show name a = .own t n k j from ha) hm
    exact ⟨⟨.thread,sc,ret,v,by rw [Exec.acc?,hm']; rfl,by cases ret with
        | none => trivial
        | some x => cases x <;> trivial⟩,
      ⟨a,k,_,hm',.inl rfl⟩,by rw [Exec.fp,hm']; rfl⟩
  | @signal i j op v issue he =>
    change name a = .unit t n i j at ha
    cases h' : G.ev a with
    | unit b m =>
      obtain ⟨t',n',i',j',r',y,hn',hr',hy,hb,hm⟩ := Prog.unit_name hn h'
      rw [ha] at hn'
      cases hn'
      rw [hr] at hr'
      cases hr'
      rw [he] at hy
      cases hy
      have eq : m = .signal fp u v := by
        rcases m with ⟨l,o⟩
        cases o <;> simp [Access.signal,Op.mapR] at hm ⊢
        exact hm
      subst m
      have iss : ownAt runs t n 0 i = some (.issue op) := by
        rw [ownAt,hr,Option.bind_some]; exact issue
      exact ⟨⟨.unit,.cluster,none,v,by rw [Exec.acc?,h']; rfl,trivial⟩,
        ⟨b,0,_,Prog.ev_own hn hb iss,.inr (by rw [Exec.issueOf,h'])⟩,by rw [Exec.fp,h']; rfl⟩
    | _ =>
      have := hn a
      simp only [ha,evAt,hr,Option.bind_some,he,Option.map_some,h',Event.mapE] at this
      cases this

/-- A real contribution in the execution under consideration. This is
what must be recorded even when the thread runs extend beyond a stall. -/
def Needed (G : Exec (ids Th Cta Clu L) E) (name : E → Name Th L) (t : Th) (n : Nat) : Prop :=
  ∃ a u k j, G.upd? a = some u ∧ contribution u ∧
    (name a = .own t n k j ∨ name a = .unit t n k j)

/-- Invert a real update by its model name. Only its local record
is used to recognize it and place it on a lane. -/
theorem event_record (hu : G.upd? a = some u)
    {atWord : Th → LocalWord → List L} {ps : Th → Nat → List Pulse}
    {entry : Th → Nat → Entry} {read : Th → Nat → ReadAt L}
    (classify : ∀ t n r, (runs t)[n]? = some r → Needed G name t n → Emits r (atWord t) (ps t n) (entry t n) (read t n))
    (hc : contribution u) :
    ∃ t n w, n < (runs t).length ∧ Needed G name t n ∧ .post w u ∈ ps t n ∧ name a = (entry t n).name t n := by
  have actual := hu
  cases he : G.ev a with
  | init => simp [Exec.upd?,Exec.acc?,he] at hu
  | own t rec k e =>
    obtain ⟨n,j,_,he',hr⟩ := Prog.own_name hn he
    cases e with
    | acc h =>
      obtain ⟨fp,o⟩ := h
      cases o <;> simp [Exec.upd?,Exec.acc?,he,Op.mapR] at hu
      subst u
      obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp hr
      have need : Needed G name t n := ⟨_,_,_,_,actual,hc,.inl he'⟩
      obtain ⟨eq,w,hw⟩ := (classify t n r hr need).own hit hc
      exact ⟨t,n,w,(List.getElem?_eq_some_iff.mp hr).1,need,hw,by rw [eq]; exact he'⟩
    | _ => simp [Exec.upd?,Exec.acc?,he] at hu
  | unit i h =>
    obtain ⟨t,n,k,j,r,⟨fp,o⟩,he',hr,hit,_,hm⟩ := Prog.unit_name hn he
    obtain ⟨fp',o'⟩ := h
    cases o' <;> simp [Exec.upd?,Exec.acc?,he] at hu
    subst u
    cases o <;> simp [Op.mapR] at hm
    obtain ⟨_,_,rfl,_⟩ := hm
    have need : Needed G name t n := ⟨_,_,_,_,actual,hc,.inr he'⟩
    obtain ⟨eq,w,hw⟩ := (classify t n r hr need).unit hit hc
    exact ⟨t,n,w,(List.getElem?_eq_some_iff.mp hr).1,need,hw,by rw [eq]; exact he'⟩

end Lachesis.Flow.Barriers

/-!
## Obtaining a chart from the records of a run

The partial inverse of the execution's event names handles both
unissued records and events absent in an admitted restriction.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog

section
variable {Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]

def Includes {runs : Th → List (StepOut L)} (G : Exec (ids Th Cta Clu L) E) (name : E → Name Th L) (limit : Th → Nat) : Prop :=
  ∀ t n, n < (runs t).length → Needed G name t n → n < limit t

end

structure Report (Th L : Type) where
  limit : Th → Nat
  atWord : Th → LocalWord → List L
  pulses : Th → Nat → List Pulse
  entry : Th → Nat → Entry
  read : Th → Nat → ReadAt L

namespace Report

variable {Q Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {G : Exec (ids Th Cta Clu L) E}
  (f : Report Th L) (runs : Th → List (StepOut L))
  (use : Th → List (Nat × Pulse)) (name : E → Name Th L) (th : Nat → Nat → Th) (win : Nat → Nat)

structure Valid (G : Exec (ids Th Cta Clu L) E) : Prop where
  bound : ∀ t, f.limit t ≤ (runs t).length
  includes : Includes (runs := runs) G name f.limit
  emits : ∀ t n r, (runs t)[n]? = some r → n < f.limit t →
    Emits r (f.atWord t) (f.pulses t n) (f.entry t n) (f.read t n)

def marks (t : Th) :=
  (List.range' 0 (f.limit t)).flatMap fun n => (signals (f.pulses t n)).map (n,·)

noncomputable def chart : Chart Th L E where
  thread := th
  winner := win
  marks a i := use (th a i)
  post t n := by
    classical
    exact if h : ∃ e, name e = (f.entry t n).name t n then some h.choose else none
  acquire := f.read

variable {f runs use name th win} {t : Th} {n : Nat} {a : E} {p : Pulse}
  {w : LocalWord} {u : Upd} {c : Crew Q} {code : EventList}

omit [DecidableEq Th] [DecidableEq L] [Inhabited L] in
theorem mem : (n,p) ∈ f.marks t ↔ n < f.limit t ∧ p ∈ signals (f.pulses t n) := by
  simp [marks,List.mem_range']

theorem checked (hf : f.Valid runs name G) (hm : (n,p) ∈ f.marks t) :
    ∃ r, (runs t)[n]? = some r ∧ p ∈ f.pulses t n ∧
      Emits r (f.atWord t) (f.pulses t n) (f.entry t n) (f.read t n) := by
  obtain ⟨hi,hp⟩ := mem.mp hm
  have hr := List.getElem?_eq_getElem (hi.trans_le (hf.bound t))
  exact ⟨_,hr,(List.mem_filter.mp hp).1,hf.emits _ _ _ hr hi⟩

variable (hf : f.Valid runs name G) (inj : Function.Injective name)
  (hn : ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name))

omit [DecidableEq Th] [DecidableEq L] [Inhabited L] in
include inj in
theorem post_iff : (f.chart use name th win).post t n = some a ↔ name a = (f.entry t n).name t n := by
  simp only [chart]
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ h.choose_spec,fun he => inj (h.choose_spec.trans he.symm)⟩
  · rename_i h
    exact ⟨by simp,fun he => (h ⟨a,he⟩).elim⟩

include hf inj hn

theorem signal (hm : (n,.post w u) ∈ f.marks t)
    (hp : (f.chart use name th win).post t n = some a) :
    Update G a u ∧ Chart.Source G t n a ∧ G.fp a = f.atWord t w := by
  obtain ⟨_,hr,hs,rec⟩ := checked hf hm
  exact (rec.sends _ _ hs).event hn hr ((post_iff inj).mp hp)

theorem namedPost (hm : (n,.wait w none) ∈ f.marks t)
    (earlier : ∀ {k j y m}, (f.read t n).test = .past m → k < (f.read t n).stage → ownAt runs t n k j = some y →
      ∃ a, G.ev a = .own t (t,n) k y) :
    ∃ a, (f.chart use name th win).post t n = some a ∧
      (f.read t n).test = .past (G.rv a).phase ∧
      ∃ k fp, ∃ o : Op Empty .thread, k < (f.read t n).stage ∧ G.ev a = .own t (t,n) k (.acc ⟨fp,o⟩) := by
  obtain ⟨_,hr,hw,rec⟩ := checked hf hm
  obtain ⟨k,j,sc,m,size,weight,v,_,lt,hv,ht⟩ := (rec.reads _ _ hw).ifNamed rfl
  have hit : ownAt runs t n k j = some (.acc ⟨f.atWord t w,
      .rmw (.strong (.relaxed,.release) sc) (.bar (m, none) 0 size weight) none v⟩) := by
    rw [ownAt,hr,Option.bind_some]; exact hv
  obtain ⟨a,ha'⟩ := earlier ht lt hit
  obtain ⟨n',j',eq,hn',hr'⟩ := Prog.own_name hn ha'
  cases eq
  rw [ownAt,hr,Option.bind_some] at hr'
  have loc := (rec.own hr' trivial).1
  refine ⟨a,(post_iff inj).mpr (by rw [loc]; exact hn'),?_,_,_,_,lt,ha'⟩
  simpa [Exec.rv,Exec.acc?,ha',Op.rv?] using ht

theorem named (B : Exec.Protocol.Prefix P runs G) (ha : G.Admitted)
    (hm : (n,.wait w none) ∈ f.marks t) {b}
    (he : (f.chart use name th win).present G t n b) :
    ∃ a, (f.chart use name th win).post t n = some a ∧ G.Cause a b ∧
      (f.read t n).test = .past (G.rv a).phase := by
  let read := f.read t n
  change G.ev b = .own t (t,n) read.stage (.acc ⟨read.fp,read.access⟩) at he
  obtain ⟨a,hp,hv,_,_,_,lt,ha'⟩ := namedPost (use := use) (th := th) (win := win)
    hf inj hn hm (fun ht lt hit => B.earlier he
      (by simp [Exec.obj,Exec.acc?,he,ReadAt.access,Op.obj,Cond.obj]; rw [show read.test = _ from ht])
      (by simp [Exec.Reads,Exec.acc?,he,ReadAt.access,Op.reads]) (.inr ⟨rfl,lt⟩) hit)
  exact ⟨a,hp,ha.base_cause (B.events.access_order ha' he (.inr ⟨rfl,lt⟩)).base (Exec.proxy_own ha') (Exec.proxy_own he),hv⟩

theorem reads (B : Exec.Protocol.Prefix P runs G) (ha : G.Admitted)
    (winner : ∀ r, r < c.roles → win r < c.size r)
    (distinct : ∀ {r s i j}, r < c.roles → s < c.roles → i < c.size r → j < c.size s →
      th r i = th s j → r = s ∧ i = j)
    (within : ∀ t, use t ⊆ f.marks t)
    (lane : ∀ {r i}, r < c.roles → i < c.size r →
      Observed (use (th r i)) (code.flatMap (c.portion win r i))) :
    (f.chart use name th win).Reads c code runs G := by
  refine ⟨winner,distinct,lane,?_,?_,?_⟩
  · intro r i n w u a hm hp
    obtain ⟨upd,hs,_⟩ := signal hf inj hn (within _ hm) hp
    exact ⟨upd,hs⟩
  · intro r i n w t hm
    obtain ⟨_,hr,hw,rec⟩ := checked hf (within _ hm)
    have hw' := rec.reads _ _ hw
    exact ⟨by simp only [chart,ownAt,hr,Option.bind_some]; exact hw'.present,fun _ h => (hw'.ifBit _ h).1⟩
  · intro r i n w b hm he
    exact named hf inj hn B ha (within _ hm) he

theorem contributes {J : Type} (part : J → Nat → Nat → Th) (wins : J → Nat → Nat)
    (cover : ∀ t, ∃ j r i, r < c.roles ∧ i < c.size r ∧ part j r i = t)
    (hu : G.upd? a = some u) (hc : contribution u)
    (retained : ∀ t n w, G.fp a = f.atWord t w →
      (n,.post w u) ∈ f.marks t → (n,.post w u) ∈ use t) :
    ∃ j, (f.chart use name (part j) (wins j)).supplies c a := by
  obtain ⟨t,n,w,hn',need,hp,he⟩ := event_record hn hu (fun t n r hr use =>
    hf.emits t n r hr (hf.includes t n (List.getElem?_eq_some_iff.mp hr).1 use)) hc
  obtain ⟨j,r,i,hr,hi,rfl⟩ := cover t
  have hm : (n,.post w u) ∈ f.marks (part j r i) := mem.mpr ⟨hf.includes _ _ hn' need,List.mem_filter.mpr ⟨hp,rfl⟩⟩
  have post : (f.chart use name (part j) (wins j)).post (part j r i) n = some a :=
    (post_iff inj).mpr he
  have fp := (signal hf inj hn hm post).2.2
  exact ⟨j,r,i,n,w,u,hr,hi,retained _ _ _ fp hm,post⟩

end Report

end Lachesis.Flow.Barriers

/-! ## Only phase updates can be announced in a checked projection -/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

variable {Q : Type} {c : Crew Q} {win : Nat → Nat} {code : EventList}
  {T : List (Stamp LocalWord Nat)} {mode : LocalWord → Mode}
  {w : LocalWord} {i n a : Nat} {u : Upd}

theorem contribution_upd (m : Mode) (k : Nat) : contribution (m.upd k) := by
  cases m <;> cases k <;> trivial

theorem Crew.Indexed.contributes (D : c.Indexed win code mode T)
    (ha : a < c.roles) (hi : i < c.size a)
    {v} (h : Observed v (code.flatMap (c.portion win a i))) (mem : (n,.post w u) ∈ v) :
    contribution u := by
  obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp mem
  have he := h.get hm
  obtain ⟨x,hx,rfl,hp,j,hj,rfl⟩ := D.from_post ha hi he
  have update := D.cert.update hx (Stamp.covers.left hp)
  have := Option.some.inj (he.symm.trans (D.sending hx hi update hj))
  obtain ⟨rfl,rfl⟩ := Pulse.post.inj this
  exact contribution_upd ..

end Lachesis.Flow.Barriers
