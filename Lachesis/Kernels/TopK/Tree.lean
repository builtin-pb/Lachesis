import Kernels.TopK.Host
import Proofs.Kit.Phased
import Proofs.Kit.Lines
import Proofs.Kit.Copy
import Proofs.Kit.Ordinary
import Proofs.Kit.Warp.Lanes

/-! # What a thread issues against a tree of actions

`Tree` is what a thread does as it depends on what it is told: an action, and what follows each answer to it. The addresses are numbers, looked up only when the action is judged. A line that fails is one way for its action to go: the thread goes on with any answer (`Did.ldNot`). `Sim` says of a state that whatever its thread issues from there follows the tree, for `l` steps, with few quiet records (`Qb`) between two nodes of the tree. `Sim.follow` turns what a thread issued into a path of the tree (`Path`).
-/

namespace Lachesis.TopK
open Front

abbrev Fp := List Loc
abbrev Rec := StepOut Loc

inductive Act
  /-- `n` words of `w` bytes from address `a` on; stores of the words `vs`; one word added to or exchanged in shared memory. -/
  | ld (sp : Win) (w n a : Nat)
  | st (sp : Win) (w a : Nat) (vs : List Nat)
  | atom (op : AtomOp) (a v : Nat)
  /-- A warp's meeting at a line: each lane offers `arg`, and is answered `f` of the offers. -/
  | coll (site arg : Nat) (f : Offers → Option Nat)
  | bar (site : Nat)
  /-- The cluster's barrier: the arrival, and the wait. -/
  | arr (site : Nat)
  | await (site : Nat)
  /-- An mbarrier for `n` arrivals; an arrival with `tx` bytes to come; the bulk copy; the wait for the phase of parity `p`. -/
  | mbInit (a n : Nat)
  | expect (a n tx : Nat)
  | copy (dst src n mb : Nat)
  | poll (a p : Nat)
  /-- A number that the computation leaves open. -/
  | pick (o : AluOp) (vs : List Nat)
  /-- The address `a` in the block of rank `r`. -/
  | mapa (a r : Nat)

def Act.meets : Act → Nat | .coll .. | .bar _ | .arr _ | .await _ => 1 | _ => 0
def Act.clus : Act → Nat | .arr _ | .await _ => 1 | _ => 0

/-- `tau` stands before each round of a loop. -/
inductive Tree
  | done
  | more
  | tau (T : Tree)
  | act (a : Act) (K : List Nat → Tree)

/-- The most quiet records between two nodes. -/
def Qb : Nat := 4000

/-! ## Records -/

section
variable (e : Env Reg Loc)

def failRec : Rec := ⟨[[.fail]], []⟩

/-- What a meeting is told: the lanes' offers, what its arrival read and its wait. -/
abbrev Meet := Offers × Val × Val
abbrev _root_.Lachesis.Told.meet (told : Told) : Meet := (told.ins, told.own 0, told.own 1)

/-- A warp meeting's record: the meeting and the arrival, then the wait. -/
def meetRec (m site arg : Nat) (mt : Meet) : Rec :=
  ⟨[[.meet (e.meet full m) { site, arg } mt.1, .acc ⟨[e.meet full m], .rmw .weak .rendezvousArrive none mt.2.1⟩],
    [.acc ⟨[e.meet full m], .read .weak (.wait (.reached (e.peers full))) mt.2.2⟩]], []⟩

/-- The two halves of the cluster's barrier in round `n`. -/
def arrRec (m n site : Nat) (mt : Meet) (u : Val) : Rec :=
  ⟨(meetRec e m site 0 mt).own ++ [[.acc ⟨[e.round n], .rmw (.strong (.relaxed, .release) .cluster) .rendezvousArrive none u⟩]], []⟩
def awaitRec (m n site : Nat) (mt : Meet) (u : Val) : Rec :=
  ⟨(meetRec e m site 0 mt).own ++ [[.acc ⟨[e.round n], .read (.strong .acquire .cluster) (.wait (.reached e.cluSize)) u⟩]], []⟩

/-- Record `r` is action `a`'s, the `m`-th meeting if it is one, in the thread's round `c / 2` of the cluster's barrier, answered by `ans`. -/
inductive Did (m c : Nat) : Act → List Nat → Rec → Prop
  | ld {sp w n a fps} {cs : List (Val × Nat)} (he : e.elems sp w n a = some fps) (hl : cs.length = n) (hc : ∀ c ∈ cs, Loaded w c.1 c.2) :
      Did m c (.ld sp w n a) (cs.map (·.2)) ⟨[(fps.zip cs).map fun (l, v, _) => .acc ⟨l, .read .weak .ret v⟩], []⟩
  | ldNot {sp w n a ans} (he : e.elems sp w n a = none) (hl : ans.length = n) : Did m c (.ld sp w n a) ans failRec
  | st {sp w a vs fps} (he : e.elems sp w vs.length a = some fps) : Did m c (.st sp w a vs) [] ⟨[(fps.zip vs).map fun (l, x) => .acc ⟨l, .write .weak (x % 2 ^ (8 * w))⟩], []⟩
  | stNot {sp w a vs} (he : e.elems sp w vs.length a = none) : Did m c (.st sp w a vs) [] failRec
  | atom {op a n fp v x} (he : e.bytes (.sp .shared) 4 4 a = some fp) (hx : Loaded 4 v x) :
      Did m c (.atom op a n) [x] ⟨[[.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom op [n % 2 ^ 32] 4) (some .ret) v⟩]], []⟩
  | atomNot {op a n x} (he : e.bytes (.sp .shared) 4 4 a = none) : Did m c (.atom op a n) [x] failRec
  | coll {site arg f mt x} (hs : mt.1.all (·.site == site) = true) (ho : f mt.1 = some x) : Did m c (.coll site arg f) [x] (meetRec e m site arg mt)
  | bar {site ins u0 w0 u w} (hs : ins.all (·.site == site) = true) : Did m c (.bar site) [] (barRec e m site ins u0 w0 u w)
  | arr {site mt u} (hc : c % 2 = 0) (hs : mt.1.all (·.site == site) = true) : Did m c (.arr site) [] (arrRec e m (c / 2) site mt u)
  | await {site mt u} (hc : c % 2 = 1) (hs : mt.1.all (·.site == site) = true) : Did m c (.await site) [] (awaitRec e m (c / 2) site mt u)
  | mbInit {a n l k} (he : e.mbar (.sp .shared) a = some l) (hn : mbCount (n % 2 ^ 32) = some k) : Did m c (.mbInit a n) [] ⟨[[.acc ⟨l, .fresh k⟩]], []⟩
  | mbInitNot {a n} (he : e.mbar (.sp .shared) a = none ∨ mbCount (n % 2 ^ 32) = none) : Did m c (.mbInit a n) [] failRec
  | expect {a n tx l k v x} (he : e.mbar (.sp .shared) a = some l) (hn : mbCount (n % 2 ^ 32) = some k) :
      Did m c (.expect a n tx) [x] ⟨[[.acc ⟨l, .rmw (.strong (.relaxed, .relaxed) .cta) (.mb k.1 ((tx % 2 ^ 32 : Nat) : Int)) (some .ret) v⟩]], []⟩
  | expectNot {a n tx x} (he : e.mbar (.sp .shared) a = none ∨ mbCount (n % 2 ^ 32) = none) : Did m c (.expect a n tx) [x] failRec
  | copy {dst src n mb ls ld lm v w} (hls : e.bytes (.sp .global) 16 (n % 2 ^ 32) src = some ls) (hld : e.bytes (.sp .shared) 16 (n % 2 ^ 32) dst = some ld)
      (hlm : e.bytes (.sp .shared) 8 8 mb = some lm) : Did m c (.copy dst src n mb) [] (tileRec ls ld lm [] (n % 2 ^ 32) v w)
  | copyNot {dst src n mb} (he : ¬(n % 2 ^ 32 % 16 = 0 ∧ (e.bytes (.sp .global) 16 (n % 2 ^ 32) src).isSome ∧ (e.bytes (.sp .shared) 16 (n % 2 ^ 32) dst).isSome ∧ (e.bytes (.sp .shared) 8 8 mb).isSome)) :
      Did m c (.copy dst src n mb) [] failRec
  | poll {a p l v w} (he : e.mbar (.sp .shared) a = some l) :
      Did m c (.poll a p) [] ⟨[[.acc ⟨l, .read (.strong .relaxed .cta) (.test (.parity (Phase.parity.odd p))) v⟩], [.acc ⟨l, .read (.strong .acquire .cta) (.wait (.parity (Phase.parity.odd p))) w⟩]], []⟩
  | pollNot {a p} (he : e.mbar (.sp .shared) a = none) : Did m c (.poll a p) [] failRec
  | pick {o vs n} (h : o.gives vs n = true) : Did m c (.pick o vs) [n] ⟨[], []⟩
  | mapa {a r n} (h : e.mapa a r = some n) : Did m c (.mapa a r) [n] ⟨[], []⟩
  | mapaNot {a r n} (h : e.mapa a r = none) : Did m c (.mapa a r) [n] failRec

/-- Record `r` is a meeting that failed: a lane of the warp is at another line, or the lane asked for came with nothing. -/
inductive Bad (m : Nat) : Act → Rec → Prop
  | off {a site arg} {ins : Offers} (hs : ins.all (·.site == site) = false) (ha : (∃ f, a = .coll site arg f) ∨ (a = .bar site ∨ a = .arr site ∨ a = .await site) ∧ arg = 0) :
      Bad m a (StepOut.fail ⟨[[.meet (e.meet full m) { site, arg } ins]], []⟩)
  | lone {site arg f} {mt : Meet} (hs : mt.1.all (·.site == site) = true) (ho : f mt.1 = none) : Bad m (.coll site arg f) (meetRec e m site arg mt).fail
  | arg {site} {ins : Offers} (hs : ins.all (·.site == site) = true) (ha : ins.all (·.arg == 0) = false) : Bad m (.bar site) (StepOut.fail ⟨[[.meet (e.meet full m) { site, arg := 0 } ins]], []⟩)

/-- An event that no other thread minds: a read of the parameter, a fence, the exit. -/
def QuietEv : Ev Loc → Prop
  | .acc ⟨fp, .read .weak .ret _⟩ => fp ≠ [] ∧ ∀ l ∈ fp, ∃ b, l = .byte parameter.name none b
  | .fence (.proxy _) | .exit => True
  | _ => False

def Quiet (r : Rec) : Prop := r.unit = [] ∧ (r.own = [] ∨ ∃ xs, r.own = [xs] ∧ ∀ x ∈ xs, QuietEv x)

/-! ## The simulation -/

variable (Ok : TState Reg → Rec → Prop)

/-- What may follow the record of a meeting that failed. -/
def AfterBad (S : TState Reg → Tree → Prop) (K : List Nat → Tree) : Act → TState Reg → Prop
  | .coll .., z => ∃ x, S z (K [x])
  | .bar _, z => Exited e z
  | _, z => S z (K [])

/-- The halves of the cluster's barrier out of turn. -/
def Out (c : Nat) (a : Act) : Prop := (∃ s, a = .arr s) ∧ c % 2 = 1 ∨ (∃ s, a = .await s) ∧ c % 2 = 0

/-- The action `a` may fail, so that the thread's line there has no step. -/
def Stops (m c : Nat) (a : Act) : Prop := (∃ ans, Did e m c a ans failRec) ∨ Out c a

/-- Where a thread is that goes on no more: at the tree's end, or at an action that may fail. -/
inductive Rest (m c : Nat) : Tree → Prop
  | done : Rest m c .done
  | stop {a K} (h : Stops e m c a) : Rest m c (.act a K)
  | tau {T} (h : Rest m c T) : Rest m c (.tau T)

/-- One step, from which `S` holds with fewer quiet records to come. -/
def Body (S : Nat → TState Reg → Tree → Prop) (n : Nat) (s : TState Reg) (T : Tree) : Prop :=
  (T = .done ∧ Exited e s) ∨
    (¬Exited e s ∧ ∀ r z, Next e s r z → Ok s r →
      (Quiet r ∧ z.meets = s.meets ∧ z.clu = s.clu ∧ ∃ m, n = m + 1 ∧ S m z T) ∨
      ∃ a K, T = .act a K ∧ ((∃ ans, Did e s.meets s.clu a ans r ∧ z.meets = s.meets + a.meets ∧ z.clu = s.clu + a.clus ∧ S Qb z (K ans)) ∨
        (Out s.clu a ∧ r = failRec ∧ z.meets = s.meets ∧ z.clu = s.clu ∧ S Qb z (K [])) ∨
        (Bad e s.meets a r ∧ z.meets = s.meets + 1 ∧ z.clu = s.clu ∧ AfterBad e (S Qb) K a z)))

/-- `T0` is `T` without the rounds' marks before it, with `n0` quiet records to come. -/
inductive Strip : Nat → Tree → Nat → Tree → Prop
  | refl {n T} : Strip n T n T
  | tau {n T n0 T0} (h : Strip Qb T n0 T0) : Strip n (.tau T) n0 T0

def Sim : Nat → Nat → TState Reg → Tree → Prop
  | 0, _, _, _ => True
  | l + 1, n, s, T => ∃ n0 T0, Strip n T n0 T0 ∧ Body e Ok (Sim l) n0 s T0

variable {e Ok}

theorem AfterBad.mono {S S' : TState Reg → Tree → Prop} (h : ∀ s T, S s T → S' s T) {K a z} (hb : AfterBad e S K a z) : AfterBad e S' K a z := by
  cases a <;> first | exact hb | exact h _ _ hb | (obtain ⟨x, hx⟩ := hb; exact ⟨x, h _ _ hx⟩)

theorem Body.mono {S S' : Nat → TState Reg → Tree → Prop} (h : ∀ n s T, S n s T → S' n s T) (h' : ∀ n m s T, S n s T → n ≤ m → S m s T) {n m : Nat} {s : TState Reg} {T : Tree} (hb : Body e Ok S n s T) (hn : n ≤ m) : Body e Ok S' m s T := by
  rcases hb with h1 | ⟨hx, hb⟩
  · exact .inl h1
  · refine .inr ⟨hx, fun r z hv ho => ?_⟩
    rcases hb r z hv ho with ⟨h1, h2, h3, q, rfl, h4⟩ | ⟨a, K, hT, ⟨ans, h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩⟩
    · exact .inl ⟨h1, h2, h3, m - 1, by omega, h _ _ _ (h' _ _ _ _ h4 (by omega))⟩
    · exact .inr ⟨a, K, hT, .inl ⟨ans, h1, h2, h3, h _ _ _ h4⟩⟩
    · exact .inr ⟨a, K, hT, .inr (.inl ⟨h1, h2, h3, h4, h _ _ _ h5⟩)⟩
    · exact .inr ⟨a, K, hT, .inr (.inr ⟨h1, h2, h3, h4.mono (h _)⟩)⟩

theorem Strip.up {n m n0 : Nat} {T T0 : Tree} (h : Strip n T n0 T0) (hm : n ≤ m) : ∃ m0, n0 ≤ m0 ∧ Strip m T m0 T0 := by
  cases h with
  | refl => exact ⟨m, hm, .refl⟩
  | tau h => exact ⟨_, le_rfl, .tau h⟩

theorem Sim.up : ∀ {l n m : Nat} {s : TState Reg} {T : Tree}, Sim e Ok l n s T → n ≤ m → Sim e Ok l m s T
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, ⟨n0, T0, h1, h2⟩, hm => let ⟨m0, h3, h4⟩ := h1.up hm; ⟨m0, T0, h4, h2.mono (S := Sim e Ok _) (S' := Sim e Ok _) (fun _ _ _ h => h) (fun _ _ _ _ h hm => Sim.up h hm) h3⟩

theorem Sim.dn : ∀ {l n : Nat} {s : TState Reg} {T : Tree}, Sim e Ok (l + 1) n s T → Sim e Ok l n s T
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, _, ⟨n0, T0, h1, h2⟩ => ⟨n0, T0, h1, h2.mono (S := Sim e Ok (_ + 1)) (S' := Sim e Ok _) (fun _ _ _ h => Sim.dn h) (fun _ _ _ _ h hm => Sim.up h hm) le_rfl⟩

theorem Sim.low {l l' n : Nat} {s : TState Reg} {T : Tree} (h : Sim e Ok l n s T) (hl : l' ≤ l) : Sim e Ok l' n s T := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih h.dn

theorem Sim.mk {l n : Nat} {s : TState Reg} {T : Tree} (h : Body e Ok (Sim e Ok (l - 1)) n s T) : Sim e Ok l n s T := by
  cases l with
  | zero => trivial
  | succ l => exact ⟨_, _, .refl, h⟩

/-- A round of a loop. -/
theorem Sim.tau {l n : Nat} {s : TState Reg} {T : Tree} (h : Sim e Ok l Qb s T) : Sim e Ok l n s (.tau T) := by
  cases l with
  | zero => trivial
  | succ l => obtain ⟨n0, T0, h1, h2⟩ := h; exact ⟨n0, T0, .tau h1, h2⟩

/-! ## Paths -/

variable (e)

/-- The records `rs` go along the tree `T` to its rest `T'`, the thread having met `m` times and gone `c` halves of the cluster's barrier before; `n` quiet ones at most before the next node. -/
inductive Path : Nat → Tree → Nat → Nat → List Rec → Tree → Nat → Nat → Prop
  | nil {n T m c} : Path n T m c [] T m c
  | tau {n T m c rs T' m' c'} (p : Path Qb T m c rs T' m' c') : Path n (.tau T) m c rs T' m' c'
  | quiet {n T m c r rs T' m' c'} (h : Quiet r) (p : Path n T m c rs T' m' c') : Path (n + 1) T m c (r :: rs) T' m' c'
  | did {n a K m c ans r rs T' m' c'} (h : Did e m c a ans r) (p : Path Qb (K ans) (m + a.meets) (c + a.clus) rs T' m' c') : Path n (.act a K) m c (r :: rs) T' m' c'
  | out {n a K m c rs T' m' c'} (h : Out c a) (p : Path Qb (K []) m c rs T' m' c') : Path n (.act a K) m c (failRec :: rs) T' m' c'
  | badOn {n a K m c r x rs T' m' c'} (h : Bad e m a r) (ha : (∃ s g f, a = .coll s g f ∧ x.length = 1) ∨ ((∃ s, a = .arr s) ∨ ∃ s, a = .await s) ∧ x = []) (p : Path Qb (K x) (m + 1) c rs T' m' c') : Path n (.act a K) m c (r :: rs) T' m' c'
  | badBar {n site K m c r} (h : Bad e m (.bar site) r) : Path n (.act (.bar site) K) m c [r] .done (m + 1) c

variable {e}

/-- Consecutive steps on whose records `Ok` holds. -/
def IssuesP (e : Env Reg Loc) (Ok : TState Reg → Rec → Prop) : TState Reg → List Rec → TState Reg → Prop
  | s, [], z => z = s
  | s, r :: rs, z => ∃ y, Next e s r y ∧ Ok s r ∧ IssuesP e Ok y rs z

theorem exited_noNext {s z : TState Reg} {r : Rec} (hx : Exited e s) (h : Next e s r z) : False := by
  rcases h with h | h
  · unfold Valid at h; rw [show e.code[s.pc]? = none from hx] at h; exact h
  · exact h.noStep.1 hx

/-- **What a thread issues follows its tree**, where it issues fewer than `l` records; and where its line has no step the thread rests in the tree. -/
theorem Sim.follow (hok : ∀ {s r z}, Fails e s r z → Ok s r) : ∀ {rs : List Rec} {l n : Nat} {s z : TState Reg} {T : Tree}, Sim e Ok l n s T → IssuesP e Ok s rs z → rs.length < l →
    ∃ T' m' c', Path e n T s.meets s.clu rs T' m' c' ∧ ((∀ r y, ¬Valid e z r y) → Rest e m' c' T') := by
  intro rs l
  induction l generalizing rs with
  | zero => intro n s z T _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ l ih =>
    intro n s z T h hr hlt
    have key {n : Nat} {T : Tree} (h : Body e Ok (Sim e Ok l) n s T) : ∃ T' m' c', Path e n T s.meets s.clu rs T' m' c' ∧ ((∀ r y, ¬Valid e z r y) → Rest e m' c' T') := by
      rcases h with ⟨rfl, hx⟩ | ⟨hx, h⟩
      · cases rs with
        | nil => exact ⟨_, _, _, .nil, fun _ => .done⟩
        | cons r rs => obtain ⟨y, hv, -⟩ := hr; exact (exited_noNext hx hv).elim
      · cases rs with
        | nil =>
          obtain rfl : z = s := hr
          refine ⟨_, _, _, .nil, fun no => ?_⟩
          -- the line there fails, and the tree says how
          obtain ⟨⟨g, i⟩, line⟩ := Option.ne_none_iff_exists'.1 hx
          have F : Fails e z failRec (z.past e i .all) := .error .all line fun r b hb => no r b hb
          rcases h _ _ (.inr F) (hok F) with ⟨⟨-, hq | ⟨xs, hq, hq'⟩⟩, -⟩ | ⟨a, K, rfl, ⟨ans, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩⟩
          · cases hq
          · cases hq; exact (hq' _ (.head _)).elim
          · exact .stop (.inl ⟨ans, h1⟩)
          · exact .stop (.inr h1)
          · cases h1
        | cons r rs =>
          obtain ⟨y, hv, ho, hr⟩ := hr
          simp only [List.length_cons] at hlt
          rcases h r y hv ho with ⟨hq, h2, h3, q, rfl, h4⟩ | ⟨a, K, rfl, ⟨ans, h1, h2, h3, h4⟩ | ⟨h1, rfl, h2, h3, h4⟩ | ⟨h2, g1, g2, g3⟩⟩
          · obtain ⟨T', m', c', hp, hx⟩ := ih h4 hr (by omega)
            rw [h2, h3] at hp
            exact ⟨T', m', c', .quiet hq hp, hx⟩
          · obtain ⟨T', m', c', hp, hx⟩ := ih h4 hr (by omega)
            rw [h2, h3] at hp
            exact ⟨T', m', c', .did h1 hp, hx⟩
          · obtain ⟨T', m', c', hp, hx⟩ := ih h4 hr (by omega)
            rw [h2, h3] at hp
            exact ⟨T', m', c', .out h1 hp, hx⟩
          · have go {x : List Nat} (hx' : Sim e Ok l Qb y (K x)) (ha : (∃ s g f, a = .coll s g f ∧ x.length = 1) ∨ ((∃ s, a = .arr s) ∨ ∃ s, a = .await s) ∧ x = []) :
                ∃ T' m' c', Path e n (.act a K) s.meets s.clu (r :: rs) T' m' c' ∧ ((∀ r y, ¬Valid e z r y) → Rest e m' c' T') := by
              obtain ⟨T', m', c', hp, hx⟩ := ih hx' hr (by omega)
              rw [g1, g2] at hp
              exact ⟨T', m', c', .badOn h2 ha hp, hx⟩
            cases a with
            | coll site arg f => obtain ⟨x, hx'⟩ := g3; exact go hx' (.inl ⟨_, _, _, rfl, rfl⟩)
            | bar site =>
              cases rs with
              | nil => exact ⟨_, _, _, .badBar h2, fun _ => .done⟩
              | cons r' rs => obtain ⟨v, hv', -⟩ := hr; exact (exited_noNext g3 hv').elim
            | arr site => exact go g3 (.inr ⟨.inl ⟨_, rfl⟩, rfl⟩)
            | await site => exact go g3 (.inr ⟨.inr ⟨_, rfl⟩, rfl⟩)
            | _ => first | (cases h2; done) | (cases h2 with | off hs ha => simp at ha)
    obtain ⟨n0, T0, h1, h2⟩ := h
    obtain ⟨T', m', c', hp, hx⟩ := key h2
    refine ⟨T', m', c', ?_, hx⟩
    clear h2 hx key
    induction h1 with
    | refl => exact hp
    | tau _ ih => exact .tau (ih hp)
end
#print axioms Sim.follow
end Lachesis.TopK
