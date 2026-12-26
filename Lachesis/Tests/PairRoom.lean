import Tools.Runner
import Tools.Cert
import Front.Litmus
import Proofs.Kit.Step

/-! A pair's allocation needs one range free in both CTAs, in the step and at a stop.

`litmus/tcgen05/paired-alloc-256-complementary-holes-no-rescue.litmus` hangs in the model: `Sample.full_stop` in
`Tests.PairRoom.Hang`, and `hangs` there for the program cut after the third request (`text`). The checker finds that
hang and cannot certify it, since its program trims the cells of the grants and frees. Here are the lines of the two
programs, the states their pair's word can hold, and three small certificates of a request at a stop. -/

namespace Lachesis.PairRoom

open Front

set_option maxHeartbeats 800000

/-- The litmus test `litmus/tcgen05/paired-alloc-256-complementary-holes-no-rescue.litmus` cut after the third request:
the late frees, the third cluster barrier and the address read are dropped, so the request is the second warps' last step. -/
def text : String := "name Paired 256-column request from complementary holes, cut after the request
records as litmus/tcgen05/paired-alloc-256-complementary-holes-no-rescue.litmus
status unrun
expect unseen
grid 2
cluster 2
block 64
local .shared .align 4 .b32 sAB;
local .shared .align 4 .b32 sC;
thread 0 0
  barrier.cluster.arrive;
  barrier.cluster.wait;
  tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [sAB], 256;
  tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [sAB], 256;
  barrier.cluster.arrive;
  barrier.cluster.wait;
  tcgen05.dealloc.cta_group::2.sync.aligned.b32 0, 256;
thread 0 32
  barrier.cluster.arrive;
  barrier.cluster.wait;
  barrier.cluster.arrive;
  barrier.cluster.wait;
  tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [sC], 256;
thread 1 0
  barrier.cluster.arrive;
  barrier.cluster.wait;
  tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [sAB], 256;
  tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [sAB], 256;
  barrier.cluster.arrive;
  barrier.cluster.wait;
  tcgen05.dealloc.cta_group::2.sync.aligned.b32 256, 256;
thread 1 32
  barrier.cluster.arrive;
  barrier.cluster.wait;
  barrier.cluster.arrive;
  barrier.cluster.wait;
  tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [sC], 256;
"

/-- The checker reaches the complementary stall with a one-program bound, stopping at the hang.
The search trims unused cells, so this is a test of the search. -/
theorem finds_hang : (Runner.testOf text).toOption.any (fun T =>
    (Id.run (Runner.searchOf T 400 1 (need := (·.hangs)))).hangs) := by native_decide

/-- The launch's clusters: one cluster of the grid's two CTAs. -/
def K : Clusters := ⟨(2, 1, 1), (2, 1, 1)⟩

private theorem passed {α : Type} {p : Prop} [Decidable p] {x y : Except String α} {r : α}
    (h : (if p then x else y) = .ok r) (hx : x ≠ .ok r) : y = .ok r := by
  split at h
  · exact (hx h).elim
  · exact h

/-- A litmus file with no `alias` line gives each thread its layout's addresses. -/
theorem litmus_thread_layout {src : String} {d : LitmusRead} {t : Thr}
    (hd : readLitmus src = .ok d) (hl : d.L.aliases = []) (ht : t ∈ d.d.threads) :
    t.env.locate = d.V.locateIn d.d.clusters t.cta t.env.tid ∧
    t.env.meet = Loc.meet t.cta (t.env.tid / 32) ∧
    t.env.round = Loc.cround (d.d.clusters.clu t.cta) ∧
    ∀ p, t.env.pair = some p → p = pairOf d.d.clusters t.cta ∧ t.env.alloc = some (.alloc (evenCta d.d.clusters t.cta) 2) := by
  unfold readLitmus at hd
  simp only [bind, Except.bind, pure, Except.pure] at hd
  repeat' first | contradiction | split at hd | replace hd := passed hd (by intro h; cases h)
  all_goals
    simp only [Except.ok.injEq] at hd
    subst d
    obtain ⟨⟨⟨c, tid⟩, entry⟩, _, rfl⟩ := List.mem_map.mp ht
    cases entry
    all_goals
      refine ⟨?_, rfl, rfl, ?_⟩
      · dsimp only at hl
        simp only [startAfter, threadEnv, ite_true, ite_false, Bool.false_eq_true]
        funext w al n
        rw [hl]
        simp only [List.zipIdx_nil, List.filter_nil, List.map_nil]
        cases h : Vars.locateIn .. <;> [rfl; (rename_i l; cases l <;> (try rfl); rename_i p _; cases p <;> rfl)]
      intro p hp
      simp only [threadEnv, startAfter, reduceIte, Bool.false_eq_true] at hp ⊢
      split at hp
      · rename_i paired
        exact ⟨(Option.some.inj hp).symm, by simp [paired]⟩
      · cases hp

inductive Line where
  | arrive | wait | alloc (dst : Nat) | free (base : Nat) | exit
  deriving DecidableEq

def Line.instr : Line → Instr Reg
  | .arrive => .cluArrive .release
  | .wait => .cluWait
  | .alloc dst => .alloc (.shared dst) (.imm 256)
  | .free base => .dealloc (.imm base) (.imm 256)
  | .exit => .exit

/-- The state a line leads to where its meeting's checks hold. -/
def Line.next (env : Env Reg Loc) (s : TState Reg) : Line → TState Reg
  | .exit => { s with pc := env.code.length }
  | .arrive | .wait => { s with clu := s.clu + 1, meets := s.meets + 1 }.adv
  | _ => { s with meets := s.meets + 1 }.adv

/-- The record of a line whose meeting's checks failed. -/
def Rejected (env : Env Reg Loc) (s : TState Reg) (r : StepOut Loc) : Prop :=
  ∃ x ins, (MeetOk s ins && ArgOk x ins) = false ∧ r = ⟨[[meetEv env s full x ins], [.fail]], []⟩

/-- **A line's step** leads where `next` says, or its meeting is rejected and the thread goes one meeting on. -/
theorem Line.step {env : Env Reg Loc} {s z : TState Reg} {r : StepOut Loc} {told : Told} {pick : Pick} (l : Line)
    (h : Instr.step env s told pick l.instr = some (r, z)) :
    z = l.next env s ∨ Rejected env s r ∧ z = { s with meets := s.meets + 1 }.adv := by
  cases l with
  | exit => cases Option.some.inj h; exact .inl rfl
  | arrive | wait =>
    simp only [Line.instr, Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    rcases meetStep_cases h with ⟨-, -, rfl⟩ | ⟨bad, rfl, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨⟨_, _, by rw [(Bool.and_true _).symm.trans bad]; rfl, rfl⟩, rfl⟩
  | alloc =>
    simp only [Line.instr, Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h
    obtain ⟨_, -, ⟨-, -, rfl⟩ | ⟨bad, rfl, rfl⟩⟩ := tcStep_cases h
    exacts [.inl rfl, .inr ⟨⟨_, _, bad, rfl⟩, rfl⟩]
  | free =>
    simp only [Line.instr, Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, _, -, h⟩ := h
    obtain ⟨_, -, ⟨-, -, rfl⟩ | ⟨bad, rfl, rfl⟩⟩ := tcStep_cases h
    exacts [.inl rfl, .inr ⟨⟨_, _, bad, rfl⟩, rfl⟩]

/-! ## The pair's word -/

/-- Both blocks held, one freed, the other freed. -/
def fullState : TmemState := ⟨(TmemState.init.sizes.set 0 8).set 8 8, 8⟩

def lowHole : TmemState := { fullState with sizes := fullState.sizes.set 0 0 }

def highHole : TmemState := { fullState with sizes := fullState.sizes.set 8 0 }

/-- The pair's word before any grant, and after one at base `b`. -/
def fresh : Val := .tmem [.init, .init]

def once (b : Nat) : Val := .tmem [⟨TmemState.init.sizes.set b 8, 8⟩, ⟨TmemState.init.sizes.set b 8, 8⟩]

/-- What it can hold from the second grant on: each CTA full or with the hole its own free made. -/
def shut : List Val := [.tmem [fullState, fullState], .tmem [lowHole, fullState], .tmem [fullState, highHole], .tmem [lowHole, highHole]]

/-- The first grant takes either half, and the second the other. -/
theorem second_grant {a b : Nat} (first : fresh.fits a 8) (second : (once a).fits b 8) :
    ((Upd.alloc b 8).eval (once a)).getD (once a) ∈ shut := by
  have bound {x : Nat} {t : TmemState} (h : t.fits x 8) : x < 9 := by
    simp only [TmemState.fits, Bool.and_eq_true, decide_eq_true_eq, allocUnits, tmemCols, unitCols] at h
    omega
  have all : ∀ a b : Fin 9, fresh.fits a 8 → (once a).fits b 8 →
      ((Upd.alloc b 8).eval (once a)).getD (once a) ∈ shut := by decide
  exact all ⟨a, bound (List.all_eq_true.1 first _ (.head _))⟩ ⟨b, bound (List.all_eq_true.1 second _ (.head _))⟩ first second

/-- Neither CTA's free gives the pair room for the third request, nor do both. -/
theorem shut_closed : ∀ v ∈ shut, (Cond.room 8).eval v = some false ∧
    ∀ c < 2, ((Upd.dealloc c (256 * c) 8).eval v).getD v ∈ shut := by decide

end Lachesis.PairRoom

namespace Lachesis.PairRoom.Cut

open Front

/-! ## A paired request stopped after its rendezvous

One lane in the even CTA requests 32 columns. The odd CTA has the upper
half free, and the even CTA the lower half, or the upper half too. -/

def request : Instr Reg := .alloc (.imm 0) (.imm 32)

/-- The address goes to four shared bytes. For this small check the cells of each CTA all name
one place. In the last example the first grant reads the initial unheld value there. -/
def lane : Env Reg Loc where
  code := [(none, request)]
  tid := 0
  locate
    | .sp .shared, _, a => some (.byte "dst" (some (0, none)) a)
    | .sp .tmem, _, _ => some (.cell 0 0 0)
    | _, _, _ => none
  mapa a q := if q = 0 then some a else none
  wgLanes := 1
  ctaSize := 32
  cluSize := 1
  leader := fun _ => 0
  policy := cachePolicies.contains
  bar := Loc.bar 0
  round := Loc.cround 0
  meet := Loc.meet 0 0
  alloc := some (.alloc 0 2)
  pair := some (pairOf K 0)

def P (word : List TmemState) : Prog (Fin 1) Nat Nat Loc Reg where
  env _ := lane
  cta _ := 0
  clu := K.clu
  init
    | .alloc .. => .tmem word
    | l => l.init (fun _ _ => .leftover) (fun _ _ => .leftover)
  space := Vars.spaceOf ⟨[]⟩
  home := Loc.home
  answer _ := some none

def ins : Offers := fun q => if q = 0 then some ⟨0, Nat.pair 32 0⟩ else none

/-- The request's step, told the value `word` of the allocators, taking base 0. -/
def take (ins : Offers) (word : Val) : LaterPick Reg :=
  .inl (⟨fun j => [.arrived 0, .arrived 1, word, .leftover, .unheld, .arrived 1, .arrived 2].getD j .leftover,
    fun _ _ => .leftover, ins⟩, .all)

/-- The lane arrives on the empty word and reads its own arrival. -/
def w : Cert.Witness (Fin 1) Loc Reg where
  steps _ := [take ins .leftover]
  rf := [(.init (.meet 0 0 full 0), .meet 0 0 full 0, .own 0 0 0 1),
    (.own 0 0 0 1, .meet 0 0 full 0, .own 0 0 1 0)]
  co := [(.init (.meet 0 0 full 0), .own 0 0 0 1)]
  sc := []

/-- All initial values, the meeting, the arrival and its wait. -/
def done : List (Name (Fin 1) Loc) :=
  (w.xs (Cert.runsIn (w.tab (P [lowHole, highHole])))).locs.map Name.init ++
    [.own 0 0 0 0, .own 0 0 0 1, .own 0 0 1 0]

/-- The request hangs, though each CTA has room for 32 columns. -/
theorem hangs : (P [lowHole, highHole]).Hangs :=
  Cert.hangs_of (w := w) (done := done) (vals := [(.own 0 0 2 0, .tmem [lowHole, highHole])]) (by native_decide)

/-- With both upper halves free the same certificate fails: base 8 fits, though the stopped step took base 0. -/
theorem common : w.hangs (P [highHole, highHole]) done [(.own 0 0 2 0, .tmem [highHole, highHole])] = false := by native_decide

/-! ## Two requests by one warp

One unpaired lane allocates the last unit. Its next request of the same size waits with the first one done. -/

private def lastFree : TmemState := ⟨0 :: List.replicate (allocUnits - 1) 1, 1⟩

private def twice : Prog (Fin 1) Nat Nat Loc Reg := { P [lastFree] with
  env := fun _ => { lane with pair := none, code := [(none, request), (none, request)] } }

private def repeatGrant : Cert.Witness (Fin 1) Loc Reg where
  steps _ := [take ins (.tmem [lastFree]), take (fun q => if q = 0 then some ⟨1, Nat.pair 32 0⟩ else none) .leftover]
  rf := w.rf ++ [(.init (.alloc 0 2), .alloc 0 2, .own 0 0 2 0),
    (.init (.cell 0 0 0), .cell 0 0 0, .own 0 0 3 0),
    (.own 0 0 0 1, .meet 0 0 full 0, .own 0 0 5 0), (.own 0 0 5 0, .meet 0 0 full 0, .own 0 0 6 0),
    (.init (.meet 0 0 full 1), .meet 0 0 full 1, .own 0 1 0 1), (.own 0 1 0 1, .meet 0 0 full 1, .own 0 1 1 0)]
  co := w.co ++ [(.init (.alloc 0 2), .own 0 0 2 0), (.init (.cell 0 0 0), .own 0 0 3 0),
    (.init (.meet 0 0 full 0), .own 0 0 5 0), (.own 0 0 0 1, .own 0 0 5 0), (.init (.meet 0 0 full 1), .own 0 1 0 1)]
    ++ (List.range 4).map fun i => (.init (.byte "dst" (some (0, none)) i), .own 0 0 4 0)
  sc := []

private def past : List (Name (Fin 1) Loc) :=
  (repeatGrant.xs (Cert.runsIn (repeatGrant.tab twice))).locs.map Name.init ++
    [.own 0 0 0 0, .own 0 0 0 1, .own 0 0 1 0, .own 0 0 2 0, .own 0 0 3 0, .own 0 0 4 0,
     .own 0 0 5 0, .own 0 0 6 0, .own 0 1 0 0, .own 0 1 0 1, .own 0 1 1 0]

theorem second_waits : twice.Hangs :=
  Cert.hangs_of (w := repeatGrant) (done := past)
    (vals := [(.own 0 1 2 0, (Upd.eval (.alloc 0 1) (.tmem [lastFree])).getD .leftover)]) (by native_decide)

#print axioms hangs
#print axioms second_waits

end Lachesis.PairRoom.Cut
