import Proofs.Exist.Theorem
import Proofs.Kit.Realizable.Front.LayoutTile

/-!
# A poll that a stalled paired grant leaves waiting

Thread `false` makes a paired grant of all 512 columns. The hand-over byte starts full, so its wait never
passes and the grant never finishes. Thread `true` polls the first byte of the grant's destination, which
starts at 1, until it is not 1, and then traps.

Commit `ca76c30f76` proved this program `Prog.Safe`, when the leader wrote its address before the hand-over
wait: every stall had the address, so the poll could read it and pass. Now the leader writes its address after
the wait (`Instr.step`'s `.alloc`), so a stall need not have it, and there the poll waits. The program meets
`Exist.Fit`, so if it were safe it would have a complete run (`Exist.realizable_of_safe`); but the poll's thread
never exits. So the program is not safe (`notSafe`).
-/

namespace Lachesis.PollGap

open Exist

inductive Loc
  | allocator
  | byte (a : Nat)
  | cell (a : Nat)
  | meeting (m n : Nat)
  | barrier (b : BarId)
  | round (n : Nat)
  deriving Inhabited, DecidableEq

/-- A location and the CTA that holds it. -/
abbrev L := Bool × Loc

def hand : L := (true,.byte 0)

/-- A location's peer is its place in CTA `true`. -/
def pair : Pair L where
  peer l := some (true,l.2)
  hand := hand

/-- A paired grant of 512 columns, its address stored at shared byte 0. -/
def request : Instr Unit := .alloc (.imm 0) (.imm 512)

/-- Wait until shared byte 0 is not 1. -/
def poll : Instr Unit := .spin .weak (.sp .shared) 1 () (.imm 0) [(.setp .ne 8 false, (), [.reg (), .imm 1])] () false

def lane (t : Bool) : Env Unit L where
  code := if t then [(none,poll),(none,.trap)] else [(none,request)]
  tid := 0
  wgLanes := 1
  ctaSize := 32
  cluSize := 1
  leader := fun _ => 0
  policy := cachePolicies.contains
  alloc := some (false,.allocator)
  pair := some pair
  bar b := (false,.barrier b)
  round n := (false,.round n)
  meet m n := (t,.meeting m n)
  mapa a q := if q = 0 then some a else none
  locate
    | .sp .shared, _, a => some (false,.byte a)
    | .sp .tmem, _, a => some (false,.cell a)
    | _, _, _ => none

/-- The program `ca76c30f76` proved safe: each thread in a CTA of its own, every shared byte starting at 1
(byte 8 of CTA `false` an mbarrier, which nothing uses), the pair's allocators empty. -/
def exampleProgram : Prog Bool Bool Bool L Unit where
  env := lane
  cta := id
  clu := id
  init
    | (false,.byte 8) => .mbar (MbState.fresh 1)
    | (_,.byte _) => .num 1
    | (_,.allocator) => .tmem [TmemState.init, TmemState.init]
    | (_,.barrier _) => .bar ⟨[], 0, (0, none), 0⟩
    | (_,.meeting ..) | (_,.round _) => .arrived 0
    | (_,.cell _) => .unheld
  space
    | (_,.byte _) => .shared
    | (_,.cell _) => .tmem
    | _ => .res
  home := Prod.fst
  answer _ := some none

/-! ## The grant's step -/

private def cells (side : Bool) (a n : Nat) : List L :=
  ((List.range tmemLanes).flatMap fun r => (List.range n).map (tmemAt a r)).map fun i => (side,Loc.cell i)

def both (a : Nat) : List L := cells false a 512 ++ cells true a 512

theorem span (t : Bool) (a n : Nat) : (lane t).span a tmemLanes n = some (cells false a n) :=
  Front.mapM_some (g := fun i => (false,Loc.cell i)) fun _ _ => rfl

theorem across (a n : Nat) : (cells false a n).mapM pair.peer = some (cells true a n) := by
  unfold cells
  rw [List.mapM_map]
  exact Front.mapM_some (g := fun i => (true,Loc.cell i)) fun _ _ => rfl

private theorem cell_only {p a n l} (h : l ∈ cells p a n) : ∃ i, l = (p,Loc.cell i) := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨i,rfl⟩

private theorem distinct (a : Nat) : (both a).Nodup := by
  have nd (p : Bool) : (cells p a 512).Nodup := by
    have inj : Function.Injective (fun i => (p,Loc.cell i)) :=
      fun _ _ h => Loc.cell.inj (Prod.mk.inj h).2
    unfold cells
    apply List.Nodup.map inj
    apply Lachesis.Realizable.Layout.grid List.nodup_range List.nodup_range
    intro r hr i hi s hs j hj ne
    simp only [List.mem_range,tmemLanes] at hr hi hs hj
    have e := not_not.mp ne
    simp only [tmemAt,Nat.add_assoc] at e
    have hm := Nat.ModEq.add_left_cancel' a (n := 2 ^ 32)
      (a := 2 ^ 16 * r + i) (b := 2 ^ 16 * s + j) e
    simp only [Nat.ModEq,Nat.reducePow] at hm
    exact ⟨by omega, by omega⟩
  refine List.nodup_append.mpr ⟨nd _,nd _,?_⟩
  rintro l hl _ hl' rfl
  obtain ⟨_,rfl⟩ := cell_only hl
  obtain ⟨_,e⟩ := cell_only hl'
  cases e

def dst : List L := [(false,.byte 0),(false,.byte 1),(false,.byte 2),(false,.byte 3)]

def update (b : Nat) (v : Val) : Ev L :=
  .acc ⟨[(false,.allocator)],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩

def arrival (m : Nat) (v : Val) : Ev L := .acc ⟨[(false,.meeting full m)],.rmw .weak .rendezvousArrive none v⟩

def count (m n : Nat) (v : Val) : Ev L := .acc ⟨[(false,.meeting full m)],.read .weak (.wait (.reached n)) v⟩

def ready (v : Val) : Ev L :=
  .acc ⟨[hand],.read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) v⟩

/-- The leader's stages: the meeting, the grant, the cells, the hand-over wait, the put, the address, the
optional second wait and the closing meeting. -/
def record (s : TState Unit) (told : Told) (pick : Pick) : StepOut L :=
  let b := pick.num 0
  ⟨[[meetEv (lane false) s full (Nat.pair 512 0) told.ins, arrival s.meets (told.own 0)],
    [count s.meets 1 (told.own 1)],
    [update b (told.own 2)],
    [.acc ⟨both (unitCols * b),.rmw .weak (.alloc b 16) none (told.own 4)⟩],
    [ready (told.own 7)],
    [.acc ⟨[hand],.write (.strong .relaxed .cluster) (b + 1)⟩],
    [.acc ⟨dst,.write .weak (unitCols * b)⟩]] ++
    (if pick.num 1 = 0 then [] else [[ready (told.own 8)]]) ++
    [[arrival s.meets (told.own 5)],[count s.meets 2 (told.own 6)]],[]⟩

def rejected (s : TState Unit) (ins : Offers) : StepOut L := ⟨[[meetEv (lane false) s full (Nat.pair 512 0) ins],[.fail]],[]⟩

/-- The base picked is free in what the grant read, or nothing is. -/
def Fits (told : Told) (pick : Pick) : Prop := (Cond.room 16).eval (told.own 2) = some true → (told.own 2).fits (pick.num 0) 16
instance (told : Told) (pick : Pick) : Decidable (Fits told pick) := by unfold Fits; infer_instance

/-- The grant's step: the record, or the rejection where the meeting's checks fail. -/
theorem step_eq (s : TState Unit) (told : Told) (pick : Pick) :
    Instr.step (lane false) s told pick request =
      if ¬Fits told pick then none else some (if MeetOk s told.ins && ArgOk (Nat.pair 512 0) told.ins then record s told pick else rejected s told.ins,
        { s with pc := s.pc + 1, meets := s.meets + 1 }) := by
  have ha : (lane false).alloc = some (false,.allocator) := rfl
  have hb : (lane false).bytes (.sp .shared) 4 4 0 = some dst := rfl
  have hp : (lane false).pair = some pair := rfl
  have rank : (lane false).rank (lane false).window = some 0 := rfl
  have peers : (lane false).peers full = 1 := by decide
  have hl : (lane false).leads = true := by decide
  have all : full % 4294967296 = full := rfl
  have named : full.testBit (lane false).lane = true := full_names _
  have side : (lane false).side = 0 := by decide
  by_cases f : Fits told pick <;> by_cases h : pick.num 1 = 0 <;>
    by_cases ok : MeetOk s told.ins ∧ ArgOk (Nat.pair 512 0) told.ins <;>
    simp [request,Instr.step,TState.val,show nUnits 512 = some 16 from rfl,
      ha,hb,hp,rank,Env.sides,side,tcStep,hl,h,f,show ((Cond.room 16).eval (told.own 2) = some true → (told.own 2).fits (pick.num 0) 16) = Fits told pick from rfl,span,across,Front.mapM_some_self,List.zipIdx_cons,
      meetStep,TState.past,TState.adv,Instr.holds,Instr.dsts,Instr.mask,all,named,ok,peers,syncEvs,record,arrival,count,update,ready,both,unitCols,
      show pair.hand = hand from rfl,show (lane false).meet = (fun m n => (false,.meeting m n)) from rfl] <;> first | rfl | exact ⟨rfl,rfl⟩ | exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem shape {s z : TState Unit} {r : StepOut L} (hv : Valid (lane false) s r z) :
    (∃ told pick, r = record s told pick) ∨ ∃ ins, r = rejected s ins := by
  have line : (lane false).code[s.pc]? = some (none,request) := by
    cases hp : s.pc with
    | zero => rfl
    | succ n =>
      unfold Valid at hv
      rw [hp] at hv
      exact hv.elim
  obtain ⟨told,pick,h⟩ := valid_line line hv
  rw [step_eq] at h
  split at h
  · cases h
  cases h
  split
  · exact .inl ⟨_,_,rfl⟩
  · exact .inr ⟨_,rfl⟩

/-! ## The poll's step -/

/-- The poll leaves on any byte but 1. -/
def test : Cond := .exits [(.setp .ne 8 false, 0, [.reg 0, .imm 1])] 0 false

def ret (u : Val) : Ev L := .acc ⟨[(false,.byte 0)],.read .weak (.test test) u⟩

def last (v : Val) : Ev L := .acc ⟨[(false,.byte 0)],.read .weak (.wait test) v⟩

/-- The poll is one step from line 0 to line 1, where the trap has none. -/
theorem poll_step {s z : TState Unit} {r : StepOut L} (hv : Valid (lane true) s r z) :
    s.pc = 0 ∧ z.pc = 1 ∧ ∃ u v, r = ⟨[[ret u],[last v]],[]⟩ := by
  match hp : s.pc with
  | 0 =>
    obtain ⟨told,_,h⟩ := valid_line (i := poll) (by rw [hp]; rfl) hv
    simp only [poll,Instr.step,TState.val,show (lane true).bytes (.sp .shared) 1 1 0 = some [(false,.byte 0)] from rfl,
      show Cond.loop (lane true) s () [(.setp .ne 8 false, (), [.reg (), .imm 1])] () false = some test from rfl,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.bind_eq_some_iff,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,rfl,rfl⟩ := h
    exact ⟨rfl,by simp [iter,runBody,TState.val,TState.set,TState.adv,AluOp.arity,AluOp.unspec,hp],told.own 0,told.own 1,rfl⟩
  | 1 =>
    obtain ⟨_,_,h⟩ := valid_line (i := .trap) (by rw [hp]; rfl) hv
    cases h
  | n + 2 =>
    unfold Valid at hv
    rw [hp] at hv
    exact hv.elim

/-- The poll's thread never exits: its run stops before the poll or at the trap. -/
theorem never_exits {rs : List (StepOut L)} {s : TState Unit}
    (h : Run (lane true) (lane true).start rs s) : ¬Exited (lane true) s := by
  match rs, h with
  | [], h =>
    obtain rfl : s = (lane true).start := h
    intro e
    cases e
  | [_], ⟨y,hv,h⟩ =>
    obtain rfl : s = y := h
    unfold Exited
    rw [(poll_step hv).2.1]
    intro e
    cases e
  | _ :: _ :: _, ⟨_,hv,_,next,_⟩ =>
    exact absurd ((poll_step hv).2.1.symm.trans (poll_step next).1) (by decide)

/-! ## Fitness -/

private theorem single (l : L) : Uniform exampleProgram [l] ∧ [l].Nodup :=
  ⟨⟨_,fun _ h => by rw [List.mem_singleton.mp h]⟩,List.nodup_singleton _⟩

private theorem wide (a : Nat) : Uniform exampleProgram (both a) ∧ (both a).Nodup := by
  refine ⟨⟨32,fun l hl => ?_⟩,distinct a⟩
  rcases List.mem_append.mp hl with h | h <;> obtain ⟨_,rfl⟩ := cell_only h <;> rfl

private theorem bytes4 : Uniform exampleProgram dst ∧ dst.Nodup := by
  refine ⟨⟨8,fun l hl => ?_⟩,by decide⟩
  simp only [dst,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl <;> rfl

/-- Each access of a step has slices of one width and no location twice. -/
theorem records {t : Bool} {s z : TState Unit} {r : StepOut L} (hv : Valid (lane t) s r z) :
    r.unit = [] ∧ ∀ a, Ev.acc a ∈ r.own.flatten → Uniform exampleProgram a.fp ∧ a.fp.Nodup := by
  cases t
  · rcases shape hv with ⟨_,pick,rfl⟩ | ⟨ins,rfl⟩
    · refine ⟨rfl,fun a ha => ?_⟩
      by_cases hp : pick.num 1 = 0 <;> simp [record,hp,meetEv,arrival,count,update,ready] at ha
      · rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        exacts [single _,single _,single _,wide _,single _,single _,bytes4,single _,single _]
      · rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        exacts [single _,single _,single _,wide _,single _,single _,bytes4,single _,single _,single _]
    · exact ⟨rfl,fun a ha => by simp [rejected,meetEv] at ha⟩
  · obtain ⟨_,_,u,v,rfl⟩ := poll_step hv
    refine ⟨rfl,fun a ha => ?_⟩
    simp [ret,last] at ha
    rcases ha with rfl|rfl <;> exact single _

private theorem allocator {l : L} (h : Allocator exampleProgram l) : l = (false,.allocator) := by
  obtain ⟨t,h⟩ := h
  exact (Option.some.inj h).symm

theorem fit : Fit exampleProgram := by
  refine {
    launch := fun t => by simp only [exampleProgram,lane,Option.elim]; cases t <;> decide
    fails := .inl ⟨0,rfl⟩
    places := fun _ _ h _ => h
    meets := fun t u μ ν n m => by simp [exampleProgram,lane,Warp]; tauto
    fresh := fun t _ _ => by cases t <;> rfl
    shared := fun t u w => by obtain rfl : t = u := w.1; exact ⟨rfl,rfl,rfl,rfl⟩
    barriers := fun _ _ => ⟨rfl,fun _ _ _ => rfl⟩
    counts := ?_
    words := ⟨fun _ _ _ => ⟨rfl,fun ⟨_,_,h⟩ => by cases h⟩,fun _ _ => ⟨rfl,fun ⟨_,_,h⟩ => by cases h⟩,?_⟩
    locate := ?_
    widths := fun _ _ _ _ hv => ⟨fun _ h _ => ((records hv).2 _ h).1,by simp [(records hv).1]⟩
    nodup := fun _ _ _ _ hv => ⟨fun _ h _ => ((records hv).2 _ h).2,by simp [(records hv).1]⟩
    polls := ?_
    syncs := fun t _ _ _ _ mem => by cases t <;> simp [exampleProgram,lane,request,poll] at mem
    aligned := ?_
    allocators := fun l h => by
      obtain rfl := allocator h; exact ⟨⟨_,rfl⟩,fun ⟨_,_,h⟩ => by cases h⟩
    cells := fun t _ _ _ _ _ _ _ => ⟨_,span t _ _,fun p hp => by
      obtain rfl : pair = p := Option.some.inj hp
      exact Option.isSome_iff_exists.mpr ⟨_,across _ _⟩⟩
    pairs := ?_
    maps := fun _ _ _ _ _ _ t _ _ => ⟨fun _ _ _ line => by
        have mem := List.mem_of_getElem? line
        cases t <;> simp [exampleProgram,lane,request,poll] at mem,
      fun _ _ hv _ hu => by rw [(records hv).1] at hu; cases hu⟩ }
  · intro t u j g b x wait _ h
    have mem := List.mem_of_getElem? h
    cases t <;> simp [exampleProgram,lane,request,poll] at mem
  · rintro l (h|⟨_,_,rfl⟩)
    · obtain rfl := allocator h; rfl
    · rfl
  · intro t w n l h
    cases w with
    | sp sp => cases sp <;> cases h <;> simp [exampleProgram]
    | _ => cases h
  · intro t g i h
    cases t <;> simp [exampleProgram,lane] at h
    · obtain ⟨rfl,rfl⟩ := h
      trivial
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · refine ⟨fun x fp h l hl => ?_,by decide⟩
        rw [show (exampleProgram.env true).bytes (.sp .shared) 1 1 x = some [(false,.byte x)] from rfl] at h
        cases h
        rw [List.mem_singleton.mp hl]
        simp [exampleProgram]
      · trivial
  · intro t g sem w k d a xs body p pos h
    cases t <;> simp [exampleProgram,lane,request,poll] at h
  · intro t p hp
    obtain rfl : pair = p := Option.some.inj hp
    refine ⟨rfl,fun u w n => ?_⟩
    cases w with
    | sp sp => cases sp <;> simp [exampleProgram,lane,pair,hand]
    | _ => simp [exampleProgram,lane]

/-! ## Not safe -/

/-- No run completes: the poll's thread never exits, and no request cancels its cluster. -/
theorem notReal : ¬Realizable exampleProgram := by
  rintro ⟨rs,hc,-⟩
  obtain ⟨s,hs,ended | ⟨_,_,_,_,_,answer⟩⟩ := hc true
  · exact never_exits hs ended
  · cases answer

/-- Not safe: the leader can stall waiting for the hand-over byte to empty before it writes its address, and the
poll then waits forever. The proof needs only that a safe program meeting `Exist.Fit` has a complete run, which
`notReal` excludes. -/
theorem notSafe : ¬exampleProgram.Safe := fun safe => notReal (realizable_of_safe fit safe)

#print axioms fit
#print axioms notReal
#print axioms notSafe

end Lachesis.PollGap
