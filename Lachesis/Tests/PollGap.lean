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
  | meeting (n : Nat)
  | barrier (b : BarId)
  | round (n : Nat)
  deriving Inhabited, DecidableEq

/-- A location and the CTA that holds it. -/
abbrev L := Bool × Loc

def hand : L := (true,.byte 0)

/-- The peer of the allocator, and of any byte, is CTA `true`'s allocator; of any other location, its place in
CTA `true`. -/
def pair : Pair L where
  peer
    | (_,.allocator) | (_,.byte _) => some (true,.allocator)
    | (_,l) => some (true,l)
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
  alloc := some (false,.allocator)
  pair := some pair
  bar b := (false,.barrier b)
  round n := (false,.round n)
  meet n := (t,.meeting n)
  mapa a q := if q = 0 then some a else none
  locate
    | .sp .shared, _, a => some (false,.byte a)
    | .sp .tmem, _, a => some (false,.cell a)
    | _, _, _ => none

/-- The program `ca76c30f76` proved safe: each thread in a CTA of its own, every shared byte starting at 1
(byte 8 of CTA `false` an mbarrier, which nothing uses), both allocators empty. -/
def exampleProgram : Prog Bool Bool Bool L Unit where
  env := lane
  cta := id
  clu := id
  init
    | (false,.byte 8) => .mbar (MbState.fresh 1)
    | (_,.byte _) => .num 1
    | (_,.allocator) => .tmem TmemState.init
    | (_,.barrier _) => .bar ⟨[], 0, (0, none), 0⟩
    | (_,.meeting _) | (_,.round _) => .arrived 0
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

/-- The grant's choice. -/
structure Inputs where
  mt : Meet
  left : Val
  base : Nat
  contents : Val
  arrive : Val
  wait : Val
  right : Val
  pickup : Bool

def dst : List L := [(false,.byte 0),(false,.byte 1),(false,.byte 2),(false,.byte 3)]

def update (p : Bool) (b : Nat) (v : Val) : Ev L :=
  .acc ⟨[(p,.allocator)],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩

def arrival (m : Nat) (v : Val) : Ev L := .acc ⟨[(false,.meeting m)],.rmw .weak .rendezvousArrive none v⟩

def count (m n : Nat) (v : Val) : Ev L := .acc ⟨[(false,.meeting m)],.read .weak (.wait (.reached n)) v⟩

def ready : Ev L :=
  .acc ⟨[hand],.read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) (.num 0)⟩

/-- The leader's stages: the meeting, both grants, the cells, the hand-over wait, the put, the address, the
optional second wait and the closing meeting. -/
def record (s : TState Unit) (x : Inputs) : StepOut L :=
  ⟨[[meetEv (lane false) s (Nat.pair 512 0) x.mt.1, arrival s.meets x.mt.2.1],
    [count s.meets 1 x.mt.2.2],
    [update false x.base x.left],
    [update true x.base x.right],
    [.acc ⟨both (unitCols * x.base),.rmw .weak (.alloc x.base 16) none x.contents⟩],
    [ready],
    [.acc ⟨[hand],.write (.strong .relaxed .cluster) (x.base + 1)⟩],
    [.acc ⟨dst,.write .weak (unitCols * x.base)⟩]] ++
    (if x.pickup then [[ready]] else []) ++
    [[arrival s.meets x.arrive],[count s.meets 2 x.wait]],[]⟩

def rejected (s : TState Unit) (ins : Offers) : StepOut L := ⟨[[meetEv (lane false) s (Nat.pair 512 0) ins]],[]⟩

/-- The grant's step: none unless the base fits both allocators' values, else the record, or the rejection
where the meeting's checks fail. -/
theorem step_eq (s : TState Unit) (x : Inputs) :
    Instr.step (lane false) s request (x.mt,x.left,x.base,x.contents,x.arrive,x.wait,x.right,x.pickup) =
      if x.left.fits x.base 16 && x.right.fits x.base 16 then
        some (if MeetOk s x.mt.1 && ArgOk (Nat.pair 512 0) x.mt.1 then
          (record s x, { s with pc := s.pc + 1, meets := s.meets + 1 })
        else (rejected s x.mt.1, { s with fault := true }))
      else none := by
  have ha : (lane false).alloc = some (false,.allocator) := rfl
  have hb : (lane false).bytes (.sp .shared) 4 4 0 = some dst := rfl
  have hp : (lane false).pair = some pair := rfl
  have rank : (lane false).rank (lane false).window = some 0 := rfl
  have peers : (lane false).peers = 1 := by decide
  have hl : (lane false).leads = true := by decide
  have peer : pair.peer (false,.allocator) = some (true,.allocator) := rfl
  cases x with
  | mk mt l b u a w r pickup =>
    cases pickup <;> by_cases h : l.fits b 16 ∧ r.fits b 16 <;>
      by_cases ok : MeetOk s mt.1 ∧ ArgOk (Nat.pair 512 0) mt.1 <;>
      simp [request,Instr.step,TState.val,show nUnits 512 = some 16 from rfl,
        ha,hb,hp,rank,Env.sides,tcStep,hl,peer,h,span,across,Front.mapM_some_self,
        meetStep,Instr.mask,full,ok,peers,syncEvs,record,arrival,count,update,ready,both,unitCols,
        show pair.hand = hand from rfl,show (lane false).meet = (fun n => (false,.meeting n)) from rfl] <;> rfl

theorem shape {s z : TState Unit} {r : StepOut L} (hv : Valid (lane false) s r z) :
    (∃ x, r = record s x) ∨ ∃ ins, r = rejected s ins := by
  have line : (lane false).code[s.pc]? = some (none,request) := by
    cases hp : s.pc with
    | zero => rfl
    | succ n =>
      unfold Valid at hv
      rw [hp] at hv
      exact hv.elim
  obtain ⟨⟨mt,v,b,u,w,w',pv,blk⟩, h⟩ := valid_line line hv
  rw [step_eq s ⟨mt,v,b,u,w,w',pv,blk⟩] at h
  split at h
  · split at h
    · cases h
      exact .inl ⟨_,rfl⟩
    · cases h
      exact .inr ⟨_,rfl⟩
  · cases h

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
    obtain ⟨⟨u,v,x,m⟩,h⟩ := valid_line (i := poll) (by rw [hp]; rfl) hv
    simp only [poll,Instr.step,TState.val,show (lane true).bytes (.sp .shared) 1 1 0 = some [(false,.byte 0)] from rfl,
      show Cond.loop (lane true) s () [(.setp .ne 8 false, (), [.reg (), .imm 1])] () false = some test from rfl,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.bind_eq_some_iff,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,hz,rfl,rfl⟩ := h
    simp [iter,runBody,TState.val,TState.set,Option.bind_eq_some_iff] at hz
    obtain ⟨_,rfl⟩ := hz
    exact ⟨rfl,by simp [TState.adv,hp],u,v,rfl⟩
  | 1 =>
    obtain ⟨_,h⟩ := valid_line (i := .trap) (by rw [hp]; rfl) hv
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
  · rcases shape hv with ⟨x,rfl⟩ | ⟨ins,rfl⟩
    · refine ⟨rfl,fun a ha => ?_⟩
      cases hp : x.pickup <;> simp [record,hp,meetEv,arrival,count,update,ready] at ha
      · rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        exacts [single _,single _,single _,single _,wide _,single _,single _,bytes4,single _,single _]
      · rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        exacts [single _,single _,single _,single _,wide _,single _,single _,bytes4,single _,single _,single _]
    · exact ⟨rfl,fun a ha => by simp [rejected,meetEv] at ha⟩
  · obtain ⟨_,_,u,v,rfl⟩ := poll_step hv
    refine ⟨rfl,fun a ha => ?_⟩
    simp [ret,last] at ha
    rcases ha with rfl|rfl <;> exact single _

private theorem allocator {l : L} (h : Allocator exampleProgram l) : l = (false,.allocator) ∨ l = (true,.allocator) := by
  obtain ⟨t,a,ha,h⟩ := h
  obtain rfl : a = (false,.allocator) := (Option.some.inj ha).symm
  rcases h with h | ⟨p,hp,h⟩
  · exact .inl h
  obtain rfl : p = pair := (Option.some.inj hp).symm
  exact .inr (Option.some.inj h).symm

theorem fit : Fit exampleProgram := by
  refine {
    launch := fun t => by simp only [exampleProgram,lane,Option.elim]; cases t <;> decide
    fails := .inl ⟨0,rfl⟩
    places := fun _ _ h _ => h
    meets := fun t u n m => by simp [exampleProgram,lane,Warp,and_comm]
    fresh := fun t _ => by cases t <;> rfl
    shared := fun t u w => by obtain rfl : t = u := w.1; exact ⟨rfl,rfl,rfl,rfl⟩
    barriers := fun _ _ => ⟨rfl,fun _ _ _ => rfl⟩
    counts := ?_
    words := ⟨fun _ _ => ⟨rfl,fun ⟨_,_,h⟩ => by cases h⟩,fun _ _ => ⟨rfl,fun ⟨_,_,h⟩ => by cases h⟩,?_⟩
    locate := ?_
    widths := fun _ _ _ _ hv => ⟨fun _ h _ => ((records hv).2 _ h).1,by simp [(records hv).1]⟩
    nodup := fun _ _ _ _ hv => ⟨fun _ h _ => ((records hv).2 _ h).2,by simp [(records hv).1]⟩
    polls := ?_
    syncs := fun t _ _ _ _ mem => by cases t <;> simp [exampleProgram,lane,request,poll] at mem
    aligned := ?_
    allocators := fun l h => by
      rcases allocator h with rfl|rfl <;> exact ⟨⟨_,rfl⟩,fun ⟨_,_,h⟩ => by cases h⟩
    cells := fun t _ _ _ _ _ _ _ => ⟨_,span t _ _,fun p hp => by
      obtain rfl : pair = p := Option.some.inj hp
      exact Option.isSome_iff_exists.mpr ⟨_,across _ _⟩⟩
    pairs := ?_
    maps := ⟨fun t _ _ _ mem => by cases t <;> simp [exampleProgram,lane,request,poll] at mem,
      fun _ _ _ _ _ _ hv _ hu => by rw [(records hv).1] at hu; cases hu⟩ }
  · intro t u j g b x wait _ h
    have mem := List.mem_of_getElem? h
    cases t <;> simp [exampleProgram,lane,request,poll] at mem
  · rintro l (h|⟨_,_,rfl⟩)
    · rcases allocator h with rfl|rfl <;> rfl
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
