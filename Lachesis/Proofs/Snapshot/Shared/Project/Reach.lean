import Proofs.Snapshot.Shared.Project.Access
import Proofs.Snapshot.Shared.Project.MatrixInputs

/-! # What an instruction can reach

The windows an instruction's addresses go through and the machine's words it uses stand in its text. Taking everything else
away from the thread's environment leaves each step as it is, so whatever a step touches is named by one of these. -/
namespace Lachesis.Project
open Front Warp Flow

/-- The windows, and whether it uses its CTA's barriers, its cluster's rounds, its allocator, and its pair's places and
hand-over byte. -/
structure Reach where
  windows : List Win := []
  bar : Bool := false
  round : Bool := false
  alloc : Bool := false
  peers : Bool := false
  hand : Bool := false

/-- None for an instruction this module does not know. -/
def reach : Instr Nat → Option Reach
  | .ld _ w .. | .st _ w .. | .arrive _ w .. => some {windows := [w]}
  | .mbInit .. | .waitLoop _ _ _ _ _ _ [] .. => some {windows := [.sp .shared]}
  | .cpBulk dw sw _ _ (.tile _) .. => some {windows := [sw,dw,.cluster,.sp .global,.sp .shared]}
  | .commit .. => some {windows := [.cluster]}
  | .tryCancel .. => some {windows := [.sp .shared,.cluster]}
  | .prefetchMap .. => some {windows := [.sp .global]}
  | .mma .. => some {windows := [.sp .shared,.cluster,.sp .tmem], peers := true}
  | .tcLd .. => some {windows := [.sp .tmem]}
  | .alloc .. => some {windows := [.sp .shared,.sp .tmem], alloc := true, peers := true, hand := true}
  | .dealloc .. | .relinquish => some {windows := [.sp .tmem], alloc := true, peers := true}
  | .bar .. => some {bar := true}
  | .cluArrive .. | .cluWait => some {round := true}
  | .alu .. | .shfl .. | .elect .. | .unpack .. | .clcQuery .. | .bra .. | .fence .. | .policy .. | .barWarp .. | .mapa ..
  | .groupCommit .. | .asyncWait .. | .tcWait .. | .exit => some {}
  | _ => none

variable {L : Type} [DecidableEq L]

/-- The environment with nothing else in it. What is taken away stands at a meeting's word. -/
def only (e : Env Nat L) (x : Reach) : Env Nat L := { e with
  locate := fun w => if w ∈ x.windows then e.locate w else fun _ _ => none
  bar := if x.bar then e.bar else fun _ => e.meet 0
  round := if x.round then e.round else fun _ => e.meet 0
  alloc := if x.alloc then e.alloc else none
  wg := none
  pair := if x.peers then e.pair.map (fun p => if x.hand then p else {p with hand := e.meet 0}) else none }

variable {e : Env Nat L} {x : Reach} {i : Instr Nat} {s z : State} {r : StepOut L} {l : L}

omit [DecidableEq L] in
/-- A side's shared addresses go through the thread's own window or the cluster's. -/
theorem side_window {ss : List (Side L)} (hs : e.sides = some ss) {c : Side L} (hc : c ∈ ss) {n a : Nat} {w : Win}
    (go : c.sh n = some (w,a)) : w = .sp .shared ∨ w = .cluster := by
  unfold Env.sides at hs
  split at hs
  · cases hs; cases List.mem_singleton.mp hc
    cases go; exact .inl rfl
  obtain ⟨r,_,h⟩ := Option.bind_eq_some_iff.mp hs
  cases Option.some.inj h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp go
  cases eq; exact .inr rfl

omit [DecidableEq L] in
private theorem reads_eq {f : Win → Nat → Nat → Option L} (hs : f (.sp .shared) = e.locate (.sp .shared))
    (hc : f .cluster = e.locate .cluster) (ht : f (.sp .tmem) = e.locate (.sp .tmem)) {ss : List (Side L)} (sides : e.sides = some ss)
    (y : Mma) (h : Nat) : ({e with locate := f} : Env Nat L).mmaReads y ss h = e.mmaReads y ss h := by
  have rows (c) (mem : c ∈ ss) (d tr m code) : rowsOf ({e with locate := f} : Env Nat L) y.kind c d tr m code = rowsOf e y.kind c d tr m code := by
    unfold rowsOf
    refine Option.bind_congr fun dc _ => mapM_congr' fun a _ => Option.bind_congr fun p go => ?_
    rcases side_window sides mem (n := a) (w := p.1) (a := p.2) go with eq|eq <;> rw [eq] <;> simp only [hs,hc]
  rw [listed,listed]
  refine Option.bind_congr fun c at_ => ?_
  simp only [rows c (List.mem_of_getElem? at_),Env.span,Env.mmaCells,ht]
  rw [mapM_congr' (l := ss) fun c mem => congrArg (Option.map _) (rows c mem _ _ _ _)]

set_option maxHeartbeats 4000000 in
/-- **An instruction steps alike with nothing else there.** -/
theorem only_step (known : reach i = some x) (c : Lachesis.Choice i) : Instr.step (only e x) s i c = Instr.step e s i c := by
  cases i <;> try (cases known; done)
  case mma =>
    cases known
    have sides : (only e {windows := [.sp .shared,.cluster,.sp .tmem], peers := true}).sides = e.sides := by
      obtain ⟨⟩ := e; rename_i p; cases p <;> rfl
    simp only [Instr.step]
    refine Option.bind_congr fun y _ => ?_
    rw [sides]
    refine Option.bind_congr fun ss hs => ?_
    have reads (h) : (only e {windows := [.sp .shared,.cluster,.sp .tmem], peers := true}).mmaReads y ss h = e.mmaReads y ss h :=
      reads_eq (e := e) (f := (only e {windows := [.sp .shared,.cluster,.sp .tmem], peers := true}).locate) rfl rfl rfl hs y h
    simp only [reads]
    rfl
  case commit =>
    cases known
    simp only [Instr.step]
    refine Option.bind_congr fun a _ => Option.bind_congr fun mask _ => ?_
    have same : (only e {windows := [.cluster]}).dests .cluster mask = e.dests .cluster mask := by cases mask <;> rfl
    rw [same]
    refine Option.bind_congr fun _ _ => congrArg (Option.bind · _) (mapM_congr' fun p mem => ?_)
    have := dests_win _ (List.of_mem_zip mem).1
    obtain ⟨⟨dw,ad⟩,w⟩ := p
    rcases this with rfl|rfl <;> rfl
  case tryCancel a mb all =>
    cases known
    simp only [Instr.step]
    refine Option.bind_congr fun a _ => Option.bind_congr fun m _ => ?_
    cases all <;>
    · refine Option.bind_congr fun _ _ => congrArg (Option.bind · _) (mapM_congr' fun p mem => ?_)
      have := dests_win _ (List.of_mem_zip mem).1
      obtain ⟨⟨dw,ad⟩,w⟩ := p
      rcases this with rfl|rfl <;> rfl
  case cpBulk dw sw dst src sz mb cm g =>
    rcases sz with _|cs|⟨_,_⟩|⟨_,_⟩ <;> try (cases known; done)
    cases known
    have at_ (w) (h : w ∈ [sw,dw,.cluster,.sp .global,.sp .shared]) :
        (only e {windows := [sw,dw,.cluster,.sp .global,.sp .shared]}).locate w = e.locate w := ite_eq_left h
    have eq (c) : Instr.step (only e {windows := [sw,dw,.cluster,.sp .global,.sp .shared]}) s (.cpBulk dw sw dst src (.tile cs) mb cm g) c =
      Instr.step ({e with locate := (only e {windows := [sw,dw,.cluster,.sp .global,.sp .shared]}).locate} : Env Nat L) s
        (.cpBulk dw sw dst src (.tile cs) mb cm g) c := rfl
    rw [eq]
    generalize (only e _).locate = f at at_
    have hs := at_ sw (by simp)
    have hd := at_ dw (by simp)
    have hg := at_ (.sp .global) (by simp)
    have hh := at_ (.sp .shared) (by simp)
    have dests (m) : ({e with locate := f} : Env Nat L).dests dw m = e.dests dw m := by cases m <;> simp only [Env.dests,hd]
    simp only [Instr.step,Env.copies,Env.bytes,hs,hd,hg,hh,dests]
    iterate 12 refine Option.bind_congr fun _ _ => ?_
    refine congrArg (Option.bind · _) (mapM_congr' fun p mem => ?_)
    have := dests_win _ (List.of_mem_zip mem).1
    obtain ⟨⟨dw',ad⟩,w⟩ := p
    have here : f dw' = e.locate dw' := by
      rcases this with h|h <;> replace h : dw' = _ := h <;> rw [h]
      exacts [hd,at_ .cluster (by simp)]
    simp only [here]
    rfl
  case waitLoop o sc d a ph q body p pos hint => cases body <;> cases known; rfl
  case ld q w _ _ _ => cases known; cases w with | sp sp => cases sp <;> rfl | _ => rfl
  case st q w _ _ _ => cases known; cases w with | sp sp => cases sp <;> rfl | _ => rfl
  case arrive q w _ _ _ _ => cases known; cases w with | sp sp => cases sp <;> rfl | _ => rfl
  case alloc | dealloc | relinquish => cases known; obtain ⟨⟩ := e; rename_i p; cases p <;> rfl
  all_goals cases known; rfl

/-- What an instruction of reach `x` names. -/
def Named (e : Env Nat L) (x : Reach) (l : L) : Prop :=
  (∃ w ∈ x.windows, ∃ k n, e.locate w k n = some l) ∨ (x.bar = true ∧ ∃ b, l = e.bar b) ∨ (x.round = true ∧ ∃ m, l = e.round m) ∨
    (x.alloc = true ∧ e.alloc = some l) ∨ x.peers = true ∧ ∃ p, e.pair = some p ∧ (x.hand = true ∧ p.hand = l ∨ ∃ a, p.peer a = some l)

omit [DecidableEq L] in
theorem Named.of_placed {w : Bool} (p : Placed (only e x) i w l) : Named e x l ∨ l = e.meet 0 := by
  rcases p with ⟨w,k,n,loc,_⟩|⟨b,rfl⟩|⟨m,rfl⟩|he|he|⟨p,pair,at_⟩
  · simp only [only] at loc
    split at loc
    · exact .inl (.inl ⟨w,by assumption,k,n,loc⟩)
    cases loc
  · simp only [only]; split
    · exact .inl (.inr (.inl ⟨by assumption,b,rfl⟩))
    exact .inr rfl
  · simp only [only]; split
    · exact .inl (.inr (.inr (.inl ⟨by assumption,m,rfl⟩)))
    exact .inr rfl
  · simp only [only] at he
    split at he
    · exact .inl (.inr (.inr (.inr (.inl ⟨by assumption,he⟩))))
    cases he
  · cases he
  simp only [only] at pair
  split at pair
  swap; · cases pair
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp pair
  split at at_
  · refine .inl (.inr (.inr (.inr (.inr ⟨by assumption,q,hq,at_.imp (fun h => ⟨by assumption,h⟩) id⟩))))
  exact at_.elim (fun h => .inr h.symm) fun h => .inl (.inr (.inr (.inr (.inr ⟨by assumption,q,hq,.inr h⟩))))

/-- Where a step's events lie, its instruction's reach alone in the environment. -/
theorem Took.reaches (known : reach i = some x) (run : Took e s i r z) : Fp (only e x) s i r :=
  have ⟨c,step⟩ := run; instr_fp ((only_step known c).trans step)

/-- **Whatever a step touches is named by its instruction, or is a meeting's word.** -/
theorem Touch.named {w : Bool} (hit : Touch r l w) (known : reach i = some x) (run : Took e s i r z) : Named e x l ∨ ∃ n, l = e.meet n := by
  by_contra! no
  have far : ∀ w, ¬Placed (only e x) i w l := fun w p => (Named.of_placed p).elim no.1 (no.2 0)
  have fp := Took.reaches known run
  cases hit with
  | unit hu ha mem => exact far _ (fp.1 _ hu _ ha _ mem)
  | own hs ha mem =>
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := fp.meetAt far (k := k) (j := j) (by rw [hk]; exact hj) mem
    exact no.2 _ eq.symm

end Lachesis.Project
