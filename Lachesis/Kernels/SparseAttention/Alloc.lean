import Kernels.SparseAttention.Meet
import Proofs.Kit.Matrix.Cells

/-! # Warp memory ordering and Tensor Memory waits

Only the warp barrier uses release and acquire on the meeting itself.
-/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded}

namespace Tree

def barWarp (t : Thread k) (pc : Nat) (q : Tree) : Tree :=
  .ask (meeting t pc 0 true (fun _ => true) (fun _ _ => []) (fun _ _ => true)
    (fun _ _ => True)) fun _ _ => q

def tcWait (t : Thread k) (pc : Nat) (flag : Bool) (q : Tree) : Tree :=
  .ask (meeting t pc 0 false (fun _ => true) (fun _ _ => [[.asyncWait (.tc flag)]])
    (fun _ _ => true) (fun _ _ => True)) fun _ _ => q

end Tree

namespace Walk
variable {t : Thread k} {pc m n : Nat} {b : Regs} {q : Tree}

theorem fixedMeet (h : Setup k d) {i : Instr Nat} {arg : Nat} {ord : Bool} {ok : Offers → Bool}
    {tail : Told → Pick → List (List (Ev Loc))}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,i))
    (hk : i.mask = some (.imm full))
    (step : ∀ s, At (fun _ => True) s pc m b → ∀ u v, Instr.step (env k d t) s u v i =
      meetStep (env k d t) s i arg ord u v (tail u v) (some s) (ok u.ins))
    (cont : Walk (env k d t) n (pc+1) (m+1) b q) :
    Walk (env k d t) (n+1) pc m b
      (.ask (Tree.meeting t pc arg ord ok tail (fun _ _ => true) (fun _ _ => True)) (fun _ _ => q)) := by
  refine meet h (after := fun s _ _ => some s) hp hc hk rfl step (fun _ _ _ => rfl) ?_
  intro s _ _ z hs eq _
  obtain rfl := Option.some.inj eq
  exact ⟨_,hs,cont⟩

theorem barWarp (h : Setup k d) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.barWarp (.imm full))) (cont : Walk (env k d t) n (pc+1) (m+1) b q) :
    Walk (env k d t) (n+1) pc m b (Tree.barWarp t pc q) :=
  fixedMeet h hp hc rfl (fun _ _ _ _ => rfl) cont

theorem tcWait (h : Setup k d) {flag : Bool} (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.tcWait flag)) (cont : Walk (env k d t) n (pc+1) (m+1) b q) :
    Walk (env k d t) (n+1) pc m b (Tree.tcWait t pc flag q) :=
  fixedMeet h hp hc rfl (fun _ _ _ _ => rfl) cont

end Walk
end Lachesis.SparseAttention

/-! # Taking and giving back Tensor Memory

The instruction names all 512 columns in the CTA. The chosen base
must therefore be zero in the 32-bit address. This is a constraint
on the performing lane only. That lane makes a second arrival at the
warp's meeting after its store to shared memory. All lanes wait on 33.
-/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def handle (c : Nat) := (List.range 4).map fun j => sm c (229648 + j)

namespace Tree

def relinquish (t : Thread k) (pc : Nat) (q : Tree) : Tree :=
  .ask (meeting t pc 0 false (ArgOk 0) (fun u _ =>
    if ln t = 0 then [[.acc ⟨[.alloc t.1 1], .rmw .weak (.relinquish 0) none (u.own 2)⟩]]
    else []) (fun _ _ => true) (fun _ _ => True)) fun _ _ => q

def dealloc (t : Thread k) (pc : Nat) (q : Tree) : Tree :=
  let x := Nat.pair 512 0
  .ask (meeting t pc x false (ArgOk x) (fun u _ =>
    if ln t = 0 then
      [[.acc ⟨[.alloc t.1 1], .rmw .weak (.dealloc 0 0 16) none (u.own 2)⟩,
        .acc ⟨rectangle t.1 0 128 512, .rmw .weak (.dealloc 0 0 16) none (u.own 3)⟩]]
    else []) (fun _ _ => true) (fun _ _ => True)) fun _ _ => q

def allocTail (t : Thread k) (m : Nat) (u : Told) (v : Pick) (cs : List Loc) :
    List (List (Ev Loc)) :=
  let l := Loc.meet t.1 (wp t) full m
  let g := Upd.alloc (v.num 0) 16
  (if ln t = 0 then
    [[.acc ⟨[.alloc t.1 1], .rmw .weak g (some (.wait (.room 16))) (u.own 2)⟩],
     [.acc ⟨cs, .rmw .weak g none (u.own 4)⟩],
     [.acc ⟨handle t.1, .write .weak (32 * v.num 0)⟩],
     [.acc ⟨[l], .rmw .weak .rendezvousArrive none (u.own 5)⟩]]
   else []) ++ [[.acc ⟨[l], .read .weak (.wait (.reached 33)) (u.own 6)⟩]]

def grant (t : Thread k) (pc : Nat) : Action where
  effect m u v r :=
    let x := Nat.pair 512 (adr 229648)
    r = meetRecord t m pc x false (ArgOk x u.ins)
      (allocTail t m u v (rectangle t.1 0 128 512)) true u ∧
    (ln t = 0 → (32 * v.num 0) % 2^32 = 0 ∧
      ((Cond.room 16).eval (u.own 2) = some true → (u.own 2).fits (v.num 0) 16))
  meets := 1

def alloc (t : Thread k) (pc : Nat) (q : Tree) : Tree :=
  .ask (grant t pc) fun _ _ => q

end Tree

namespace Setup
variable (h : Setup k d) (t : Thread k)
include h

theorem lanes : (env k d t).lanes = full := by
  change (k.env d t.1 t.2).lanes = full
  rw [KLaunch.env_lanes, List.filter_eq_self.mpr]
  · decide +kernel
  · intro a ha
    have := h.thread t
    have := h.nthreads
    rw [List.mem_range] at ha
    rw [decide_eq_true_eq]
    omega

theorem handleBytes : (env k d t).bytes (.sp .shared) 4 4 (adr 229648) = some (handle t.1) :=
  h.bytesOwn t (.inl rfl) (by decide) (by decide) (by decide) (by decide)

private theorem leads : (env k d t).leads = decide (ln t = 0) := by
  unfold Env.leads
  rw [h.lanes t, show (List.finRange 32).find? (fun k => full.testBit k.val) = some 0 by decide,
    Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Option.some.injEq]
  exact ⟨fun e => (congrArg Fin.val e).symm,fun e => Fin.ext e.symm⟩

private theorem allocWord : (env k d t).alloc = some (.alloc t.1 1) := by
  change some (if d.paired = true then Loc.alloc (evenCta k.clusters t.1) 2 else .alloc t.1 1) = _
  rw [h.program]; rfl

private theorem noPair : (env k d t).pair = none := by
  change (if d.paired = true then some (pairOf k.clusters t.1) else none) = none
  rw [h.program]; rfl

private theorem side : (env k d t).side = 0 := by unfold Env.side; rw [h.noPair t]; rfl
private theorem sides : (env k d t).sides = some [.own] := by unfold Env.sides; rw [h.noPair t]

end Setup

namespace Walk
variable {pc m n : Nat} {b : Regs} {q : Tree}

private theorem allCells : (env k d t).span 0 128 512 = some (rectangle t.1 0 128 512) :=
  locate_span k d t.1 t.2 le_rfl (by decide)

/-- The two ends of the first row rule out horizontal shifts.
The first column in the last row rules out vertical shifts. -/
private theorem baseZero {a : Nat} {ls : List Loc} (hs : (env k d t).span a 128 512 = some ls) :
    a % 2^32 = 0 := by
  have inside (r j : Nat) (hr : r < 128) (hj : j < 512) :
      tmemLane (tmemAt a r j) < 128 ∧ tmemCol (tmemAt a r j) < 512 := by
    unfold Env.span at hs
    obtain ⟨hlen,entries⟩ := mapM_getElem? hs
    have hm : tmemAt a r j ∈ (List.range 128).flatMap fun r => (List.range 512).map (tmemAt a r) :=
      List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hm
    have he := entries i
    rw [hi,Option.bind_some,List.getElem?_eq_getElem (show i < ls.length by
      rw [hlen]; exact (List.getElem?_eq_some_iff.mp hi).1)] at he
    change (d.vars k.dyn).locateIn k.clusters t.1 t.2 (.sp .tmem) 1 _ = _ at he
    simp only [Vars.locateIn] at he
    split at he
    · assumption
    · cases he
  have first := inside 0 0 (by decide) (by decide)
  have lastCol := inside 0 511 (by decide) (by decide)
  have lastRow := inside 127 0 (by decide) (by decide)
  unfold tmemAt tmemLane tmemCol at first lastCol lastRow
  omega

theorem relinquish (h : Setup k d) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.relinquish)) (cont : Walk (env k d t) n (pc+1) (m+1) b q) :
    Walk (env k d t) (n+1) pc m b (Tree.relinquish t pc q) := by
  refine fixedMeet h hp hc rfl ?_ cont
  intro s hs u v
  simp only [Instr.step,h.allocWord t,h.side t,tcStep,h.leads t,Env.peerWait,h.noPair t,
    Option.isSome_none,Bool.and_false,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some]
  by_cases e : ln t = 0 <;> simp [e]

theorem dealloc (h : Setup k d) {a size : Src Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.dealloc a size))
    (ha : opd 0 b a = some 0) (hb : opd 0 b size = some 512)
    (cont : Walk (env k d t) n (pc+1) (m+1) b q) :
    Walk (env k d t) (n+1) pc m b (Tree.dealloc t pc q) := by
  refine fixedMeet h hp hc rfl ?_ cont
  intro s hs u v
  simp only [Instr.step,h.allocWord t,h.side t,tcStep,h.leads t,Env.peerWait,h.noPair t,
    Option.isSome_none,Bool.and_false,Bool.false_eq_true,↓reduceIte,hs.kn.opd (h.ofText t) ha,
    hs.kn.opd (h.ofText t) hb,show nUnits 512 = some 16 from rfl,
    show unitCols * 16 = 512 from rfl,show tmemLanes = 128 from rfl,allCells,Option.bind_eq_bind,Option.bind_some]
  by_cases e : ln t = 0 <;> simp [e]

private theorem allocStep (h : Setup k d) {a size : Src Nat}
    (ha : opd 0 b a = some (adr 229648)) (hb : opd 0 b size = some 512)
    {s : State} (hs : At (fun _ => True) s pc m b) (u : Told) (v : Pick) :
    Instr.step (env k d t) s u v (.alloc a size) =
    (if ln t = 0 then
      (guard ((Cond.room 16).eval (u.own 2) = some true → (u.own 2).fits (v.num 0) 16) : Option Unit).bind
        fun _ => (env k d t).span (32 * v.num 0) 128 512
    else some []).bind fun cs =>
      meetStep (env k d t) s (.alloc a size) (Nat.pair 512 (adr 229648)) false u v
        (Tree.allocTail t m u v cs) (some s) (ArgOk (Nat.pair 512 (adr 229648)) u.ins) := by
  have hm : (env k d t).meet full s.meets = .meet t.1 (wp t) full m := by rw [hs.mt]; rfl
  simp only [Instr.step,h.allocWord t,h.side t,h.noPair t,h.sides t,tcStep,h.leads t,
    hs.kn.opd (h.ofText t) ha,hs.kn.opd (h.ofText t) hb,h.handleBytes t,hm,h.peers t,
    show nUnits 512 = some 16 from rfl,show unitCols * 16 = 512 from rfl,
    show unitCols = 32 from rfl,show tmemLanes = 128 from rfl,Option.bind_eq_bind,Option.bind_some,
    show ((0 : Nat) == 1) = false from rfl,Bool.false_eq_true,↓reduceIte,Option.toList_none,
    List.map_nil,List.nil_append,List.append_nil]
  by_cases e : ln t = 0
  · simp only [e,decide_true,↓reduceIte,List.mapM_cons,List.mapM_nil,Side.own,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    by_cases g : (Cond.room 16).eval (u.own 2) = some true → (u.own 2).fits (v.num 0) 16 = true
    swap
    · simp only [guard,ite_eq_right g,Option.failure_eq_none,Option.bind_none]
    simp only [guard,ite_eq_left g,Option.pure_def,Option.bind_some]
    cases (env k d t).span (32 * v.num 0) 128 512 with
    | none => rfl
    | some cs =>
      simp [Tree.allocTail,e]
  · simp [e,Tree.allocTail]

theorem alloc (h : Setup k d) {a size : Src Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.alloc a size))
    (ha : opd 0 b a = some (adr 229648)) (hb : opd 0 b size = some 512)
    (cont : Walk (env k d t) n (pc+1) (m+1) b q) :
    Walk (env k d t) (n+1) pc m b (Tree.alloc t pc q) := by
  refine issue (h.ofText t) hp hc ?_ ?_
  · intro s hs
    refine ⟨.all,.all,?_⟩
    simp only [allocStep h ha hb hs]
    by_cases e : ln t = 0
    · rw [ite_eq_left e,show (guard _ : Option Unit) = some () from ite_eq_left (by decide),
        Option.bind_some,show 32 * Pick.all.num 0 = 0 from rfl,allCells,Option.bind_some]
      exact meet_can rfl rfl
    · rw [ite_eq_right e,Option.bind_some]
      exact meet_can rfl rfl
  intro s r z u v hs step
  rw [allocStep h ha hb hs] at step
  obtain ⟨cs,hcs,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨hr,hz⟩ := meet_result h hs rfl rfl step
  refine ⟨?_,fun pass _ => ?_⟩
  · by_cases e : ln t = 0
    · rw [ite_eq_left e] at hcs
      obtain ⟨_,guardOk,hcs⟩ := Option.bind_eq_some_iff.mp hcs
      have base := baseZero hcs
      have loc : tmemAt (32 * v.num 0) = tmemAt 0 := by funext r c; unfold tmemAt; omega
      have same : (env k d t).span (32 * v.num 0) 128 512 = (env k d t).span 0 128 512 := by
        unfold Env.span; rw [loc]
      rw [same,allCells] at hcs
      rw [← Option.some.inj hcs] at hr
      exact ⟨hr,fun _ => ⟨base,(Option.guard_eq_some' _).mp guardOk⟩⟩
    · exact ⟨by simpa only [Tree.allocTail,ite_eq_right e,Option.isSome_some] using hr,fun f => (e f).elim⟩
  · obtain ⟨y,hy,rfl⟩ := hz pass
    cases hy
    exact ⟨rfl,cont _ ⟨hs.next.pc,rfl,hs.kn,trivial⟩⟩

end Walk
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Walk.alloc
#print axioms Lachesis.SparseAttention.Walk.dealloc
