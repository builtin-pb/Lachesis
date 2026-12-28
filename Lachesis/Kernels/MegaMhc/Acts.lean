import Kernels.MegaMhc.Engine
import Kernels.MegaMhc.Host
import Proofs.Kit.Warp.LaneStep

/-!
# What a line records

`At e s i ns r s'`: a thread at state `s` with surroundings `e` has come to a line `i` that it does, whose operands are the numbers `ns`, and has gone on to `s'` by the record `r`. For each kind of line a theorem says from the numbers what `r` is and which numbers the line leaves; that it does not fail is part of it. -/

namespace Lachesis.MegaMhc
open Front Flow

structure At {L : Type} (e : Env Nat L) (s : State) (i : Instr Nat) (ns : List Nat) (r : StepOut L) (s' : State) : Prop where
  here : ∃ g, e.code[s.pc]? = some (g, i) ∧ Guard.eval e s g = some true
  args : i.srcs.mapM (s.val e) = some ns
  next : Next e s r s'

theorem vals_cons {α β : Type} {f : α → Option β} {a : α} {as : List α} {n : β} {ns : List β} : (a :: as).mapM f = some (n :: ns) ↔ f a = some n ∧ as.mapM f = some ns := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, List.cons.injEq]
  constructor
  · rintro ⟨x, h1, y, h2, rfl, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨n, h1, ns, h2, rfl, rfl⟩

theorem vals_length {α β : Type} {f : α → Option β} : ∀ {as : List α} {ns : List β}, as.mapM f = some ns → ns.length = as.length
  | [], _, h => by cases h; rfl
  | a :: as, ns, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, _, h, rfl⟩ := h
    simp [vals_length h]

section
variable {L : Type} {e : Env Nat L} {s s' : State} {i : Instr Nat} {ns : List Nat} {r : StepOut L}

theorem At.took (A : At e s i ns r s') (hc : Can e s i) : Took e s i r s' := let ⟨_, h1, h2⟩ := A.here; next_took h1 h2 A.next hc

/-- A line that is no meeting leaves the count of meetings. -/
theorem At.quiet [DecidableEq L] (A : At e s i ns r s') (hm : i.mask = none) : s'.meets = s.meets := by
  obtain ⟨g, h1, -⟩ := A.here
  rcases A.next with hv | hv
  · obtain ⟨g', i', hc, F⟩ := Warp.stepFacts hv
    rw [h1] at hc; cases hc
    rw [F.meets, hm]; simp
  · cases hv with
    | error _ line _ => rw [h1] at line; cases line; simp [TState.past, hm]
    | unset line _ _ does _ =>
      obtain ⟨g', i', hc, F⟩ := Warp.stepFacts does
      rw [h1] at hc; cases hc
      have := F.meets
      simpa [hm] using this

def told0 : Lachesis.Told := ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩

/-- A line that has a step on whatever it is told and picks. -/
theorem At.of (A : At e s i ns r s') {f : Lachesis.Told → Pick → StepOut L × State} (h : ∀ told pick, i.step e s told pick = some (f told pick)) : ∃ told pick, r = (f told pick).1 ∧ s' = (f told pick).2 := by
  obtain ⟨told, pick, h1⟩ := A.took ⟨told0, .all, _, _, h _ _⟩
  rw [h] at h1
  exact ⟨told, pick, (Prod.mk.inj (Option.some.inj h1)).1.symm, (Prod.mk.inj (Option.some.inj h1)).2.symm⟩

theorem zip_range {α β : Type} (f : Nat → α) (g : α × Nat → β) (n : Nat) : ((List.range n).map f).zipIdx.map g = (List.range n).map fun j => g (f j, j) := by
  apply List.ext_getElem? ; intro i
  simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]
  by_cases h : i < n
  · simp [List.getElem?_range h]
  · simp [List.getElem?_eq_none (show (List.range n).length ≤ i by simpa using h)]

theorem fold_get (v : Nat → Nat) : ∀ (ds : List Nat) (m : Nat) (s : State), ds.Nodup → ∀ j d, ds[j]? = some d → ((ds.zipIdx m).foldl (fun t (d, j) => t.set d (v j)) s).regs d = some (v (m + j))
  | [], _, _, _, _, _, h => by simp at h
  | x :: ds, m, s, hn, j, d, h => by
    rw [List.nodup_cons] at hn
    simp only [List.zipIdx_cons, List.foldl_cons]
    cases j with
    | zero =>
      obtain rfl : x = d := by simpa using h
      rw [(Sym.set_frame (fun p : Nat × Nat => p.1) (fun p => v p.2) (ds := ds) (ds.zipIdx (m + 1)) (fun p hp => List.fst_mem_of_mem_zipIdx hp) _).2 x hn.1]
      simp [TState.set]
    | succ j => rw [fold_get v ds (m + 1) _ hn.2 j d (by simpa using h)]; congr 2; omega

theorem zip_vals {α β γ : Type} (f : Nat → α) (g : α × β → γ) {n : Nat} {ys : List β} (hn : ys.length = n) : (((List.range n).map f).zip ys).map g = ys.zipIdx.map fun (y, j) => g (f j, y) := by
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_map, List.getElem?_zipIdx, List.zip, List.getElem?_zipWith]
  by_cases h : i < n
  · simp [List.getElem?_range h, List.getElem?_eq_getElem (hn ▸ h : i < ys.length)]
  · simp [List.getElem?_eq_none (show (List.range n).length ≤ i by simpa using h), List.getElem?_eq_none (show ys.length ≤ i by omega)]

/-! ## Any thread's lines -/

/-- **A load**: one read for each register, which gets what was read. -/
theorem At.ld {sem : Strength Rd} {sp : Win} {w v : Nat} {ds : List Nat} {a : Src Nat} (A : At e s (.ld sem sp w ds a) [v] r s') (hd : ds.Nodup) {f : Nat → List L} (hl : e.elems sp w ds.length v = some ((List.range ds.length).map f)) :
    ∃ (u : Nat → Val) (p : Nat → Nat), r = ⟨[(List.range ds.length).map fun j => .acc ⟨f j, .read sem .ret (u j)⟩], []⟩ ∧ ∀ j d, ds[j]? = some d → s'.regs d = some ((u j).loaded w (p j)) := by
  have ha := (vals_cons.1 A.args).1
  obtain ⟨told, pick, rfl, rfl⟩ := A.of (fun told pick => by simp only [Instr.step, loadStep, ha, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl)
  exact ⟨told.own, pick.num, by simp only [zip_range], fun j d hj => by
    have := fold_get (fun j => (told.own j).loaded w (pick.num j)) ds 0 s hd j d hj
    rw [Nat.zero_add] at this; exact this⟩
/-- **A store**: one write for each operand. -/
theorem At.st {sem : Strength Wr} {sp : Win} {w v : Nat} {a : Src Nat} {xs : List (Src Nat)} {ys : List Nat} (A : At e s (.st sem sp w a xs) (v :: ys) r s') {f : Nat → List L} (hl : e.elems sp w xs.length v = some ((List.range xs.length).map f)) :
    r = ⟨[ys.zipIdx.map fun (y, j) => .acc ⟨f j, .write sem (y % 2 ^ (8 * w))⟩], []⟩ := by
  obtain ⟨ha, hy⟩ := vals_cons.1 A.args
  obtain ⟨told, pick, rfl, -⟩ := A.of (fun told pick => by simp only [Instr.step, ha, hl, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl)
  exact congrArg (fun x => (⟨[x], []⟩ : StepOut L)) (zip_vals f _ (vals_length hy))
theorem At.atom {sem : Strength (Rd × Wr)} {sp : Win} {w v d : Nat} {o : AtomOp} {a : Src Nat} {xs : List (Src Nat)} {ys : List Nat} (A : At e s (.atom sem sp w o d a xs) (v :: ys) r s') (ho : xs.length = o.arity) {l : List L} (hl : e.bytes sp w w v = some l) :
    ∃ u p, r = ⟨[[.acc ⟨l, .rmw sem (.atom o (ys.map (· % 2 ^ (8 * w))) w) (some .ret) u⟩]], []⟩ ∧ s'.regs d = some (u.loaded w p) := by
  obtain ⟨ha, hy⟩ := vals_cons.1 A.args
  have hn : (ys.map (· % 2 ^ (8 * w))).length = o.arity := by rw [List.length_map, vals_length hy, ho]
  obtain ⟨told, pick, rfl, rfl⟩ := A.of (fun told pick => by simp only [Instr.step, ha, hl, hy, hn, guard, Option.bind_eq_bind, Option.bind_some, ite_true, Option.pure_def]; rfl)
  exact ⟨told.own 0, pick.num 0, rfl, by simp [TState.adv, TState.set]⟩
theorem mbCount_some {n : Nat} (hn : 0 < n % 2 ^ 32 ∧ n % 2 ^ 32 < 2 ^ 20) : mbCount (n % 2 ^ 32) = some ⟨n % 2 ^ 32, hn⟩ := by simp only [mbCount, hn, and_self, ↓reduceDIte]
theorem At.mbInit {a x : Src Nat} {v n : Nat} (A : At e s (.mbInit a x) [v, n] r s') (hn : 0 < n % 2 ^ 32 ∧ n % 2 ^ 32 < 2 ^ 20) {l : List L} (hl : e.mbar (.sp .shared) v = some l) : r = ⟨[[.acc ⟨l, .fresh ⟨n % 2 ^ 32, hn⟩⟩]], []⟩ := by
  obtain ⟨ha, hx⟩ := vals_cons.1 A.args
  replace hx := (vals_cons.1 hx).1
  obtain ⟨told, pick, rfl, -⟩ := A.of (fun told pick => by simp only [Instr.step, ha, hl, hx, mbCount_some hn, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl)
  rfl
theorem At.arrive {sem : Strength (Rd × Wr)} {sp : Win} {d v n x : Nat} {a c tx : Src Nat} (A : At e s (.arrive sem sp d a c tx) [v, n, x] r s') (hn : 0 < n % 2 ^ 32 ∧ n % 2 ^ 32 < 2 ^ 20) {l : List L} (hl : e.mbar sp v = some l) :
    ∃ u p, r = ⟨[[.acc ⟨l, .rmw sem (.mb (n % 2 ^ 32) ((x % 2 ^ 32 : Nat) : Int)) (some .ret) u⟩]], []⟩ ∧ s'.regs d = some (Phase.state u p) := by
  obtain ⟨ha, hx⟩ := vals_cons.1 A.args
  obtain ⟨hc, hx⟩ := vals_cons.1 hx
  replace hx := (vals_cons.1 hx).1
  obtain ⟨told, pick, rfl, rfl⟩ := A.of (fun told pick => by simp only [Instr.step, ha, hl, hc, hx, mbCount_some hn, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl)
  exact ⟨told.own 0, pick.num 0, rfl, by simp [TState.adv, TState.set]⟩
/-- **A wait for an mbarrier's phase** in a loop that only polls: a poll that did not see it, and the one that did. -/
theorem At.waitLoop {o : Rd} {sc : Scope} {d v q n : Nat} {a x y : Src Nat} (A : At e s (.waitLoop o sc d a .parity x [] d false (some y)) [v, q, n] r s') {l : List L} (hl : e.mbar (.sp .shared) v = some l) :
    ∃ u u', r = ⟨[[.acc ⟨l, .read (.strong .relaxed sc) (.test (.parity (q % 2 == 1))) u⟩], [.acc ⟨l, .read (.strong o sc) (.wait (.parity (q % 2 == 1))) u'⟩]], []⟩ ∧ s'.regs d = some 1 := by
  obtain ⟨ha, hx⟩ := vals_cons.1 A.args
  obtain ⟨hc, hx⟩ := vals_cons.1 hx
  replace hx := (vals_cons.1 hx).1
  have h1 : iter e s d [] 1 = some (s.set d 1) := rfl
  have h2 : (Exits e d false (s.set d 1) && (iter e s d [] 0).any fun z => !Exits e d false z) = true := by simp [iter, runBody, Exits, Guard.eval, TState.val, TState.set]
  have h3 : (some y).mapM (s.val e) = some (some n) := by simp [hx]
  obtain ⟨told, pick, rfl, rfl⟩ := A.of (fun told pick => by
    simp only [Instr.step, ha, hl, hc, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Phase.odd, guard, ite_true]; rfl)
  exact ⟨told.own 0, told.own 1, rfl, by simp [TState.adv, TState.set]⟩
/-- What ends the text's loops on a word: that it is 0. -/
abbrev zero : Cond := .cmp .ne 32 false 0 true
theorem zero_eval (n : Nat) : zero.eval (.num n) = some (n % 2 ^ 32 == 0) := by
  simp [zero, Cond.cmp, Cond.eval, runBody, closedVal, TState.set, AluOp.apply, AluOp.unspec, AluOp.arity, Cmp.on, Cmp.test]
  have e : (4294967296 : Int) ∣ n ↔ n % 4294967296 = 0 := by omega
  by_cases h : n % 4294967296 = 0
  · rw [ite_eq_left (e.2 h)]; simp [h]
  · rw [ite_eq_right (mt e.1 h)]; simp [h]
/-- **A wait for a word to be 0**, in a loop that polls and compares. -/
theorem At.spin {sem : Strength Rd} {sp : Win} {d p v : Nat} {vs : List Nat} {a : Src Nat} (hp : p ≠ d) (A : At e s (.spin sem sp 4 d a [(.setp .ne 32 false, p, [.reg d, .imm 0])] p true) (v :: vs) r s') {l : List L} (hl : e.bytes sp 4 4 v = some l) :
    ∃ u u' q, r = ⟨[[.acc ⟨l, .read sem (.test zero) u⟩], [.acc ⟨l, .read sem (.wait zero) u'⟩]], []⟩ ∧ s'.regs d = some (u'.loaded 4 q) := by
  have ha := (vals_cons.1 A.args).1
  have hc : Cond.loop e s d [(.setp .ne 32 false, p, [.reg d, .imm 0])] p true = some zero := by
    have : List.idxOf p [d, p] = 1 := by simp [List.idxOf_cons, hp.symm]
    simp [Cond.loop, closeBody, Src.reg?, Option.filter, List.idxOf_cons, hp.symm, this, zero, Cond.cmp, TState.val]
  obtain ⟨told, pick, h⟩ := A.took ⟨told0, ⟨fun _ => 1, Pick.all.approx⟩, _, _, by
    simp only [Instr.step, ha, hl, hc, zero_eval, guard, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl⟩
  simp only [Instr.step, ha, hl, hc, guard, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, -, rfl, rfl⟩ := h
  refine ⟨told.own 0, told.own 1, pick.num 1, rfl, ?_⟩
  simp [iter, runBody, TState.val, TState.set, TState.adv, AluOp.arity, AluOp.unspec, hp.symm]
theorem At.redAsync {sem : Strength (Rd × Wr)} {w v y : Nat} {o : AtomOp} {a b : Src Nat} (A : At e s (.redAsync sem w o a b none) [v, y] r s') (ho : o.arity = 1) {l : List L} (hl : e.bytes (.sp .global) w w v = some l) :
    ∃ u, r = ⟨[[.issue .elem]], [[⟨l, .rmw sem (.atom o [y % 2 ^ (8 * w)] w) none u⟩]]⟩ := by
  obtain ⟨ha, hx⟩ := vals_cons.1 A.args
  replace hx := (vals_cons.1 hx).1
  obtain ⟨told, pick, rfl, -⟩ := A.of (fun told pick => by simp only [Instr.step, ha, hl, hx, ho, guard, ite_true, Option.isSome_none, Bool.false_eq_true, ite_false, Option.mapM_none, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl)
  exact ⟨told.unit 0 0, rfl⟩
/-- **A commit**: its unit arrives at the mbarrier. -/
theorem At.commit {v : Nat} {a : Src Nat} (A : At e s (.commit a none) [v] r s') {l : List L} (hl : e.mbar .cluster v = some l) : ∃ u, r = ⟨[[.issue .commit]], [[.signal l (.mb 1 0) u]]⟩ := by
  have ha := (vals_cons.1 A.args).1
  obtain ⟨told, pick, rfl, -⟩ := A.of (fun told pick => by
    simp only [Instr.step, ha, Env.dests, Option.mapM_none, guard, ne_eq, List.cons_ne_self, not_false_eq_true, ite_true, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl)
  exact ⟨told.unit 0 0, rfl⟩
theorem At.fence {f : Fence} (A : At e s (.fence f) ns r s') : r = ⟨[[.fence f]], []⟩ := by
  obtain ⟨_, _, rfl, -⟩ := A.of (fun told pick => rfl); rfl
theorem At.asyncWait {d : AsyncWait} (A : At e s (.asyncWait d) ns r s') : r = ⟨[[.asyncWait d]], []⟩ := by
  obtain ⟨_, _, rfl, -⟩ := A.of (fun told pick => rfl); rfl
theorem At.groupCommit {b : Bool} (A : At e s (.groupCommit b) ns r s') : r = ⟨[[.commitGroup b]], []⟩ := by
  obtain ⟨_, _, rfl, -⟩ := A.of (fun told pick => rfl); rfl
theorem At.exit (A : At e s .exit ns r s') : r = ⟨[[.exit]], []⟩ ∧ s'.pc = e.code.length := by
  obtain ⟨_, _, rfl, rfl⟩ := A.of (fun told pick => rfl); exact ⟨rfl, rfl⟩
/-- A line of arithmetic gives a number that its operation allows. -/
theorem At.alu {o : AluOp} {d : Nat} {xs : List (Src Nat)} (hf : formed (.alu o d xs) = true) (A : At e s (.alu o d xs) ns r s') : r = ⟨[], []⟩ ∧ ∃ y, o.gives ns y ∧ s'.regs d = some y := by
  obtain ⟨h1, y, h2, rfl⟩ := alu_took A.args (A.took (alu_can hf A.args))
  exact ⟨h1, y, h2, by simp [TState.adv, TState.set]⟩
theorem At.unpack {w x : Nat} {ds : List Nat} {a : Src Nat} (A : At e s (.unpack w ds a) [x] r s') (hd : ds.Nodup) : r = ⟨[], []⟩ ∧ ∀ j d, ds[j]? = some d → s'.regs d = some (bits x (j * w) w) := by
  have ha := (vals_cons.1 A.args).1
  obtain ⟨_, _, rfl, rfl⟩ := A.of (fun told pick => by simp only [Instr.step, ha, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl)
  exact ⟨rfl, fun j d hj => by simpa [TState.adv] using fold_get (fun j => bits x (j * w) w) ds 0 s hd j d hj⟩
theorem At.policy {a : Src Nat} {n : Nat} (A : At e s (.policy a) [n] r s') (hp : e.policy (n % 2 ^ 64) = true) : r = ⟨[], []⟩ := by
  have ha := (vals_cons.1 A.args).1
  obtain ⟨_, _, rfl, -⟩ := A.of (fun told pick => by simp only [Instr.step, ha, hp, guard, Option.bind_eq_bind, Option.bind_some, ite_true, Option.pure_def]; rfl); rfl
theorem At.prefetchMap {a : Src Nat} {n : Nat} (A : At e s (.prefetchMap a) [n] r s') (hp : (e.tmap n).isSome) : r = ⟨[], []⟩ := by
  have ha := (vals_cons.1 A.args).1
  obtain ⟨_, _, rfl, -⟩ := A.of (fun told pick => by simp only [Instr.step, ha, hp, true_or, guard, Option.bind_eq_bind, Option.bind_some, ite_true, Option.pure_def]; rfl); rfl
/-- An approximation gives a number within PTX's bound. -/
theorem At.approx {g : Float.Fn} {z : Bool} {d : Nat} {xs : List (Src Nat)} (A : At e s (.approx g z d xs) ns r s') (hl : xs.length = g.arity) (hy : ∃ y, Float.Holds g z ns y) : r = ⟨[], []⟩ ∧ ∃ y, Float.Holds g z ns y ∧ s'.regs d = some y := by
  have hs : xs.mapM (s.val e) = some ns := A.args
  obtain ⟨y, hy⟩ := hy
  classical
  obtain ⟨told, pick, h⟩ := A.took ⟨told0, ⟨fun _ => 0, fun g' z' ns' => if h : Float.Holds g' z' ns' y then some ⟨y, h⟩ else none⟩, _, _, by
    simp only [Instr.step, hl, hs, hy, guard, ↓reduceDIte, Option.bind_eq_bind, Option.bind_some, ite_true, Option.pure_def]; rfl⟩
  simp only [Instr.step, hl, hs, guard, Option.bind_eq_bind, Option.bind_some, ite_true, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨q, -, rfl, rfl⟩ := h
  exact ⟨rfl, q.1, q.2, by simp [TState.adv, TState.set]⟩
end

/-! ## A thread of the stream -/

/-- `n` bytes of block `c`'s shared array from byte `o`; `mb` those of an mbarrier. -/
noncomputable abbrev smw (k : Job) (c o n : Nat) : List Loc := (List.range n).map fun q => sm k c (o + q)
noncomputable abbrev mb (k : Job) (c o : Nat) : List Loc := smw k c o 8
/-- `n` bytes of buffer `b` from byte `o`. -/
abbrev glw (k : Job) (b : Buf) (o n : Nat) : List Loc := (List.range n).map fun q => gl k b (o + q)
/-- `n` bytes of the parameters from address `a`. -/
noncomputable abbrev plw (k : Job) (a n : Nat) : List Loc := (List.range n).map fun q => pl k (a + q)

section
variable {k : Job} {t : Thread k} (h : Setup k) {s s' : State} {ns : List Nat} {r : StepOut Loc}
include h

/-- A load's record and what it gives, from the places `f j` of its registers. -/
def Loaded (sem : Strength Rd) (w : Nat) (ds : List Nat) (f : Nat → List Loc) (r : StepOut Loc) (s' : State) : Prop :=
  ∃ (u : Nat → Val) (p : Nat → Nat), r = ⟨[(List.range ds.length).map fun j => .acc ⟨f j, .read sem .ret (u j)⟩], []⟩ ∧ ∀ j d, ds[j]? = some d → s'.regs d = some ((u j).loaded w (p j))

theorem At.ld_param {sem : Strength Rd} {w v : Nat} {ds : List Nat} {a : Src Nat} (A : At (env k t) s (.ld sem (.sp .param) w ds a) [v] r s') (hd : ds.Nodup) (hi : Inside v (w * ds.length)) (ha : v % (w * ds.length) = 0) (hal : 8 % (w * ds.length) = 0) :
    Loaded sem w ds (fun j => plw k (v + j * w) w) r s' := A.ld hd (h.param_elems t hi ha hal)
theorem At.ld_shared {sem : Strength Rd} {w o : Nat} {ds : List Nat} {a : Src Nat} (A : At (env k t) s (.ld sem (.sp .shared) w ds a) [1024 + o] r s') (hd : ds.Nodup) (ho : o + w * ds.length ≤ smBytes) (h0 : 0 < w * ds.length) (ha : o % (w * ds.length) = 0) (hal : 1024 % (w * ds.length) = 0) :
    Loaded sem w ds (fun j => smw k t.1 (o + j * w) w) r s' := A.ld hd (h.shared_elems t (.inl rfl) ho h0 ha hal)
theorem At.ld_global {sem : Strength Rd} {w o : Nat} {b : Buf} {ds : List Nat} {a : Src Nat} (A : At (env k t) s (.ld sem (.sp .global) w ds a) [b.addr k.ℓ + o] r s') (hd : ds.Nodup) (ho : o + w * ds.length ≤ b.bytes k.rows) (h0 : 0 < w * ds.length) (ha : (b.addr k.ℓ + o) % (w * ds.length) = 0) :
    Loaded sem w ds (fun j => glw k b (o + j * w) w) r s' := A.ld hd (h.global_elems t ho h0 ha)
theorem At.ld_generic {sem : Strength Rd} {w o : Nat} {b : Buf} {ds : List Nat} {a : Src Nat} (A : At (env k t) s (.ld sem .generic w ds a) [b.addr k.ℓ + o] r s') (hd : ds.Nodup) (ho : o + w * ds.length ≤ b.bytes k.rows) (h0 : 0 < w * ds.length) (ha : (b.addr k.ℓ + o) % (w * ds.length) = 0) :
    Loaded sem w ds (fun j => glw k b (o + j * w) w) r s' := A.ld hd (h.generic_elems t ho h0 ha)

theorem At.st_shared {sem : Strength Wr} {w o : Nat} {a : Src Nat} {xs : List (Src Nat)} {ys : List Nat} (A : At (env k t) s (.st sem (.sp .shared) w a xs) ((1024 + o) :: ys) r s') (ho : o + w * xs.length ≤ smBytes) (h0 : 0 < w * xs.length) (ha : o % (w * xs.length) = 0) (hal : 1024 % (w * xs.length) = 0) :
    r = ⟨[ys.zipIdx.map fun (y, j) => .acc ⟨smw k t.1 (o + j * w) w, .write sem (y % 2 ^ (8 * w))⟩], []⟩ := A.st (h.shared_elems t (.inl rfl) ho h0 ha hal)
theorem At.st_global {sem : Strength Wr} {w o : Nat} {b : Buf} {a : Src Nat} {xs : List (Src Nat)} {ys : List Nat} (A : At (env k t) s (.st sem (.sp .global) w a xs) ((b.addr k.ℓ + o) :: ys) r s') (ho : o + w * xs.length ≤ b.bytes k.rows) (h0 : 0 < w * xs.length) (ha : (b.addr k.ℓ + o) % (w * xs.length) = 0) :
    r = ⟨[ys.zipIdx.map fun (y, j) => .acc ⟨glw k b (o + j * w) w, .write sem (y % 2 ^ (8 * w))⟩], []⟩ := A.st (h.global_elems t ho h0 ha)

theorem At.atom_shared {sem : Strength (Rd × Wr)} {o d y : Nat} {op : AluOp} {a x : Src Nat} (A : At (env k t) s (.atom sem (.sp .shared) 4 (.alu op) d a [x]) [1024 + o, y] r s') (hop : (AtomOp.alu op).arity = 1) (ho : o + 4 ≤ smBytes) (ha : o % 4 = 0) :
    ∃ u p, r = ⟨[[.acc ⟨smw k t.1 o 4, .rmw sem (.atom (.alu op) [y % 2 ^ 32] 4) (some .ret) u⟩]], []⟩ ∧ s'.regs d = some (u.loaded 4 p) :=
  A.atom hop.symm (h.shared_bytes t (.inl rfl) ho (by omega) ha rfl)
theorem At.atom_global {sem : Strength (Rd × Wr)} {o d y : Nat} {b : Buf} {op : AluOp} {a x : Src Nat} (A : At (env k t) s (.atom sem (.sp .global) 4 (.alu op) d a [x]) [b.addr k.ℓ + o, y] r s') (hop : (AtomOp.alu op).arity = 1) (ho : o + 4 ≤ b.bytes k.rows) (ha : (b.addr k.ℓ + o) % 4 = 0) :
    ∃ u p, r = ⟨[[.acc ⟨glw k b o 4, .rmw sem (.atom (.alu op) [y % 2 ^ 32] 4) (some .ret) u⟩]], []⟩ ∧ s'.regs d = some (u.loaded 4 p) :=
  A.atom hop.symm (h.global_bytes t ho ⟨by omega, le_rfl⟩ ha)
theorem At.redAsync_global {sem : Strength (Rd × Wr)} {o y : Nat} {b : Buf} {op : AluOp} {a x : Src Nat} (A : At (env k t) s (.redAsync sem 4 (.alu op) a x none) [b.addr k.ℓ + o, y] r s') (hop : (AtomOp.alu op).arity = 1) (ho : o + 4 ≤ b.bytes k.rows) (ha : (b.addr k.ℓ + o) % 4 = 0) :
    ∃ u, r = ⟨[[.issue .elem]], [[⟨glw k b o 4, .rmw sem (.atom (.alu op) [y % 2 ^ 32] 4) none u⟩]]⟩ :=
  A.redAsync hop (h.global_bytes t ho ⟨by omega, le_rfl⟩ ha)
theorem At.spin_global {sem : Strength Rd} {o d p : Nat} {vs : List Nat} {b : Buf} {a : Src Nat} (hp : p ≠ d) (A : At (env k t) s (.spin sem (.sp .global) 4 d a [(.setp .ne 32 false, p, [.reg d, .imm 0])] p true) ((b.addr k.ℓ + o) :: vs) r s') (ho : o + 4 ≤ b.bytes k.rows) (ha : (b.addr k.ℓ + o) % 4 = 0) :
    ∃ u u' q, r = ⟨[[.acc ⟨glw k b o 4, .read sem (.test zero) u⟩], [.acc ⟨glw k b o 4, .read sem (.wait zero) u'⟩]], []⟩ ∧ s'.regs d = some (u'.loaded 4 q) :=
  A.spin hp (h.global_bytes t ho ⟨by omega, le_rfl⟩ ha)

/-- An mbarrier of the block, by its own window or the cluster's. -/
theorem Setup.mbar {w : Win} (hw : Near w) {o : Nat} (ho : o + 8 ≤ smBytes) (ha : o % 8 = 0) : (env k t).mbar w (1024 + o) = some (mb k t.1 o) := h.shared_bytes t hw ho (by omega) ha rfl
theorem At.mbInit_at {o n : Nat} {a x : Src Nat} (A : At (env k t) s (.mbInit a x) [1024 + o, n] r s') (hn : 0 < n % 2 ^ 32 ∧ n % 2 ^ 32 < 2 ^ 20) (ho : o + 8 ≤ smBytes) (ha : o % 8 = 0) : r = ⟨[[.acc ⟨mb k t.1 o, .fresh ⟨n % 2 ^ 32, hn⟩⟩]], []⟩ := A.mbInit hn (h.mbar (.inl rfl) ho ha)
theorem At.arrive_at {sem : Strength (Rd × Wr)} {o d n x : Nat} {a c tx : Src Nat} (A : At (env k t) s (.arrive sem (.sp .shared) d a c tx) [1024 + o, n, x] r s') (hn : 0 < n % 2 ^ 32 ∧ n % 2 ^ 32 < 2 ^ 20) (ho : o + 8 ≤ smBytes) (ha : o % 8 = 0) :
    ∃ u p, r = ⟨[[.acc ⟨mb k t.1 o, .rmw sem (.mb (n % 2 ^ 32) ((x % 2 ^ 32 : Nat) : Int)) (some .ret) u⟩]], []⟩ ∧ s'.regs d = some (Phase.state u p) := A.arrive hn (h.mbar (.inl rfl) ho ha)
theorem At.wait_at {c : Rd} {sc : Scope} {o d q n : Nat} {a x y : Src Nat} (A : At (env k t) s (.waitLoop c sc d a .parity x [] d false (some y)) [1024 + o, q, n] r s') (ho : o + 8 ≤ smBytes) (ha : o % 8 = 0) :
    ∃ u u', r = ⟨[[.acc ⟨mb k t.1 o, .read (.strong .relaxed sc) (.test (.parity (q % 2 == 1))) u⟩], [.acc ⟨mb k t.1 o, .read (.strong c sc) (.wait (.parity (q % 2 == 1))) u'⟩]], []⟩ ∧ s'.regs d = some 1 := A.waitLoop (h.mbar (.inl rfl) ho ha)
theorem At.commit_at {o : Nat} {a : Src Nat} (A : At (env k t) s (.commit a none) [1024 + o] r s') (ho : o + 8 ≤ smBytes) (ha : o % 8 = 0) : ∃ u, r = ⟨[[.issue .commit]], [[.signal (mb k t.1 o) (.mb 1 0) u]]⟩ := A.commit (h.mbar (.inr rfl) ho ha)
end

end Lachesis.MegaMhc
