import Kernels.MegaMoeEightGpus.Agree

/-! # When a meeting goes well

A meeting line records a failure only where the lanes that it finds are at another line or offer another operand, or where a shuffle finds no lane. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

variable {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec}

theorem fails_iff {r : Rec} : r.fails = false ↔ ∀ st ∈ r.own, Ev.fail ∉ st := by
  unfold StepOut.fails
  rw [List.any_eq_false]
  refine forall₂_congr fun st _ => ?_
  constructor
  · intro h hm; exact h (List.any_eq_true.2 ⟨_, hm, rfl⟩)
  · intro h hm
    obtain ⟨x, h1, h2⟩ := List.any_eq_true.1 hm
    cases x <;> first | exact h h1 | cases h2

/-- The lines at which the lanes offer one operand (`ArgOk`). -/
def askI : Instr Nat → Bool
  | .bar .. | .alloc .. | .dealloc .. | .tcLd .. => true
  | _ => false

/-- What the lane heard at its meeting: every lane found at its line, with its operand where the line checks it. -/
def Agreed (s : State) (i : Instr Nat) (r : Rec) : Prop := ∀ {l o y}, MeetR r l o y → ∀ q x, y q = some x → x.site = s.pc ∧ (askI i = true → x.arg = o.arg)

theorem sync_quiet {μ x : Nat} {ord : Bool} {told : Told} : ∀ st ∈ syncEvs e s μ x ord told, Ev.fail ∉ st := by
  intro st hs hf
  simp only [syncEvs, meetEv, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp at hf

theorem meet_meets {i' : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i' x ord told pick rest so ok = some (r, s')) : MeetR r (e.meet (i'.maskAt e s) s.meets) ⟨s.pc, x⟩ told.ins := by
  obtain ⟨-, h1, -⟩ := meetStep_read h
  dsimp only at h1
  rw [← h1]
  cases MeetOk s told.ins && ok <;> cases so <;> exact ⟨0, 0, rfl⟩

theorem meet_core {i i' : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i' x ord told pick rest so ok = some (r, s'))
    (ha : Agreed s i r) (hok : (∀ q o, told.ins q = some o → askI i = true → o.arg = x) → ok = true) (hso : r.own = syncEvs e s (i'.maskAt e s) x ord told ++ rest ++ [[.fail]] → so.isSome) (hr : ∀ st ∈ rest, Ev.fail ∉ st) : r.fails = false := by
  have hm := meet_meets h
  obtain ⟨-, h1, -⟩ := meetStep_read h
  dsimp only at h1
  have hc : (MeetOk s told.ins && ok) = true := by
    rw [Bool.and_eq_true]
    refine ⟨?_, hok fun q o ho hi => ((ha hm q o ho).2 hi)⟩
    unfold MeetOk Offers.all
    rw [List.all_eq_true]
    intro q _
    cases ho : told.ins q with
    | none => rfl
    | some o => simpa using (ha hm q o ho).1
  simp only [hc, ↓reduceIte] at h1
  cases so with
  | none =>
    exfalso
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1
    have := hso (by rw [← h1]; rfl); cases this
  | some u =>
    simp only [Option.isSome_some, ↓reduceIte] at h1
    rw [fails_iff, ← h1]
    intro st hs
    rcases List.mem_append.1 hs with hs | hs
    · exact sync_quiet st hs
    · exact hr st hs

/-- The meetings whose lines are the text's. -/
def meetForm : Instr Nat → Bool
  | .barWarp _ | .shfl .. | .vote .. | .elect .. | .redux .. | .bar _ _ .sync | .cluArrive _ | .cluWait | .alloc .. | .dealloc .. | .tcLd .. | .tcWait _ | .setmaxnreg | .stmatrix .. => true
  | _ => false
theorem meet_forms : ((List.range len).all fun p => (line p).2.mask.isNone || (meetForm (line p).2 && (line p).1.isNone)) = true := by decide +kernel

/-- What a meeting line needs besides: of its operands, and of what its lanes offer. -/
def Side (e : Env Nat Loc) (s : State) (r : Rec) : Instr Nat → Prop
  | .cluArrive _ => s.clu % 2 = 0
  | .cluWait => s.clu % 2 = 1
  | .bar b n _ => (s.barId e b).isSome ∧ ∀ v, s.val e n = some v → (e.barCount (v % 2 ^ 32) true).isSome
  | .stmatrix k tr _ xs => xs.length ∈ [1, 2, 4] ∧ ∀ {l o y}, MeetR r l o y → (e.matrixCells k tr xs.length y).isSome ∧ e.matrixOk xs.length y = true
  | .alloc .. | .dealloc .. | .tcLd .. | .setmaxnreg => ∃ r z, Valid e s r z
  | _ => True

/-- What a meeting line needs to have a step. -/
def SideV (e : Env Nat Loc) (s : State) : Instr Nat → Prop
  | .cluArrive _ => s.clu % 2 = 0
  | .cluWait => s.clu % 2 = 1
  | .bar b n _ => (s.barId e b).isSome ∧ ∀ v, s.val e n = some v → (e.barCount (v % 2 ^ 32) true).isSome
  | .stmatrix _ _ _ xs => xs.length ∈ [1, 2, 4]
  | .alloc .. | .dealloc .. | .tcLd .. | .setmaxnreg => ∃ r z, Valid e s r z
  | _ => True

theorem meetStep_some {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} {m : Src Nat} {v : Nat} (hm : i.mask = some m) (hv : s.val e m = some v) (hf : v % 2 ^ 32 = full) : ∃ q, meetStep e s i x ord told pick rest so ok = some q := by
  simp only [meetStep, hm, hv, hf, full_names, guard, Option.bind_eq_bind, Option.bind_some, ↓reduceIte, Option.pure_def]
  exact ⟨_, rfl⟩

/-- Where a warp has all its lanes, it elects one. -/
theorem elects_one (h : e.lanes = full) : ∃ l, e.elected full = some l := by
  have h1 : e.mates full = List.finRange 32 := by unfold Env.mates; rw [h]; decide +kernel
  unfold Env.elected Env.peers
  rw [h1, List.length_finRange]
  exact ⟨_, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact Nat.mod_lt _ (by decide))⟩

namespace Nx
variable (N : Nx e ρ s r s')
include N

/-- A line with a step takes one. -/
theorem takes (h : ∃ r z, Valid e s r z) : Valid e s r s' := by
  rcases N.next with h1 | h1
  · exact h1
  · obtain ⟨r', z, h⟩ := h; exact absurd h (h1.noStep.2 r' z)

theorem valid_of {i : Instr Nat} (hl : line s.pc = (none, i)) {told : Told} {pick : Pick} {q : Rec × State} (h : i.step e s told pick = some q) : ∃ r z, Valid e s r z := by
  refine ⟨q.1, q.2, ?_⟩
  unfold Valid; rw [N.fetch, hl]
  exact ⟨told, pick, by simpa [step, Guard.eval] using h⟩

theorem mask_full {i : Instr Nat} (hl : line s.pc = (none, i)) (hm : i.mask.isSome) : ∃ m v, i.mask = some m ∧ s.val e m = some v ∧ v % 2 ^ 32 = full := (N.masks hl hm).2

/-- **A meeting line has a step**, whatever its lanes offer. -/
theorem meets_valid {i : Instr Nat} (hl : line s.pc = (none, i)) (hm : i.mask.isSome) (hform : meetForm i = true) (hs : SideV e s i) (hlanes : e.lanes = full) : Valid e s r s' := by
  obtain ⟨m, v, hm1, hv, hf⟩ := N.mask_full hl hm
  have go : ∀ {i' : Instr Nat} {x ord told pick rest so ok}, i' = i → ∃ q, meetStep e s i' x ord told pick rest so ok = some q := fun h => by subst h; exact meetStep_some hm1 hv hf
  let told0 : Told := ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩
  let pick0 : Pick := .all
  have opv : ∀ a ∈ i.srcs, ∃ v, s.val e a = some v := fun a ha => by obtain ⟨t, -, h⟩ := N.reads hl a (by simpa [Guard.srcs] using ha); exact ⟨_, h⟩
  have took : (∃ r z, Valid e s r z) → Valid e s r s' := fun h => N.takes h
  cases i with
  | barWarp mk =>
    obtain rfl : mk = m := Option.some.inj hm1
    obtain ⟨q, hq⟩ := go (x := 0) (ord := true) (told := told0) (pick := pick0) (rest := []) (so := some s) (ok := true) rfl
    exact took (N.valid_of hl (told := told0) (pick := pick0) (by simp only [Instr.step, hv, hf, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]; exact hq))
  | shfl md d p a b c mk =>
    obtain ⟨va, hva⟩ := opv a (by simp [Instr.srcs])
    obtain ⟨vb, hvb⟩ := opv b (by simp [Instr.srcs])
    obtain ⟨vc, hvc⟩ := opv c (by simp [Instr.srcs])
    obtain ⟨q, hq⟩ := go (i' := .shfl md d p a b c mk) (x := va % 2 ^ 32) (ord := false) (told := told0) (pick := pick0) (rest := []) (so := (told0.ins ⟨(shflSrc md e.lane vb vc).1 % 32, Nat.mod_lt _ (by decide)⟩).map fun o =>
      (s.set d o.arg).set p (if (shflSrc md e.lane vb vc).2 then 1 else 0)) (ok := true) rfl
    exact took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by simp only [Instr.step, hva, hvb, hvc, Option.bind_eq_bind, Option.bind_some]; exact hq))
  | vote md d a neg mk =>
    obtain ⟨va, hva⟩ := opv a (by simp [Instr.srcs])
    obtain ⟨q, hq⟩ := go (i' := .vote md d a neg mk) (x := if (va != 0) != neg then 1 else 0) (ord := false) (told := told0) (pick := pick0) (rest := []) (so := some (s.set d (voteOf md told0.ins))) (ok := true) rfl
    exact took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by simp only [Instr.step, hva, Option.bind_eq_bind, Option.bind_some]; exact hq))
  | redux o e0 d a mk =>
    obtain ⟨va, hva⟩ := opv a (by simp [Instr.srcs])
    obtain ⟨q, hq⟩ := go (i' := .redux o e0 d a mk) (x := va % 2 ^ 32) (ord := false) (told := told0) (pick := pick0) (rest := []) (so := some (s.set d (reduxOf o e0 told0.ins))) (ok := true) rfl
    exact took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by simp only [Instr.step, hva, Option.bind_eq_bind, Option.bind_some]; exact hq))
  | elect d p mk =>
    obtain ⟨vm, hvm⟩ := opv mk (by simp [Instr.srcs])
    obtain rfl : mk = m := Option.some.inj hm1
    obtain rfl := Option.some.inj (hvm.symm.trans hv)
    obtain ⟨l, hel⟩ := elects_one hlanes
    obtain ⟨q, hq⟩ := go (i' := .elect d p mk) (x := 0) (ord := false) (told := told0) (pick := pick0) (rest := []) (so := some ((s.set d l).set p (if l = e.lane then 1 else 0))) (ok := true) rfl
    exact took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by simp only [Instr.step, hvm, hf, hel, Option.bind_eq_bind, Option.bind_some]; exact hq))
  | bar b n f =>
    obtain ⟨vn, hvn⟩ := opv n (by simp [Instr.srcs])
    obtain ⟨id, hid⟩ := Option.isSome_iff_exists.1 hs.1
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hs.2 vn hvn)
    cases f with
    | sync =>
      have hsy : ((BarForm.sync : BarForm Nat) != BarForm.arrive) = true := by decide
      obtain ⟨q, hq⟩ := go (i' := .bar b n .sync) (x := id.val) (ord := false) (told := told0) (pick := pick0) (rest := barEvs (e.bar id) (vn % 2 ^ 32, none) 0 c (weight e) true (told0.own 2) (told0.own 3)) (so := some s) (ok := ArgOk id.val told0.ins) rfl
      exact took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by
        simp only [Instr.step, hid, hvn, Option.bind_eq_bind, Option.bind_some, hsy, hc, Option.pure_def]; exact hq))
    | _ => cases hform
  | cluArrive o =>
    obtain ⟨q, hq⟩ := go (i' := .cluArrive o) (x := 0) (ord := false) (told := told0) (pick := pick0) (rest := [[.acc ⟨[e.round (s.clu / 2)], .rmw (.strong (.relaxed, o) .cluster) .rendezvousArrive none (told0.own 2)⟩]]) (so := some { s with clu := s.clu + 1 }) (ok := true) rfl
    exact took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by simp only [Instr.step, show s.clu % 2 = 0 from hs, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]; exact hq))
  | cluWait =>
    obtain ⟨q, hq⟩ := go (i' := .cluWait) (x := 0) (ord := false) (told := told0) (pick := pick0) (rest := [[.acc ⟨[e.round (s.clu / 2)], .read (.strong .acquire .cluster) (.wait (.reached e.cluSize)) (told0.own 2)⟩]]) (so := some { s with clu := s.clu + 1 }) (ok := true) rfl
    exact took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by simp only [Instr.step, show s.clu % 2 = 1 from hs, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]; exact hq))
  | alloc a n =>
    exact took hs
  | dealloc a n =>
    exact took hs
  | tcLd sh pk ds t o h0 =>
    exact took hs
  | tcWait b =>
    obtain ⟨q, hq⟩ := go (i' := .tcWait b) (x := 0) (ord := false) (told := told0) (pick := pick0) (rest := [[.asyncWait (.tc b)]]) (so := some s) (ok := true) rfl
    exact took (N.valid_of hl (told := told0) (pick := pick0) (by simpa only [Instr.step] using hq))
  | setmaxnreg =>
    exact took hs
  | stmatrix k tr a xs =>
    obtain ⟨va, hva⟩ := opv a (by simp [Instr.srcs])
    have hs1 : xs.length ∈ [1, 2, 4] := hs
    obtain ⟨vs, hvs⟩ : ∃ vs, xs.mapM (s.val e) = some vs := Option.isSome_iff_exists.1 (Front.mapM_isSome fun a ha => by obtain ⟨v, h⟩ := opv a (by simp [Instr.srcs, ha]); rw [h]; rfl)
    let ws := vs.flatMap fun w => (List.range (4 / k)).map fun h => bits w (8 * k * h) (8 * k)
    let mm : Told → List (List (Ev Loc)) × Option State := fun told => match e.matrixCells k tr xs.length told.ins with
      | some ls => ([(ls.zip ws).map fun (fp, v) => .acc ⟨fp, .write .weak v⟩], some s)
      | none => ([], none)
    have hstep : ∀ told pick, (Instr.stmatrix k tr a xs).step e s told pick = meetStep e s (.stmatrix k tr a xs) va false told pick (mm told).1 (mm told).2 (e.matrixOk xs.length told.ins) := fun told pick => by
      simp only [Instr.step, hva, hvs, hs1, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some, mm]
      cases e.matrixCells k tr xs.length told.ins <;> rfl
    obtain ⟨q, hq⟩ := go (i' := .stmatrix k tr a xs) (x := va) (ord := false) (told := told0) (pick := pick0) (rest := (mm told0).1) (so := (mm told0).2) (ok := e.matrixOk xs.length told0.ins) rfl
    exact took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by rw [hstep]; exact hq))
  | _ => cases hform

/-- **A meeting goes well** where the lanes that it finds are at its line with its operands. -/
theorem meets_well {i : Instr Nat} (hl : line s.pc = (none, i)) (hm : i.mask.isSome) (hform : meetForm i = true) (ha : Agreed s i r) (hs : Side e s r i) (hlanes : e.lanes = full)
    (hfull : (∃ (k : Nat) (sm : Strength Rd) (v : Val), r.own[k]? = some [Ev.acc ⟨[e.meet full s.meets], .read sm (.wait (.reached (e.peers full))) v⟩]) → ∀ {l o y}, MeetR r l o y → ∀ q, (y q).isSome) : r.fails = false := by
  obtain ⟨m, v, hm1, hv, hf⟩ := N.mask_full hl hm
  have go : ∀ {i' : Instr Nat} {x ord told pick rest so ok}, i' = i → ∃ q, meetStep e s i' x ord told pick rest so ok = some q := fun h => by subst h; exact meetStep_some hm1 hv hf
  let told0 : Told := ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩
  let pick0 : Pick := .all
  have opv : ∀ a ∈ i.srcs, ∃ v, s.val e a = some v := fun a ha => by obtain ⟨t, -, h⟩ := N.reads hl a (by simpa [Guard.srcs] using ha); exact ⟨_, h⟩
  have took : (∃ r z, Valid e s r z) → Took e s i r s' := fun h => Flow.took (by rw [N.fetch, hl]) rfl (N.takes h)
  have argok : ∀ {told : Told} {x : Nat}, askI i = true → (∀ q o, told.ins q = some o → askI i = true → o.arg = x) → ArgOk x told.ins = true := fun hi hq => by
    unfold ArgOk Offers.all
    rw [List.all_eq_true]
    intro j _
    cases ho : Told.ins _ j with
    | none => rfl
    | some o => simpa using hq j o ho hi
  have agree_ok : ∀ {told : Told} {μ x : Nat} {i' : Instr Nat}, askI i' = true → Agreed s i' ⟨[[meetEv e s μ x told.ins], [.fail]], []⟩ → (MeetOk s told.ins && ArgOk x told.ins) = false → False := fun {told μ x i'} hi ha h1 => by
    have hm : MeetR (⟨[[meetEv e s μ x told.ins], [.fail]], []⟩ : Rec) (e.meet μ s.meets) ⟨s.pc, x⟩ told.ins := ⟨0, 0, rfl⟩
    have : (MeetOk s told.ins && ArgOk x told.ins) = true := by
      rw [Bool.and_eq_true]
      unfold MeetOk ArgOk Offers.all
      rw [List.all_eq_true, List.all_eq_true]
      constructor <;> intro j _ <;> cases ho : told.ins j with
      | none => rfl
      | some o => first | simpa using (ha hm j o ho).1 | simpa using (ha hm j o ho).2 hi
    rw [this] at h1; cases h1
  cases i with
  | barWarp mk =>
    obtain rfl : mk = m := Option.some.inj hm1
    obtain ⟨q, hq⟩ := go (x := 0) (ord := true) (told := told0) (pick := pick0) (rest := []) (so := some s) (ok := true) rfl
    obtain ⟨told, pick, h⟩ := took (N.valid_of hl (told := told0) (pick := pick0) (by simp only [Instr.step, hv, hf, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]; exact hq))
    simp only [Instr.step, hv, hf, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
    exact meet_core h ha (fun _ => rfl) (fun _ => rfl) (by simp)
  | shfl md d p a b c mk =>
    obtain ⟨va, hva⟩ := opv a (by simp [Instr.srcs])
    obtain ⟨vb, hvb⟩ := opv b (by simp [Instr.srcs])
    obtain ⟨vc, hvc⟩ := opv c (by simp [Instr.srcs])
    obtain ⟨q, hq⟩ := go (i' := .shfl md d p a b c mk) (x := va % 2 ^ 32) (ord := false) (told := told0) (pick := pick0) (rest := []) (so := (told0.ins ⟨(shflSrc md e.lane vb vc).1 % 32, Nat.mod_lt _ (by decide)⟩).map fun o =>
      (s.set d o.arg).set p (if (shflSrc md e.lane vb vc).2 then 1 else 0)) (ok := true) rfl
    obtain ⟨told, pick, h⟩ := took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by simp only [Instr.step, hva, hvb, hvc, Option.bind_eq_bind, Option.bind_some]; exact hq))
    simp only [Instr.step, hva, hvb, hvc, Option.bind_eq_bind, Option.bind_some] at h
    refine meet_core h ha (fun _ => rfl) (fun ho => ?_) (by simp)
    rw [Option.isSome_map]
    rw [N.whole hl rfl] at ho
    exact hfull ⟨1, Strength.weak, told.own 1, by rw [ho]; rfl⟩ (l := e.meet full s.meets) (o := ⟨s.pc, va % 2 ^ 32⟩) ⟨0, 0, by rw [ho]; rfl⟩ _
  | vote md d a neg mk =>
    obtain ⟨va, hva⟩ := opv a (by simp [Instr.srcs])
    obtain ⟨q, hq⟩ := go (i' := .vote md d a neg mk) (x := if (va != 0) != neg then 1 else 0) (ord := false) (told := told0) (pick := pick0) (rest := []) (so := some (s.set d (voteOf md told0.ins))) (ok := true) rfl
    obtain ⟨told, pick, h⟩ := took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by simp only [Instr.step, hva, Option.bind_eq_bind, Option.bind_some]; exact hq))
    simp only [Instr.step, hva, Option.bind_eq_bind, Option.bind_some] at h
    exact meet_core h ha (fun _ => rfl) (fun _ => rfl) (by simp)
  | redux o e0 d a mk =>
    obtain ⟨va, hva⟩ := opv a (by simp [Instr.srcs])
    obtain ⟨q, hq⟩ := go (i' := .redux o e0 d a mk) (x := va % 2 ^ 32) (ord := false) (told := told0) (pick := pick0) (rest := []) (so := some (s.set d (reduxOf o e0 told0.ins))) (ok := true) rfl
    obtain ⟨told, pick, h⟩ := took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by simp only [Instr.step, hva, Option.bind_eq_bind, Option.bind_some]; exact hq))
    simp only [Instr.step, hva, Option.bind_eq_bind, Option.bind_some] at h
    exact meet_core h ha (fun _ => rfl) (fun _ => rfl) (by simp)
  | elect d p mk =>
    obtain ⟨vm, hvm⟩ := opv mk (by simp [Instr.srcs])
    obtain rfl : mk = m := Option.some.inj hm1
    obtain rfl := Option.some.inj (hvm.symm.trans hv)
    obtain ⟨l, hel⟩ := elects_one hlanes
    obtain ⟨q, hq⟩ := go (i' := .elect d p mk) (x := 0) (ord := false) (told := told0) (pick := pick0) (rest := []) (so := some ((s.set d l).set p (if l = e.lane then 1 else 0))) (ok := true) rfl
    obtain ⟨told, pick, h⟩ := took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by simp only [Instr.step, hvm, hf, hel, Option.bind_eq_bind, Option.bind_some]; exact hq))
    simp only [Instr.step, hvm, hf, hel, Option.bind_eq_bind, Option.bind_some] at h
    exact meet_core h ha (fun _ => rfl) (fun _ => rfl) (by simp)
  | bar b n f =>
    obtain ⟨vn, hvn⟩ := opv n (by simp [Instr.srcs])
    obtain ⟨id, hid⟩ := Option.isSome_iff_exists.1 hs.1
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hs.2 vn hvn)
    cases f with
    | sync =>
      have hsy : ((BarForm.sync : BarForm Nat) != BarForm.arrive) = true := by decide
      obtain ⟨q, hq⟩ := go (i' := .bar b n .sync) (x := id.val) (ord := false) (told := told0) (pick := pick0) (rest := barEvs (e.bar id) (vn % 2 ^ 32, none) 0 c (weight e) true (told0.own 2) (told0.own 3)) (so := some s) (ok := ArgOk id.val told0.ins) rfl
      obtain ⟨told, pick, h⟩ := took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by
        simp only [Instr.step, hid, hvn, Option.bind_eq_bind, Option.bind_some, hsy, hc, Option.pure_def]; exact hq))
      simp only [Instr.step, hid, hvn, Option.bind_eq_bind, Option.bind_some, hsy, hc, Option.pure_def] at h
      exact meet_core h ha (argok rfl) (fun _ => rfl) (by simp [barEvs])
    | _ => cases hform
  | cluArrive o =>
    obtain ⟨q, hq⟩ := go (i' := .cluArrive o) (x := 0) (ord := false) (told := told0) (pick := pick0) (rest := [[.acc ⟨[e.round (s.clu / 2)], .rmw (.strong (.relaxed, o) .cluster) .rendezvousArrive none (told0.own 2)⟩]]) (so := some { s with clu := s.clu + 1 }) (ok := true) rfl
    obtain ⟨told, pick, h⟩ := took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by simp only [Instr.step, show s.clu % 2 = 0 from hs, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]; exact hq))
    simp only [Instr.step, show s.clu % 2 = 0 from hs, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
    exact meet_core h ha (fun _ => rfl) (fun _ => rfl) (by simp)
  | cluWait =>
    obtain ⟨q, hq⟩ := go (i' := .cluWait) (x := 0) (ord := false) (told := told0) (pick := pick0) (rest := [[.acc ⟨[e.round (s.clu / 2)], .read (.strong .acquire .cluster) (.wait (.reached e.cluSize)) (told0.own 2)⟩]]) (so := some { s with clu := s.clu + 1 }) (ok := true) rfl
    obtain ⟨told, pick, h⟩ := took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by simp only [Instr.step, show s.clu % 2 = 1 from hs, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]; exact hq))
    simp only [Instr.step, show s.clu % 2 = 1 from hs, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
    exact meet_core h ha (fun _ => rfl) (fun _ => rfl) (by simp)
  | alloc a n =>
    obtain ⟨told, pick, h⟩ := took hs
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, h⟩ := h
    obtain ⟨rs, h0, ⟨-, rfl, -⟩ | ⟨h1, rfl, -⟩⟩ := tcStep_cases h
    · have hq : ∀ st ∈ rs, Ev.fail ∉ st := by
        split at h0
        · split at h0
          · cases h0
            repeat rw [List.forall_mem_append]
            refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp
          · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h0
            obtain ⟨_, -, _, -, rfl⟩ := h0
            repeat rw [List.forall_mem_append]
            refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
            all_goals first | (split <;> simp) | simp
        · cases h0; simp
      rw [fails_iff, List.forall_mem_append, List.forall_mem_append]
      exact ⟨sync_quiet, hq, by simp⟩
    · exfalso; exact agree_ok rfl ha h1
  | dealloc a n =>
    obtain ⟨told, pick, h⟩ := took hs
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, _, -, h⟩ := h
    obtain ⟨rs, h0, ⟨-, rfl, -⟩ | ⟨h1, rfl, -⟩⟩ := tcStep_cases h
    · have hq : ∀ st ∈ rs, Ev.fail ∉ st := by
        split at h0
        · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h0
          obtain ⟨_, -, rfl⟩ := h0
          simp
        · cases h0; simp
      rw [fails_iff, List.forall_mem_append, List.forall_mem_append]
      exact ⟨sync_quiet, hq, fun st hs => by rw [Env.mem_peerWait hs]; simp⟩
    · exfalso; exact agree_ok rfl ha h1
  | tcLd sh pk ds t o h0 =>
    obtain ⟨told, pick, h⟩ := took hs
    simp only [Instr.step, tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, ⟨r1, z⟩, h, h2, -⟩ := h
    have hr1 : r1.fails = false := meet_core h (i := .tcLd sh pk ds t o h0) (fun {l o y} hm => ha (by rw [← h2]; obtain ⟨k, j, hk⟩ := hm; exact ⟨k + 1, j, hk⟩)) (argok rfl) (fun _ => rfl) (by simp)
    rw [fails_iff] at hr1 ⊢
    rw [← h2]
    intro st hst
    rcases List.mem_cons.1 hst with rfl | hst
    · simp
    · exact hr1 st hst
  | tcWait b =>
    obtain ⟨q, hq⟩ := go (i' := .tcWait b) (x := 0) (ord := false) (told := told0) (pick := pick0) (rest := [[.asyncWait (.tc b)]]) (so := some s) (ok := true) rfl
    obtain ⟨told, pick, h⟩ := took (N.valid_of hl (told := told0) (pick := pick0) (by simpa only [Instr.step] using hq))
    simp only [Instr.step] at h
    exact meet_core h ha (fun _ => rfl) (fun _ => rfl) (by simp)
  | setmaxnreg =>
    obtain ⟨told, pick, h⟩ := took hs
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact meet_core h ha (fun _ => rfl) (fun _ => rfl) (by simp)
  | stmatrix k tr a xs =>
    obtain ⟨va, hva⟩ := opv a (by simp [Instr.srcs])
    obtain ⟨hs1, hs2⟩ := hs
    obtain ⟨vs, hvs⟩ : ∃ vs, xs.mapM (s.val e) = some vs := Option.isSome_iff_exists.1 (Front.mapM_isSome fun a ha => by obtain ⟨v, h⟩ := opv a (by simp [Instr.srcs, ha]); rw [h]; rfl)
    let ws := vs.flatMap fun w => (List.range (4 / k)).map fun h => bits w (8 * k * h) (8 * k)
    let mm : Told → List (List (Ev Loc)) × Option State := fun told => match e.matrixCells k tr xs.length told.ins with
      | some ls => ([(ls.zip ws).map fun (fp, v) => .acc ⟨fp, .write .weak v⟩], some s)
      | none => ([], none)
    have hstep : ∀ told pick, (Instr.stmatrix k tr a xs).step e s told pick = meetStep e s (.stmatrix k tr a xs) va false told pick (mm told).1 (mm told).2 (e.matrixOk xs.length told.ins) := fun told pick => by
      simp only [Instr.step, hva, hvs, hs1, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some, mm]
      cases e.matrixCells k tr xs.length told.ins <;> rfl
    obtain ⟨q, hq⟩ := go (i' := .stmatrix k tr a xs) (x := va) (ord := false) (told := told0) (pick := pick0) (rest := (mm told0).1) (so := (mm told0).2) (ok := e.matrixOk xs.length told0.ins) rfl
    obtain ⟨told, pick, h⟩ := took (N.valid_of hl (told := told0) (pick := pick0) (q := q) (by rw [hstep]; exact hq))
    rw [hstep] at h
    obtain ⟨h1, h2⟩ := hs2 (meet_meets h)
    obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 h1
    refine meet_core h ha (fun _ => h2) (fun _ => by simp only [mm, hls]; rfl) ?_
    simp only [mm, hls]
    simp
  | _ => cases hform
end Nx

end Lachesis.MegaMoeEightGpus
