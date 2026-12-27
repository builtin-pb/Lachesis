import Kernels.GatedDelta.TruthSpans

/-! # Which lines can write the bytes of the handle

A line that names shared memory by an address off them, or that names no shared memory, does not. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

def Held (l : Loc) : Prop := ∃ c o, l = sm c o ∧ 560 ≤ o ∧ o < 564

theorem held_iff {c : Nat} {l : Loc} (h : l ∈ handle c) : Held l := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  rw [List.mem_range] at hj
  exact ⟨c, 560 + j, rfl, by omega, by omega⟩

def wet : Win → Bool
  | .sp .shared | .cluster | .generic => true
  | _ => false

theorem held_at (s : Setup k d) {t : Thread k} {w : Win} {al n : Nat} {l : Loc} (h : (env k d t).locate w al n = some l) (hl : Held l) :
    w = .generic ∨ (w = .sp .shared ∨ w = .cluster) ∧ 1584 ≤ n ∧ n < 1588 := by
  have sh : ∀ {c a}, (d.vars k.dyn).locate c t.2 .shared al a = some l → 1584 ≤ a ∧ a < 1588 := by
    intro c a h
    rw [Vars.locate, s.sharedVars] at h
    simp only [List.findSome?_cons, List.findSome?_nil] at h
    split at h
    · rename_i b hb
      split at hb
      · rename_i hg
        cases hb; cases h
        obtain ⟨c', o, h1, h2, h3⟩ := hl
        simp only [sm, Loc.byte.injEq] at h1
        simp only [smemVar, Bool.and_eq_true, decide_eq_true_eq] at hg h1
        omega
      · cases hb
    · cases h
  have other : ∀ {sp c a}, sp ≠ .shared → (d.vars k.dyn).locate c t.2 sp al a = some l → False := by
    intro sp c a hs h
    unfold Vars.locate at h
    obtain ⟨v, hv, hf⟩ := List.exists_of_findSome?_eq_some h
    have hs' : v.space = sp := by simpa using (List.mem_filter.1 hv).2
    split at hf
    · rename_i hg
      cases hf
      obtain ⟨c', o, h1, -⟩ := hl
      simp only [sm, Loc.byte.injEq, hs'] at h1
      cases sp <;> simp at h1 hs
    · cases hf
  have h' : k.locate d t.1 t.2 w al n = some l := h
  rcases w with _ | w | _
  · exact .inl rfl
  · cases w
    case shared =>
      simp only [KLaunch.locate, Vars.locateIn] at h'
      split at h'
      · rename_i hc
        rw [s.rank] at hc
        have := sh h'
        refine .inr ⟨.inl rfl, ?_⟩
        have e := Nat.div_add_mod n PTX.ctaSharedWindow
        rw [hc, Nat.mul_zero] at e; omega
      · cases h'
    case tmem =>
      simp only [KLaunch.locate, Vars.locateIn] at h'
      split at h'
      · cases h'; obtain ⟨c', o, h1, -⟩ := hl; cases h1
      · cases h'
    case global =>
      rw [s.global] at h
      unfold KLaunch.allocLoc at h
      split at h
      · obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
        obtain ⟨-, rfl⟩ := h
        obtain ⟨c', o, h1, -⟩ := hl; cases h1
      · cases h
    all_goals exact (other (by decide) h').elim
  · simp only [KLaunch.locate, Vars.locateIn] at h'
    split at h'
    · rename_i hc
      rw [show PTX.vol k.clusters.shape = 1 from s.vol] at hc
      have := sh h'
      refine .inr ⟨.inr rfl, ?_⟩
      have e := Nat.div_add_mod n PTX.ctaSharedWindow
      rw [Nat.lt_one_iff.1 hc, Nat.mul_zero] at e; omega
    · cases h'

/-- An environment that names no shared byte. -/
def dryEnv (e : Env Nat Loc) : Env Nat Loc := { e with locate := fun w al n => bif wet w then none else e.locate w al n }

/-- The record writes no byte of a handle. -/
def Dry (r : Rec) : Prop :=
  (∀ st ∈ r.own, ∀ b : Access Loc Empty .thread, .acc b ∈ st → b.op.writes → ∀ l ∈ b.fp, ¬Held l) ∧ ∀ us ∈ r.unit, ∀ b ∈ us, b.op.writes → ∀ l ∈ b.fp, ¬Held l

/-- Lines that name no shared memory. -/
def arid : Instr Nat → Bool
  | .ld .. | .waitLoop .. | .ldmatrix .. | .stmatrix .. | .mbInit .. | .cpAsync .. | .cpArrive .. | .cpBulk .. | .commit .. | .mma .. | .alloc .. => false
  | .st _ w _ _ _ | .arrive _ w _ _ _ _ | .tmapReplace w _ _ _ => !wet w
  | _ => true

theorem arid_step {e : Env Nat Loc} {s : State} {u : Told} {v : Pick} {i : Instr Nat} (hf : fits i = true) (ht : arid i = true) :
    Instr.step (dryEnv e) s u v i = Instr.step e s u v i := by
  cases i <;> simp only [fits, arid, Bool.false_eq_true] at hf ht
  case st w _ _ _ => rcases w with _ | w | _ <;> first | rfl | (cases w <;> first | rfl | cases ht) | cases ht
  case arrive w _ _ _ _ => rcases w with _ | w | _ <;> first | rfl | (cases w <;> first | rfl | cases ht) | cases ht
  case tmapReplace w _ _ _ => rcases w with _ | w | _ <;> first | rfl | (cases w <;> first | rfl | cases ht) | cases ht
  all_goals rfl

/-- The shared addresses a line writes at, with their sizes; a box's copy from its first byte on. -/
def aims : Instr Nat → List (Src Nat × Nat)
  | .st _ _ w a xs => [(a, w * xs.length)]
  | .arrive _ _ _ a _ _ => [(a, 8)]
  | .mbInit a _ => [(a, 8)]
  | .cpAsync a _ w _ => [(a, w)]
  | .cpArrive _ a => [(a, 8)]
  | .commit a _ => [(a, 8)]
  | .cpBulk _ _ _ _ _ mb _ _ => mb.toList.map fun a => (a, 8)
  | _ => []

/-- An address off the handle. -/
def Clear (v n : Nat) : Prop := v + n ≤ 1584 ∨ 1588 ≤ v

theorem held_bytes (s : Setup k d) {t : Thread k} {w : Win} {al m n : Nat} {ls : List Loc} (hw : w ≠ .generic) (h : (env k d t).bytes w al m n = some ls) (c : Clear n m) : ∀ l ∈ ls, ¬Held l := by
  intro l hl hh
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨j, hj, h⟩ := mapM_mem h l hl
  rw [List.mem_range] at hj
  have := (held_at s h hh).resolve_left hw
  unfold Clear at c
  omega

theorem held_elems (s : Setup k d) {t : Thread k} {w : Win} {b m n : Nat} {ls : List (List Loc)} (hw : w ≠ .generic) (h : (env k d t).elems w b m n = some ls) (c : Clear n (b * m)) : ∀ fp ∈ ls, ∀ l ∈ fp, ¬Held l := by
  intro fp hfp l hl hh
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨i, hi, h⟩ := mapM_mem h fp hfp
  obtain ⟨j, hj, h⟩ := mapM_mem h l hl
  rw [List.mem_range] at hi hj
  have := (held_at s h hh).resolve_left hw
  have h1 : (i + 1) * b ≤ m * b := Nat.mul_le_mul_right b hi
  rw [Nat.succ_mul, Nat.mul_comm m b] at h1
  unfold Clear at c
  omega

theorem Dry.nil : Dry ⟨[], []⟩ := ⟨by simp, by simp⟩

theorem arid_dry (h : Setup k d) {t : Thread k} {s z : State} {u : Told} {v : Pick} {i : Instr Nat} {r : Rec} (hf : fits i = true) (ht : arid i = true)
    (hs : Instr.step (env k d t) s u v i = some (r, z)) : Dry r := by
  have np : d.paired = false := by rw [h.program]; rfl
  have hpr := env_pair np t
  rw [← arid_step hf ht] at hs
  obtain ⟨hu, pre, sync, post, he, hsy, hpre, hpost⟩ := instr_fp (env := dryEnv (env k d t)) (by exact hpr) hs (by rfl)
  have no : ∀ {l}, (∀ c o, l ≠ sm c o) → ¬Held l := fun h ⟨c, o, e, _⟩ => h c o e
  have place : ∀ {l}, Placed (dryEnv (env k d t)) i true l → ¬Held l := by
    rintro l (⟨w, al, n, hl, hw⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | hl | hl)
    · simp only [dryEnv] at hl
      cases hw : wet w <;> rw [hw] at hl
      · intro hh
        rcases held_at h hl hh with rfl | ⟨rfl | rfl, -⟩ <;> cases hw
      · cases hl
    · exact no fun _ _ h => by cases h
    · exact no fun _ _ h => by cases h
    · obtain ⟨_, _, rfl⟩ := KLaunch.env_alloc (t := t.2.val) hl; exact no fun _ _ h => by cases h
    · obtain rfl : l = .wg t.1 (t.2 / 128) := (Option.some.inj hl).symm; exact no fun _ _ h => by cases h
  have hb : ∀ {sy la : Bool} {b : Access Loc Empty .thread}, Beside (Placed (dryEnv (env k d t)) i) (dryEnv (env k d t)) s (i.maskAt (dryEnv (env k d t)) s) sy la (.acc b) →
      b.op.writes → ∀ l ∈ b.fp, ¬Held l := by
    rintro sy la b (hb | ⟨-, -, hfp, -⟩) hw l hl
    · exact place (by simpa [hw] using hb l hl)
    · rw [hfp, List.mem_singleton] at hl; subst hl; exact no fun _ _ h => by cases h
  refine ⟨fun st hst b hbs hw l hl => ?_, fun us hus b hb hw l hl => place (by simpa [hw] using hu us hus b hb l hl)⟩
  rw [he, List.mem_append, List.mem_append] at hst
  rcases hst with (hst | hst) | hst
  · exact hb (hpre st hst _ hbs) hw l hl
  · rcases hsy with rfl | ⟨x, ord, told, rfl⟩
    · simp at hst
    · simp only [syncEvs, meetEv, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl <;> simp at hbs <;> subst hbs <;> simp at hl <;> subst hl <;> exact no fun _ _ h => by cases h
  · exact hb (hpost st hst _ hbs) hw l hl

/-- A tile's bytes lie from the row of its first one on. -/
theorem tile_from {m : Tmap} {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)} (h : m.bytes cs sh = some ps) : ∀ p ∈ ps, sh / 128 ≤ p.2 / 128 := by
  unfold Tmap.bytes at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, -, _, -, _, hg, rfl⟩ := h
  have hok : m.Ok := by
    unfold guard at hg
    split at hg
    · rename_i h; exact h.1
    · cases hg
  have hm : ∀ x, x % (m.span / m.atom) * m.atom < 128 := by
    have h := hok.1
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    intro x
    rcases h with h | h | h | h | h <;> rw [h.1, h.2] <;> omega
  intro p hp
  obtain ⟨q, -, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hp
  simp only
  rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.xor_div_two_pow, Nat.div_eq_of_lt (a := _ * m.atom) (hm _), Nat.xor_zero]
  exact Nat.div_le_div_right (by omega)

theorem rows_from {m : Tmap} {qs : List (List Int)} {sh : Nat} {ps : List (Option Nat × Nat)} (h : m.rows qs sh = some ps) : ∀ p ∈ ps, sh / 128 ≤ p.2 / 128 := by
  obtain ⟨l, h', rfl⟩ := Option.map_eq_some_iff.1 h
  intro p hp
  obtain ⟨x, hx, hp⟩ := List.mem_flatten.1 hp
  obtain ⟨⟨q, j⟩, -, h⟩ := mapM_mem h' x hx
  exact (Nat.div_le_div_right (Nat.le_add_right _ _)).trans (tile_from h p hp)

theorem Dry.own {l : List (List (Ev Loc))} (h : ∀ e ∈ l.flatten, ∀ b : Access Loc Empty .thread, e = .acc b → b.op.writes → ∀ l ∈ b.fp, ¬Held l) : Dry ⟨l, []⟩ :=
  ⟨fun st hst b hb hw => h _ (List.mem_flatten.2 ⟨st, hst, hb⟩) b rfl hw, by simp⟩

def okWin : Instr Nat → Bool
  | .st _ w _ _ _ | .arrive _ w _ _ _ _ => match w with | .generic => false | _ => true
  | .cpBulk w sw _ _ sz _ cm g => (match w, sw, sz with | .sp .shared, .sp .global, .tile _ => true | .sp .global, _, _ => true | _, _, _ => false) && cm.isNone && !g
  | .tmapReplace w _ _ _ => !wet w
  | .commit _ cm => cm.isNone
  | .stmatrix w _ _ _ => Nat.beq w 2
  | .alloc .. => false
  | _ => true

/-- What a lane stores of its matrices comes after its wait for all, at the addresses that they offered. -/
theorem mat_dry (h : Setup k d) {t : Thread k} {s z : State} {u : Told} {v : Pick} {tr : Bool} {a : Src Nat} {xs : List (Src Nat)} {r : Rec}
    (hs : Instr.step (env k d t) s u v (.stmatrix 2 tr a xs) = some (r, z)) {m j : Nat} {b : Access Loc Empty .thread} (hb : (r.own[m]?).bind (·[j]?) = some (.acc b)) (hw : b.op.writes)
    {l : Loc} (hl : l ∈ b.fp) (hh : Held l) :
    2 ≤ m ∧ (∃ q o, u.ins q = some o ∧ ¬Clear o.arg 16) ∧ MeetOk s u.ins = true ∧
      (∃ l o, (r.own[0]?).bind (·[0]?) = some (.meet l o u.ins)) ∧ ∃ sem x, (r.own[1]?).bind (·[0]?) = some (.acc ⟨[.meet t.1 (wp t) full s.meets], .read sem (.wait (.reached 32)) x⟩) := by
  have no : ∀ {l}, (∀ c o, l ≠ sm c o) → ¬Held l := fun h ⟨c, o, e, _⟩ => h c o e
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨_, -, _, -, x, -, hs⟩ := hs
  have hm : (Instr.stmatrix 2 tr a xs).maskAt (env k d t) s = full := rfl
  have cells : ∀ {ls}, (env k d t).matrixCells 2 tr xs.length u.ins = some ls → ∀ fp ∈ ls, l ∈ fp → ∃ q o, u.ins q = some o ∧ ¬Clear o.arg 16 := by
    intro ls hc fp hfp hl
    unfold Env.matrixCells at hc
    obtain ⟨m, -, zs, hz', hf⟩ := mem_flatMapM hc fp hfp
    obtain ⟨q, hq, hf⟩ := mapM_mem hz' fp hf
    simp only at hf
    split at hf
    · obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 hf
      refine ⟨_, o, h1, fun h3 => held_bytes h (by decide) h2 ?_ l hl hh⟩
      have h4 := (env k d t).lane.isLt
      have : (matrixCoord (env k d t).lane 2 tr m q).2 + 2 ≤ 16 := by
        rw [List.mem_range] at hq
        unfold matrixCoord
        cases tr <;> simp <;> omega
      unfold Clear at h3 ⊢; omega
    · cases hf
  cases hc : (env k d t).matrixCells 2 tr xs.length u.ins with
  | none =>
    exfalso
    simp only [hc] at hs
    obtain ⟨-, rfl, -⟩ := meetStep_read hs
    obtain ⟨st, h1, h2⟩ := bind_getElem_mem hb
    have h1 := List.mem_of_getElem? h1
    have h2 := List.mem_of_getElem? h2
    simp only [ite_self, Option.isSome_none, Bool.false_eq_true, ite_false, StepOut.fail, List.append_nil, List.mem_append, List.mem_singleton] at h1
    rcases h1 with h1 | rfl
    · split at h1
      · simp only [syncEvs, meetEv, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> simp at h2 <;> subst h2 <;> simp at hl <;> subst hl <;> exact no (fun _ _ h => by cases h) hh
      · simp at h1; subst h1; simp [meetEv] at h2
    · simp at h2
  | some ls =>
    simp only [hc] at hs
    obtain ⟨-, rfl, -⟩ := meetStep_read hs
    cases hk : MeetOk s u.ins with
    | false =>
      exfalso
      simp only [hk, Bool.false_and, Bool.false_eq_true, ite_false, Option.isSome_none, StepOut.fail] at hb
      rcases m with _ | _ | m <;> rcases j with _ | j <;> simp [meetEv] at hb
    | true =>
      cases ho : (env k d t).matrixOk xs.length u.ins with
      | false =>
        exfalso
        simp only [ho, Bool.and_false, Bool.false_eq_true, ite_false, Option.isSome_none, StepOut.fail] at hb
        rcases m with _ | _ | m <;> rcases j with _ | j <;> simp [meetEv] at hb
      | true =>
        simp only [hk, ho, Bool.and_true, ite_true, Option.isSome_some, hm] at hb ⊢
        rcases m with _ | _ | _ | m
        · exfalso
          rcases j with _ | _ | j <;> simp [syncEvs, meetEv] at hb
          subst hb; simp at hl; subst hl; exact no (fun _ _ h => by cases h) hh
        · exfalso
          rcases j with _ | j <;> simp [syncEvs] at hb
          subst hb; cases hw
        · refine ⟨by omega, ?_, trivial, ⟨_, _, rfl⟩, _, _, by simp only [syncEvs, h.peers t]; rfl⟩
          simp only [syncEvs, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some] at hb
          obtain ⟨⟨fp, x⟩, hz, e⟩ := List.mem_map.1 (List.mem_of_getElem? hb)
          cases e
          exact cells hc fp (List.of_mem_zip hz).1 hl
        · exfalso; simp [syncEvs] at hb

/-- A line that names shared memory writes none of the handle where its addresses are off it. -/
theorem wet_dry (h : Setup k d) {t : Thread k} {s z : State} {u : Told} {v : Pick} {i : Instr Nat} {r : Rec} (hf : fits i = true) (ha : arid i = false) (ho : okWin i = true)
    (aim : ∀ x ∈ aims i, ∀ v, s.val (env k d t) x.1 = some v → Clear v x.2)
    (bulk : ∀ sw dst src sz mb cm g, i = .cpBulk (.sp .shared) sw dst src sz mb cm g → ∀ v, s.val (env k d t) dst = some v → 1664 ≤ v)
    (mat : ∀ w tr a xs, i ≠ .stmatrix w tr a xs)
    (hs : Instr.step (env k d t) s u v i = some (r, z)) : Dry r := by
  have np : d.paired = false := by rw [h.program]; rfl
  have hpr := env_pair np t
  have no : ∀ {l}, (∀ c o, l ≠ sm c o) → ¬Held l := fun h ⟨c, o, e, _⟩ => h c o e
  cases i <;> simp only [fits, arid, okWin, Bool.false_eq_true, reduceCtorEq] at hf ha ho
  case ld =>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, _, -, rfl, -⟩ := hs
    refine .own fun e he b hb hw => ?_
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at he
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 he
    cases hb; cases hw
  case waitLoop =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, rfl, -⟩ := hs
    refine .own fun e he b hb hw => ?_
    simp at he
    rcases he with rfl | rfl <;> cases hb <;> cases hw
  case tmapReplace => rw [ha] at ho; cases ho
  case ldmatrix tr ds a =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_, -, _, -, hs⟩ := hs
    refine ⟨fun st hst b hb hw => ?_, by simp [meetStep_unit hs]⟩
    have key := meetStep_own (P := fun e => ∀ b : Access Loc Empty .thread, e = .acc b → b.op.writes → ∀ l ∈ b.fp, ¬Held l) hs (fun e he b hb hw l hl => ?_) (fun e he b hb hw => ?_) (fun b hb => by cases hb)
    · exact key _ (List.mem_flatten.2 ⟨st, hst, hb⟩) b rfl hw
    · simp [syncEvs, meetEv] at he
      rcases he with rfl | rfl | rfl <;> cases hb <;> simp at hl <;> subst hl <;> exact no fun _ _ h => by cases h
    · split at he
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at he
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 he
        cases hb; cases hw
      · simp at he
  case stmatrix w tr a xs =>
    exact (mat _ _ _ _ rfl).elim
  case st sem w n a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨x, hx, ls, hl, _, -, rfl, -⟩ := hs
    refine .own fun e he b hb hw l hl' => ?_
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at he
    obtain ⟨⟨fp, x⟩, hz, rfl⟩ := List.mem_map.1 he
    cases hb
    exact held_elems h (by rintro rfl; cases ho) hl (aim _ (List.mem_singleton.2 rfl) _ hx) _ (List.of_mem_zip hz).1 l hl'
  case mbInit a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨x, hx, l, hl, _, -, _, -, rfl, -⟩ := hs
    refine .own fun e he b hb hw => ?_
    simp at he; subst he; cases hb
    exact held_bytes h (by decide) hl (aim _ (List.mem_singleton.2 rfl) _ hx)
  case arrive sem w dd a n tx =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨x, hx, l, hl, _, -, _, -, _, -, rfl, -⟩ := hs
    refine .own fun e he b hb hw => ?_
    simp at he; subst he; cases hb
    exact held_bytes h (by rintro rfl; cases ho) hl (aim _ (List.mem_singleton.2 rfl) _ hx)
  case cpAsync a src w n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hs
    obtain ⟨_, -, _, -, x, hx, ld, hld, _, -, hs⟩ := hs
    have hd := held_bytes h (by decide) hld (aim _ (List.mem_singleton.2 rfl) _ hx)
    split at hs
    all_goals
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq, exists_eq_left'] at hs
      first | obtain ⟨rfl, -⟩ := hs | obtain ⟨ls, hls, rfl, -⟩ := hs
      refine ⟨by simp, fun us hus b hb hw l hl => ?_⟩
      simp only [List.mem_singleton] at hus; subst hus
      rcases List.mem_append.1 hb with hb | hb
      · first
        | (simp at hb; done)
        | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
           rcases hb with rfl | rfl
           · cases hw
           · exact hd l (List.mem_of_mem_take hl))
      · split at hb
        · simp at hb; subst hb; exact hd l (List.mem_of_mem_drop hl)
        · simp at hb
  case cpArrive inc a =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨x, hx, l, hl, rfl, -⟩ := hs
    have hd := held_bytes h (by decide) hl (aim _ (List.mem_singleton.2 rfl) _ hx)
    refine ⟨fun st hst b hb hw => ?_, fun us hus b hb hw => ?_⟩
    · cases inc <;> simp at hst
      · subst hst; simp at hb
      · rcases hst with rfl | rfl
        · simp at hb
        · simp at hb; subst hb; exact hd
    · simp at hus; subst hus; simp at hb; subst hb; exact hd
  case commit a cm =>
    obtain rfl := Option.isNone_iff_eq_none.1 ho
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Option.mapM_none, exists_eq_left'] at hs
    obtain ⟨x, hx, _, -, us, hus, rfl, -⟩ := hs
    refine ⟨fun st hst b hb => ?_, fun u hu b hb hw => ?_⟩
    · simp only [List.mem_singleton] at hst; subst hst
      obtain ⟨_, -, hb⟩ := List.mem_map.1 hb; cases hb
    obtain ⟨⟨⟨w, ad⟩, _⟩, hy, he⟩ := mapM_mem hus u hu
    have hdw := List.fst_mem_of_mem_zipIdx hy
    simp only [Env.dests, List.mem_singleton, Prod.mk.injEq] at hdw
    obtain ⟨rfl, rfl⟩ := hdw
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨_, rfl, _, hm, rfl⟩ := he
    simp only [List.mem_singleton] at hb; subst hb
    exact held_bytes h (by decide) hm (aim _ (List.mem_singleton.2 rfl) _ hx)
  case cpBulk dw sw dst src sz mb cm g =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at ho
    obtain ⟨⟨hw, rfl⟩, rfl⟩ := ho
    refine ⟨fun st hst b hb => ?_, fun u hu b hb hw' l hl => ?_⟩
    · obtain ⟨⟨rest, own, hf⟩, -⟩ := cpBulk_own hs
      rw [own] at hst
      rcases List.mem_cons.1 hst with rfl | hst
      · obtain ⟨_, -, hb⟩ := List.mem_map.1 hb; cases hb
      · rw [hf st hst, List.mem_singleton] at hb; cases hb
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hu
    obtain ⟨dv, a, bv, cm', lm, hd, -, hbv, hcm, -, -, hh⟩ := bulk_unit hs hi
    obtain rfl : cm' = none := by simpa using hcm.symm
    rcases hh with ⟨l', -, rfl⟩ | ⟨w, ad, lb, ps, ls, ld, lf, hdw, hps, -, hld, hlf, -, bar, rfl⟩
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb; cases hw'
    have hdw := List.mem_of_getElem? hdw
    simp only [Env.dests, List.mem_singleton, Prod.mk.injEq] at hdw
    obtain ⟨rfl, rfl⟩ := hdw
    have far : ∀ p ∈ ps, ∀ l, (env k d t).locate w 1 p.2 = some l → ¬Held l := fun p hp l hl' hh => by
      split at hw
      · unfold Env.copies at hps
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ite_true] at hps
        obtain ⟨_, -, m, -, _, -, _, -, hps⟩ := hps
        have h1 := rows_from hps p hp
        have h2 := bulk _ _ _ _ _ _ _ rfl _ hd
        have h3 := (held_at h hl' hh).resolve_left (by simp)
        omega
      · rcases held_at h hl' hh with e | ⟨e | e, -⟩ <;> cases e
      · cases hw
    have from_ : ∀ {qs : List (Option Nat × Nat)} {fp : List Loc}, (∀ p ∈ qs, p ∈ ps) → (qs.mapM fun p => (some p.2).bind ((env k d t).locate w 1)) = some fp → ∀ l ∈ fp, ¬Held l := fun hq hm l hl => by
      obtain ⟨p, hp, hm⟩ := mapM_mem hm l hl
      exact far p (hq p hp) l hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_left] at hb
    rcases hb with ((hb | rfl | rfl) | hb) | ⟨-, rfl⟩
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb; cases hw'
    · cases hw'
    · exact from_ (fun p hp => (by simpa using hp : p ∈ ps ∧ _).1) hld l hl
    · simp only [Option.mem_toList, Option.map_eq_some_iff] at hb
      obtain ⟨l', rfl, rfl⟩ := hb
      obtain ⟨kv, n, rfl, hn, he⟩ := bar l' rfl
      simp at he; subst he
      cases mb with
      | none => simp at hbv
      | some m =>
        simp at hbv
        refine held_bytes h ?_ hn (aim (m, 8) (by simp [aims]) _ hbv) l hl
        rintro rfl; cases hw
    · exact from_ (fun p hp => (by simpa using hp : p ∈ ps ∧ _).1) hlf l hl
  case mma =>
    have hss : (env k d t).sides = some [.own] := by simp [Env.sides, hpr]
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, ss, hss', _, -, _, -, us, hus, rfl, -⟩ := hs
    rw [hss] at hss'; cases hss'
    refine ⟨fun st hst b hb => ?_, fun u hu b hb hw l hl => ?_⟩
    · simp only [List.mem_singleton] at hst; subst hst
      obtain ⟨_, -, hb⟩ := List.mem_map.1 hb; cases hb
    obtain ⟨_, -, he⟩ := mapM_mem hus u hu
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨rs, hrs, c, hc, ds, hds, rfl⟩ := he
    obtain rfl : c = .own := by simpa using List.mem_of_getElem? hc
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨⟨⟨fp, _⟩, _⟩, hm, rfl⟩ := List.mem_map.1 hb
      cases hw
    · split at hb
      · simp at hb
      · simp at hb; subst hb
        unfold Env.mmaCells at hds
        obtain ⟨_, -, hc⟩ := mapM_mem hds l hl
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
        obtain ⟨_, hloc, rfl⟩ := hc
        intro hh
        rcases held_at h hloc hh with e | ⟨e | e, -⟩ <;> cases e
  

end Lachesis.GatedDelta
