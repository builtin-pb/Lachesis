import Kernels.MegaMhc.ActsMma
import Proofs.Kit.Warp.Footprint

/-! # Where a line writes a block's array

Of whatever numbers its operands hold, a line writes shared memory at the addresses that it names: `aims` gives these operands, each with how many bytes from there on it may reach (`writes_aim`). A copy into the array reaches its box, which its map says. -/

namespace Lachesis.MegaMhc
open Front Flow Warp

set_option maxRecDepth 100000

/-- How many bytes the box has that the map at `h` copies. -/
def boxAtMap (h : Nat) : Nat := (tiled[(h - paramGeneric) / slotSize - 1]?).elim 0 Buf.box

theorem boxAtMap_at {j : Nat} {b : Buf} (hB : tiled[j]? = some b) : boxAtMap (paramGeneric + (j + 1) * slotSize) = b.box := by
  have : ∀ P S : Nat, 0 < S → (P + (j + 1) * S - P) / S - 1 = j := fun P S h => by rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ h, Nat.add_sub_cancel]
  unfold boxAtMap
  rw [this paramGeneric slotSize (Nat.two_pow_pos 18), hB]; rfl

def aims (v : Src Nat → Option Nat) : Instr Nat → List (Src Nat × Nat)
  | .st _ (.sp .shared) w a xs => [(a, w * xs.length)]
  | .atom _ (.sp .shared) w _ _ a _ => [(a, w)]
  | .mbInit a _ | .arrive _ _ _ a _ _ | .commit a none => [(a, 8)]
  | .cpBulk .cluster (.sp .global) a h _ m none false => (a, ((v h).map boxAtMap).getD 0) :: m.toList.map fun m => (m, 8)
  | _ => []

/-- The lines whose places are elsewhere. -/
def away : Instr Nat → Bool
  | .elect .. | .shfl .. | .barWarp _ | .bar .. | .setmaxnreg | .tcWait _ | .dealloc .. | .tcSt .. | .tcLd .. | .redAsync _ _ _ _ _ none | .approx .. | .alu .. | .unpack .. | .policy _ | .prefetchMap _ | .fence _ | .asyncWait _ | .groupCommit _ | .exit | .bra _ | .st _ (.sp .global) .. | .atom _ (.sp .global) .. => true
  | _ => false

def aimed : Instr Nat → Bool
  | .ld .. | .spin .. | .waitLoop .. | .mma .. | .st _ (.sp .shared) .. | .atom _ (.sp .shared) .. | .mbInit .. | .arrive _ (.sp .shared) .. | .commit _ none => true
  | .cpBulk (.sp .global) (.sp .shared) _ _ _ _ none _ => true
  | .cpBulk .cluster (.sp .global) _ _ (.tile [_]) _ none false => true
  | i => away i

variable {k : Job} {t : Thread k} (h : Setup k) {s s' : State} {r : StepOut Loc} {i : Instr Nat}

/-- Of memory, the buffers and Tensor Memory. -/
def off (e : Env Nat Loc) : Env Nat Loc := { e with locate := fun w al n => match w with | .sp .global | .sp .tmem => e.locate w al n | _ => none }

theorem away_step (ha : away i = true) (told : Lachesis.Told) (pick : Pick) : Instr.step (off (env k t)) s told pick i = Instr.step (env k t) s told pick i := by
  unfold away at ha
  split at ha <;> first | cases ha; done | rfl

/-- Whether an access of a record writes byte `o` of the thread's block's array. -/
def Marks (k : Job) (r : StepOut Loc) (l : Loc) : Prop :=
  (∃ us ∈ r.unit, ∃ b ∈ us, b.op.writes = true ∧ l ∈ b.fp) ∨ ∃ st ∈ r.own, ∃ b, Ev.acc b ∈ st ∧ b.op.writes = true ∧ l ∈ b.fp

include h

theorem Setup.elsewhere {w : Win} (hw : w = .sp .global ∨ w = .sp .tmem) {al n c o : Nat} : (env k t).locate w al n ≠ some (sm k c o) := by
  intro hl
  rcases hw with rfl | rfl
  · obtain ⟨b, o', -, -, e⟩ := h.global_inv t hl; simp [sm, gl] at e
  · rw [env_locate, Option.map_eq_some_iff] at hl
    obtain ⟨l0, hl, e⟩ := hl
    change (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 (.sp .tmem) al n = _ at hl
    simp only [Vars.locateIn] at hl
    split at hl
    · cases hl; simp [sm] at e
    · cases hl

theorem Setup.no_multi : (env k t).multi = [] := by
  have : (env k t).multi = k.g.multi.zipIdx.map fun ((b, n), j) al a => if a % al = 0 ∧ b ≤ a ∧ a < b + n then some (k.own (.heap (k.ℓ.allocs.length + j) (a - b))) else none := by
    simp only [env, Launches.prog]; split <;> rfl
  rw [this, h.multi]; rfl

theorem no_placed {wr : Bool} {c o : Nat} : ¬Placed (off (env k t)) i wr (sm k c o) := by
  rintro (⟨w', al, n, hl, -⟩ | ⟨b, hl⟩ | ⟨m, hl⟩ | hl | hl)
  · rcases w' with _ | sp | _
    · cases hl
    · cases sp <;> first | cases hl; done | exact h.elsewhere (by simp) (show (env k t).locate _ al n = _ from hl)
    · cases hl
  · rw [show (off (env k t)).bar b = (env k t).bar b from rfl, env_bar] at hl; simp [sm] at hl
  · rw [show (off (env k t)).round m = (env k t).round m from rfl, env_round] at hl; simp [sm] at hl
  · rw [show (off (env k t)).alloc = (env k t).alloc from rfl, h.alloc] at hl; simp [sm] at hl
  · rw [show (off (env k t)).wg = (env k t).wg from rfl, env_wg] at hl; simp [sm] at hl

theorem away_marks (ha : away i = true) (ht : Took (env k t) s i r s') {c o : Nat} : ¬Marks k r (sm k c o) := by
  obtain ⟨told, pick, ht⟩ := ht
  rw [← away_step ha] at ht
  have hm : ∀ m n, (off (env k t)).meet m n ≠ sm k c o := fun m n => by rw [show (off (env k t)).meet m n = (env k t).meet m n from rfl, env_meet]; simp [sm]
  obtain ⟨hu, pre, sync, post, e, hs, h1, h2⟩ := instr_fp (env := off (env k t)) (h.pair t) ht (h.no_multi (t := t))
  have key : ∀ {sy la b}, Beside (Placed (off (env k t)) i) (off (env k t)) s (i.maskAt (off (env k t)) s) sy la (.acc b) → sm k c o ∉ b.fp := by
    intro sy la b hb hl
    rcases hb with hb | ⟨-, -, hb, -⟩
    · exact no_placed h (hb _ hl)
    · rw [hb, List.mem_singleton] at hl; exact hm _ _ hl.symm
  rintro (⟨us, hus, b, hb, -, hl⟩ | ⟨st, hst, b, hb, -, hl⟩)
  · exact no_placed h (hu us hus b hb _ hl)
  · rw [e] at hst
    rcases List.mem_append.1 hst with hst | hst
    · rcases List.mem_append.1 hst with hst | hst
      · exact key (h1 st hst _ hb) hl
      · rcases hs with rfl | ⟨x, ord, told, rfl⟩
        · cases hst
        · cases ord <;> simp [syncEvs, meetEv] at hst <;> rcases hst with rfl | rfl <;> simp at hb <;> subst hb <;> simp at hl <;> exact hm _ _ hl.symm
    · exact key (h2 st hst _ hb) hl

/-- What a line writes of the array lies at an address that it aims at. -/
def Hit (v : Src Nat → Option Nat) (i : Instr Nat) (o : Nat) : Prop := ∃ a n x, (a, n) ∈ aims v i ∧ v a = some x ∧ x ≤ 1024 + o ∧ 1024 + o < x + n

theorem Setup.hit_bytes {w : Win} (hw : Near w) {al n x : Nat} {ls : List Loc} (hl : (env k t).bytes w al n x = some ls) {c o : Nat} (hm : sm k c o ∈ ls) : x ≤ 1024 + o ∧ 1024 + o < x + n := by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨_, -, hl⟩ := hl
  obtain ⟨j, hj, hl⟩ := mapM_mem hl _ hm
  obtain ⟨o', -, e, -, e'⟩ := h.shared_inv t hw hl
  obtain ⟨-, -, rfl⟩ := sm_inj.1 e'
  rw [List.mem_range] at hj; omega

theorem Setup.hit_elems {w : Win} (hw : Near w) {n m x : Nat} {ls : List (List Loc)} (hl : (env k t).elems w n m x = some ls) {l : List Loc} (h1 : l ∈ ls) {c o : Nat} (hm : sm k c o ∈ l) : x ≤ 1024 + o ∧ 1024 + o < x + n * m := by
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨_, -, hl⟩ := hl
  obtain ⟨i, hi, hl⟩ := mapM_mem hl _ h1
  obtain ⟨j, hj, hl⟩ := mapM_mem hl _ hm
  obtain ⟨o', -, e, -, e'⟩ := h.shared_inv t hw hl
  obtain ⟨-, -, rfl⟩ := sm_inj.1 e'
  rw [List.mem_range] at hj hi
  have : i * n + j < n * m := by
    calc i * n + j < i * n + n := by omega
      _ = (i + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right n hi
      _ = n * m := Nat.mul_comm ..
  omega

omit h in
theorem of_guard {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  by_contra hp; rw [guard, ite_eq_right hp] at h; cases h

omit h in
/-- **The bytes of a box in the array** lie in as many bytes from its start: the swizzle keeps each 128 bytes. -/
theorem box_places {n a sh : Nat} {b : Buf} (hb : b ∈ tiled) (hs : sh % 128 = 0) {cs : List Int} {ps : List (Option Nat × Nat)} (hp : (tensor n a b).bytes cs sh = some ps) : ∀ p ∈ ps, sh ≤ p.2 ∧ p.2 < sh + b.box := by
  intro p hm
  obtain ⟨a0, as, ha, h1, h2, h3, h4', h4, h5⟩ : ∃ a0 as, axesOf n b = a0 :: as ∧ (∀ x ∈ axesOf n b, 0 < x.box ∧ x.step = 1) ∧ (tensor n a b).pitch = a0.box * a0.stride ∧ ((axesOf n b).map (·.box)).prod * a0.stride = b.box ∧ 1 ≤ (tensor n a b).span / 16 ∧ (tensor n a b).span / 16 ≤ 8 ∧ b.box % 128 = 0 := by
    simp only [tiled, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by simp [axesOf], rfl, by simp [axesOf, Buf.box], by simp [tensor], by simp [tensor], by simp [Buf.box]⟩
  have h0 := h1 a0 (by rw [ha]; simp)
  unfold Tmap.bytes at hp
  simp only [show (tensor n a b).axes = axesOf n b from rfl, offs_eq h1, show (tensor n a b).pad = 0 from rfl, show (tensor n a b).atom = 16 from rfl, h2] at hp
  rw [ha] at hp
  simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hp
  obtain ⟨-, -, -, -, rfl⟩ := hp
  obtain ⟨⟨q, i⟩, hi, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
  have hi : i < ((axesOf n b).map (·.box)).prod := by
    obtain ⟨h6, -⟩ := List.mem_zipIdx hi |>.2
    simpa [ha] using (List.mem_zipIdx hi).2.1
  rw [List.mem_range] at hj
  simp only [h0.2, Nat.add_sub_cancel, Nat.div_one, Nat.add_zero]
  have e : sh + i / a0.box * (a0.box * a0.stride) + i % a0.box * a0.stride + j = sh + (i * a0.stride + j) := by
    rw [← Nat.mul_assoc, Nat.add_assoc sh, ← Nat.add_mul, Nat.div_add_mod', Nat.add_assoc]
  rw [e]
  have h6 : i * a0.stride + j < b.box := by
    rw [← h3]; calc i * a0.stride + j < i * a0.stride + a0.stride := by omega
      _ = (i + 1) * a0.stride := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  generalize i * a0.stride + j = u at h6
  generalize hx : (sh + u) / 128 % ((tensor n a b).span / 16) * 16 = x
  have h7 : x < 128 := by
    have := Nat.mod_lt ((sh + u) / 128) h4'; omega
  have h8 : ((sh + u) ^^^ x) / 128 = (sh + u) / 128 := by
    rw [show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h7, Nat.xor_zero]
  omega

/-- The map that a copy reads is one of the host's. -/
def Mapped (v : Src Nat → Option Nat) : Instr Nat → Prop
  | .cpBulk .cluster (.sp .global) _ a .. => ∃ j < 8, v a = some (paramGeneric + (j + 1) * slotSize)
  | _ => True

theorem copy_aim {dst src : Src Nat} {cs : List (Src Nat)} {mb : Option (Src Nat)} (hM : ∃ j < 8, s.val (env k t) src = some (paramGeneric + (j + 1) * slotSize))
    (ht : Took (env k t) s (.cpBulk .cluster (.sp .global) dst src (.tile [cs]) mb none false) r s') {c o : Nat} (hm : Marks k r (sm k c o)) : Hit (s.val (env k t)) (.cpBulk .cluster (.sp .global) dst src (.tile [cs]) mb none false) o := by
  obtain ⟨told, pick, ht⟩ := ht
  obtain ⟨j, hj, hM⟩ := hM
  rcases hm with ⟨u, hu, b, hb, hw, hl⟩ | ⟨st, hst, b, hb, -⟩
  swap
  · obtain ⟨⟨rest, own, hf⟩, -⟩ := cpBulk_own ht
    rw [own] at hst
    rcases List.mem_cons.1 hst with rfl | hst
    · obtain ⟨_, -, e⟩ := List.mem_map.1 hb; cases e
    · rw [hf st hst, List.mem_singleton] at hb; cases hb
  obtain ⟨B, hB⟩ : ∃ B, tiled[j]? = some B := ⟨_, List.getElem?_eq_getElem (show j < tiled.length from hj)⟩
  obtain ⟨hT, -⟩ := h.tensor t hB
  have hbx := boxAtMap_at hB
  generalize paramGeneric + (j + 1) * slotSize = v at hM hT hbx
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hu
  obtain ⟨d, a, mb', cm', lm, hd, ha', hmb, hcm, hlm, hln, hu'⟩ := bulk_unit ht hn
  cases hM.symm.trans ha'
  cases hcm
  have hlm' : lm = none := by
    cases lm with
    | none => rfl
    | some l => have := (hlm l rfl).2.2; rw [ite_eq_left rfl, hT] at this; cases this
  subst hlm'
  rcases hu' with ⟨_, e, -⟩ | ⟨w, ad, lb, ps, ls, ld, lf, hD, hps, -, hld, hlf, -, hlb, rfl⟩
  · cases e
  have hD : w = .cluster ∧ ad = some := by
    simp only [Env.dests] at hD
    cases n with
    | zero => simpa [eq_comm] using hD
    | succ n => simp at hD
  obtain ⟨rfl, rfl⟩ := hD
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hT] at hps
  simp only [Env.copies, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, ↓reduceIte] at hps
  obtain ⟨bs, hbs, _, rfl, _, -, _, hal, hps⟩ := hps
  have hd8 : d % 128 = 0 := by
    have := of_guard hal
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 this
    obtain ⟨o', -, rfl, h1, -⟩ := h.shared_inv t (.inr rfl) hl; omega
  have hbytes : ∃ cs, (MegaMhc.tensor k.rows (B.addr k.ℓ) B).bytes cs d = some ps := by
    rw [List.mapM_cons, List.mapM_nil] at hbs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hbs
    obtain ⟨cs', -, _, rfl, rfl⟩ := hbs
    refine ⟨cs', ?_⟩
    simp only [Tmap.rows, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, Nat.zero_mul, Nat.add_zero, Option.bind_eq_bind, Option.pure_def, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq] at hps
    obtain ⟨_, ⟨ps', h1, _, rfl, rfl⟩, rfl⟩ := hps
    simpa using h1
  obtain ⟨cs', hbytes⟩ := hbytes
  have hbx : ((s.val (env k t) src).map boxAtMap).getD 0 = B.box := by
    rw [hM, Option.map_some, Option.getD_some]; exact hbx
  have hbox : ∀ {fp : List Loc} {qs : List (Option Nat × Nat)}, (∀ p ∈ qs, p ∈ ps) → (qs.mapM fun p => (some p.2).bind ((env k t).locate .cluster 1)) = some fp → sm k c o ∈ fp → Hit (s.val (env k t)) (.cpBulk .cluster (.sp .global) dst src (.tile [cs]) mb none false) o := by
    intro fp qs hq hfp hl
    obtain ⟨p, hp, hloc⟩ := mapM_mem hfp _ hl
    obtain ⟨o', -, e, -, e'⟩ := h.shared_inv t (.inr rfl) hloc
    obtain ⟨-, -, rfl⟩ := sm_inj.1 e'
    refine ⟨_, _, d, List.mem_cons_self .., hd, ?_⟩
    have := box_places (List.mem_of_getElem? hB) (sh := d) hd8 hbytes p (hq p hp)
    rw [e] at this; rw [hbx]; exact this
  simp only [Option.toList_none, List.map_nil, List.nil_append, List.length_nil] at hb
  rcases List.mem_append.1 hb with hb | hb
  · rcases List.mem_append.1 hb with hb | hb
    · rcases List.mem_cons.1 hb with rfl | hb
      · cases hw
      · rw [List.mem_singleton] at hb; subst hb
        exact hbox (fun p hp => by rw [List.partition_eq_filter_filter] at hp; exact (List.mem_filter.1 hp).1) hld hl
    · cases lb with
      | none => cases hb
      | some l =>
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hb; subst hb
        obtain ⟨m, x, hm1, hm2, hm3⟩ := hlb l rfl
        simp at hm3; subst hm3 hm1
        obtain ⟨mb, rfl⟩ : ∃ m, mb = some m := by cases mb with | none => cases hmb | some m => exact ⟨m, rfl⟩
        simp at hmb
        exact ⟨mb, 8, m, by simp [aims], hmb, h.hit_bytes (.inr rfl) hm2 hl⟩
  · split at hb
    · cases hb
    · rw [List.mem_singleton] at hb; subst hb
      exact hbox (fun p hp => by rw [List.partition_eq_filter_filter] at hp; exact (List.mem_filter.1 hp).1) hlf hl

theorem marks_aim (hM : Mapped (s.val (env k t)) i) (ha : aimed i = true) (ht : Took (env k t) s i r s') {c o : Nat} (hm : Marks k r (sm k c o)) : Hit (s.val (env k t)) i o := by
  unfold aimed at ha
  split at ha
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨_, -, _, -, rfl, -⟩ := ht
    simp only [Marks, List.not_mem_nil, false_and, exists_false, List.mem_singleton, false_or] at hm
    obtain ⟨st, rfl, b, hb, hw, -⟩ := hm
    obtain ⟨_, -, e⟩ := List.mem_map.1 hb; cases e; cases hw
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨_, -, _, -, _, -, _, -, rfl, -⟩ := ht
    simp only [Marks, List.not_mem_nil, false_and, exists_false, List.mem_cons, or_false, false_or] at hm
    obtain ⟨st, rfl | rfl, b, hb, hw, -⟩ := hm <;> rw [List.mem_singleton] at hb <;> cases hb <;> cases hw
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, rfl, -⟩ := ht
    simp only [Marks, List.not_mem_nil, false_and, exists_false, List.mem_cons, or_false, false_or] at hm
    obtain ⟨st, rfl | rfl, b, hb, hw, -⟩ := hm <;> rw [List.mem_singleton] at hb <;> cases hb <;> cases hw
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨_, -, ss, hss, _, -, _, -, us, hus, rfl, -⟩ := ht
    rw [show (env k t).sides = some [.own] by simp [Env.sides, h.pair t]] at hss; cases hss
    simp only [Marks] at hm
    rcases hm with ⟨u, hu, b, hb, hw, hl⟩ | ⟨st, hst, b, hb, -⟩
    · obtain ⟨_, -, he⟩ := mapM_mem hus u hu
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
      obtain ⟨rs, hrs, c', hc, ds, hds, rfl⟩ := he
      obtain rfl : c' = .own := by simpa using List.mem_of_getElem? hc
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb; cases hw
      · split at hb
        · simp at hb
        · simp at hb; subst hb
          have := placed_mmaCells (i := .exit) (env := off (env k t)) (by exact hds) (wr := true) _ hl
          exact (no_placed h this).elim
    · simp at hst; subst hst; simp at hb
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨x, hx, ls, hls, ys, -, rfl, -⟩ := ht
    simp only [Marks, List.not_mem_nil, false_and, exists_false, List.mem_singleton, false_or] at hm
    obtain ⟨st, rfl, b, hb, -, hl⟩ := hm
    obtain ⟨⟨l, y⟩, hz, e⟩ := List.mem_map.1 hb; cases e
    exact ⟨_, _, x, List.mem_singleton_self _, hx, h.hit_elems (.inl rfl) hls (List.of_mem_zip hz).1 hl⟩
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨x, hx, ls, hls, ys, -, _, -, rfl, -⟩ := ht
    simp only [Marks, List.not_mem_nil, false_and, exists_false, List.mem_singleton, false_or] at hm
    obtain ⟨st, rfl, b, hb, -, hl⟩ := hm
    rw [List.mem_singleton] at hb; cases hb
    exact ⟨_, _, x, List.mem_singleton_self _, hx, h.hit_bytes (.inl rfl) hls hl⟩
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨x, hx, ls, hls, ys, -, _, -, rfl, -⟩ := ht
    simp only [Marks, List.not_mem_nil, false_and, exists_false, List.mem_singleton, false_or] at hm
    obtain ⟨st, rfl, b, hb, -, hl⟩ := hm
    rw [List.mem_singleton] at hb; cases hb
    exact ⟨_, _, x, List.mem_singleton_self _, hx, h.hit_bytes (.inl rfl) hls hl⟩
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨x, hx, ls, hls, ys, -, _, -, _, -, rfl, -⟩ := ht
    simp only [Marks, List.not_mem_nil, false_and, exists_false, List.mem_singleton, false_or] at hm
    obtain ⟨st, rfl, b, hb, -, hl⟩ := hm
    rw [List.mem_singleton] at hb; cases hb
    exact ⟨_, _, x, List.mem_singleton_self _, hx, h.hit_bytes (.inl rfl) hls hl⟩
  · obtain ⟨told, pick, ht⟩ := ht
    simp only [Instr.step, Env.dests, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Option.mapM_none, Option.map_none] at ht
    obtain ⟨x, hx, _, rfl, _, -, us, hus, rfl, -⟩ := ht
    rcases hm with ⟨u, hu, b, hb, hw, hl⟩ | ⟨st, hst, b, hb, -⟩
    · obtain ⟨_, hz, he⟩ := mapM_mem hus u hu
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at hz; subst hz
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
      obtain ⟨_, rfl, ls, hls, rfl⟩ := he
      rw [List.mem_singleton] at hb; subst hb
      exact ⟨_, _, x, List.mem_singleton_self _, hx, h.hit_bytes (.inr rfl) hls hl⟩
    · simp at hst; subst hst; simp at hb
  · obtain ⟨told, pick, ht⟩ := ht
    rcases hm with ⟨u, hu, b, hb, hw, hl⟩ | ⟨st, hst, b, hb, -⟩
    · exfalso
      rcases bulk_access ht hu hb with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨w, ad, cm', hcm, hd, h1⟩
      · cases hw
      · cases hw
      · cases hcm; simp only [Env.dests, List.mem_singleton, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        rcases h1 with ⟨l, _, _, n, -, rfl, h1⟩ | ⟨h1, -⟩
        · simp only [Env.mbar, Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
          obtain ⟨_, -, h1⟩ := h1
          obtain ⟨_, -, h1⟩ := mapM_mem h1 _ hl
          exact h.elsewhere (.inl rfl) h1
        · obtain ⟨_, _, -, h1⟩ := h1 _ hl
          exact h.elsewhere (.inl rfl) h1
    · obtain ⟨⟨rest, own, hf⟩, -⟩ := cpBulk_own ht
      rw [own] at hst
      rcases List.mem_cons.1 hst with rfl | hst
      · obtain ⟨_, -, e⟩ := List.mem_map.1 hb; cases e
      · rw [hf st hst, List.mem_singleton] at hb; cases hb
  · exact copy_aim h hM ht hm
  · exact (away_marks h ha ht hm).elim
end Lachesis.MegaMhc
