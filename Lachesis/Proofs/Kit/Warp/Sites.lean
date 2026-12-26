import Proofs.Kit.Warp.Footprint
import Proofs.Kit.Param
import Proofs.Kit.Round
import Proofs.Kit.Warp.Later

/-!
# Uniformity of parameters and agreement of meeting offers

No instruction of the decoded program writes a parameter (`step_writes`). Its loads return the
launch's inputs (`param_step`), in a full execution or a stalled run if the reads are done.
Two lanes beginning at the launch's entry in agreement keep the same sequence of meeting sites
(`meet_sites`), given those input values. The static certificate also establishes agreement on
shuffle data and on all checked operands except for the address of a deallocation.
-/

namespace Lachesis.Warp

open Lachesis Lachesis.Front

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## A launch's lanes -/

section Launch

variable {d : KDecoded} {ℓ : KLaunch} {C : Cert}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}

/-- The CTA's `x` extent is whole warps or its only one, so `%tid.x` differs across a warp in its low five bits
(`sregMask`); `.reqntid 512, 1, 1` (K:fa4-1cta:27) gives it for FA4 (`KLaunch.Admits`'s launch directives). -/
def Blk (ℓ : KLaunch) : Prop := ℓ.block.2 = (1, 1) ∨ ℓ.block.1 % 32 = 0

theorem env_code (t : Fin ℓ.nctas × Fin ℓ.nthreads) : ((ℓ.prog d).env t).code = d.body := rfl

theorem env_meet (t : Fin ℓ.nctas × Fin ℓ.nthreads) : ((ℓ.prog d).env t).meet = .meet t.1 (t.2 / 32) := rfl

theorem env_bar (t : Fin ℓ.nctas × Fin ℓ.nthreads) : ((ℓ.prog d).env t).bar = .bar t.1 := rfl

theorem env_round (t : Fin ℓ.nctas × Fin ℓ.nthreads) : ((ℓ.prog d).env t).round = .cround ((ℓ.clusters).cta t.1 0) := rfl

/-- **Two threads meeting at one word are lanes of one warp**: one code, one shared window, one choice of leaders, one
meeting word per membermask and count. -/
theorem mates {t t' : Fin ℓ.nctas × Fin ℓ.nthreads} (hc : (t.1 : Nat) = t'.1) (hw : (t.2 : Nat) / 32 = t'.2 / 32) :
    Mates ((ℓ.prog d).env t) ((ℓ.prog d).env t') where
  code := rfl
  window := by simp [KLaunch.prog, KLaunch.env, threadEnv, hc]
  elected := by
    funext m
    have hl : (ℓ.env d t'.1 t'.2).lanes = (ℓ.env d t.1 t.2).lanes := by rw [KLaunch.env_lanes, KLaunch.env_lanes, hw]
    simp only [KLaunch.prog, Env.elected, Env.peers, Env.mates, hl]
    simp only [KLaunch.env, threadEnv, hc, hw]
  meet := by rw [env_meet, env_meet, hc, hw]
  inj := fun h => by rw [env_meet] at h; exact (Loc.meet.inj h).2.2.2

/-- A run's meeting is the run's. -/
theorem meetIn_of_ownAt {Th : Type} {rs : Th → List (StepOut Loc)} {t : Th} {i k j : Nat} {l : Loc} {o : Offer}
    {ins : Offers} (h : ownAt rs t i k j = some (.meet l o ins)) : MeetIn (rs t) l o ins := by
  unfold ownAt at h
  generalize rs t = xs at h
  induction xs generalizing i with
  | nil => simp at h
  | cons r xs ih =>
    cases i with
    | zero => exact .inl ⟨k, j, by simpa using h⟩
    | succ i => exact .inr (ih (by simpa using h))

/-- A meeting of a run is at a position of it. -/
theorem ownAt_of_meetIn {Th : Type} {rs : Th → List (StepOut Loc)} {t : Th} {l : Loc} {o : Offer} {ins : Offers}
    (h : MeetIn (rs t) l o ins) : ∃ i k j, ownAt rs t i k j = some (.meet l o ins) := by
  unfold ownAt
  generalize rs t = xs at h
  induction xs with
  | nil => exact h.elim
  | cons r xs ih =>
    rcases h with ⟨k, j, h⟩ | h
    · exact ⟨0, k, j, by simpa using h⟩
    · obtain ⟨i, k, j, h⟩ := ih h
      exact ⟨i + 1, k, j, by simpa using h⟩

/-- **Meetings at one word read one instance** (`Prog.Met`). -/
theorem met_eq (hm : (ℓ.prog d).Met runs) {t t' : Fin ℓ.nctas × Fin ℓ.nthreads} {l : Loc} {o o' : Offer}
    {ins ins' : Offers} (h : MeetIn (runs t) l o ins) (h' : MeetIn (runs t') l o' ins') : ins = ins' := by
  obtain ⟨i, k, j, h⟩ := ownAt_of_meetIn h
  obtain ⟨i', k', j', h'⟩ := ownAt_of_meetIn h'
  funext q
  apply Option.ext
  intro a
  rw [hm _ _ _ _ _ _ _ h q a, hm _ _ _ _ _ _ _ h' q a]

/-- Numbers with one quotient by 32 agree outside the low five bits. -/
theorem agree_low {x y : Nat} (h : x / 32 = y / 32) : Agree (some 31) (some x) (some y) := by
  intro i hi
  have h5 : 5 ≤ i := by
    have : (2 ^ 5 - 1 : Nat).testBit i = false := hi
    rw [Nat.testBit_two_pow_sub_one] at this
    simpa using this
  have := congrArg (Nat.testBit · (i - 5)) h
  simp only [show (32 : Nat) = 2 ^ 5 from rfl, Nat.testBit_div_two_pow, Nat.sub_add_cancel h5] at this
  exact this

/-- **Two lanes of a warp start in agreement**: at the entry, convergent, no meeting made, each special register
differing only in its certified bits (`sregMask`, under `Blk`). -/
theorem start_sync (hc : C.ok paramU true d.body d.sregs = true) (hb : Blk ℓ) {t t' : Fin ℓ.nctas × Fin ℓ.nthreads}
    (hct : (t.1 : Nat) = t'.1) (hw : (t.2 : Nat) / 32 = t'.2 / 32) :
    WSync C d.body.length ((ℓ.prog d).env t).start ((ℓ.prog d).env t').start := by
  refine ⟨rfl, fun r => ?_, 0, ?_, ?_⟩
  · simp only [Env.start, KLaunch.prog, KLaunch.env, threadEnv]
    cases hsr : d.sregs[r]? with
    | none => cases C.M r <;> simp [Agree]
    | some sr =>
      have hle : maskLE (sregMask true sr) (C.M r) = true := by
        simp only [Cert.ok, Bool.and_eq_true, List.all_eq_true] at hc
        exact hc.1.2 (sr, r) (List.mk_mem_zipIdx_iff_getElem?.2 hsr)
      apply Agree.mono hle
      simp only [Option.map_some]
      have hlt : (t.2 : Nat) < ℓ.block.1 * ℓ.block.2.1 * ℓ.block.2.2 := t.2.isLt
      have hlt' : (t'.2 : Nat) < ℓ.block.1 * ℓ.block.2.1 * ℓ.block.2.2 := t'.2.isLt
      cases sr
      case tid dm =>
        cases dm
        · simp only [sregMask, ite_true, sregOf, coord, pos]
          apply agree_low
          rcases hb with hb | hb
          · have h1 : ℓ.block.2.1 = 1 := by rw [hb]
            have h2 : ℓ.block.2.2 = 1 := by rw [hb]
            simp only [h1, h2, Nat.mul_one] at hlt hlt'
            rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt', hw]
          · obtain ⟨m, hm⟩ : ∃ m, ℓ.block.1 = 32 * m := ⟨ℓ.block.1 / 32, by omega⟩
            rw [hm, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, hw]
        all_goals simp [sregMask, Agree]
      case laneid =>
        simp only [sregMask, sregOf, Env.lane]
        exact agree_low (by omega)
      case lanemaskLe | lanemaskGe => simp [sregMask, Agree]
      all_goals simp [sregMask, sregOf, hct, agree_zero]
  all_goals simp only [Cert.ok, Bool.and_eq_true] at hc
  all_goals simp [Env.start, KLaunch.prog, KLaunch.env, threadEnv, Cert.inRegion, hc.1.1]

/-! ## The `.param` premise -/

theorem mapM_getElem {α β : Type} {f : α → Option β} : ∀ {l : List α} {ys : List β}, l.mapM f = some ys →
    ∀ j : Nat, ys[j]? = (l[j]?).bind f
  | [], ys, h, j => by simp at h; subst h; simp
  | a :: l, ys, h, j => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    cases j with
    | zero => simp [hb]
    | succ j => simpa using mapM_getElem hbs j

/-- A `.param` address names one byte in every thread (`Vars.locate`'s `.param` arm places no thread or CTA). -/
theorem locate_param (V : Vars) (c t c' t' al n : Nat) : V.locate c t .param al n = V.locate c' t' .param al n := by
  unfold Vars.locate
  generalize V.vars = vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases hv : v.space = .param
    · rw [List.filter_cons_of_pos (by simp [hv]), List.findSome?_cons, List.findSome?_cons, ih]
      simp [hv]
    · rw [List.filter_cons_of_neg (by simp [hv]), ih]

/-- The byte a `.param` address names. -/
def paramLoc (d : KDecoded) (ℓ : KLaunch) (n : Nat) : Option Loc := (d.vars ℓ.dyn).locate 0 0 .param 1 n

/-- **The launch's `.param` bytes as a number**: read `j` of a load of `k`-byte elements at address `x`
(`Env.elems`). -/
def paramVal (d : KDecoded) (ℓ : KLaunch) (k x j : Nat) : Nat :=
  bytesNum ((((List.range k).mapM fun b => paramLoc d ℓ (x + j * k + b)).getD []).map (ℓ.init d))

theorem env_locate_param (t : Fin ℓ.nctas × Fin ℓ.nthreads) (al n : Nat) :
    ((ℓ.prog d).env t).locate (.sp .param) al n = (d.vars ℓ.dyn).locate 0 0 .param al n := by
  show ℓ.locate d t.1 t.2 (.sp .param) al n = _
  simp only [KLaunch.locate, Vars.locateIn]
  exact locate_param _ _ _ _ _ _ _

/-- A `.param` byte is a parameter's. -/
theorem paramLoc_byte {n : Nat} {l : Loc} (h : (d.vars ℓ.dyn).locate 0 0 .param 1 n = some l) :
    ∃ v ∈ d.params, ∃ b, l = .byte v.name none b := by
  unfold Vars.locate at h
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  rw [List.mem_filter] at ha
  obtain ⟨ha, hsp⟩ := ha
  have hsp' : a.space = .param := by simpa using hsp
  simp only [KDecoded.vars, List.mem_map] at ha
  obtain ⟨v, hv, hva⟩ := ha
  have hn : a.name = v.name ∧ a.space = v.space := by
    rw [← hva]; split <;> simp
  split at hf
  · simp only [Option.some.injEq] at hf
    refine ⟨v, ?_, _, by rw [← hf, hsp', hn.1]⟩
    simp only [KDecoded.params, List.mem_filter]
    exact ⟨hv, by rw [← hn.2, hsp']; rfl⟩
  · cases hf

/-- A parameter's byte is in the `.param` space. -/
theorem param_space {v : Var} (hv : v ∈ d.params) (b : Nat) : d.V.spaceOf (.byte v.name none b) = .param := by
  simp only [KDecoded.params, List.mem_filter] at hv
  simp only [Vars.spaceOf, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  rw [ite_eq_left ⟨v, hv.1, rfl, by simpa using hv.2⟩]

/-- A parameter's byte holds a byte of its argument. -/
theorem param_init (hℓ : ℓ.Admits d) {v : Var} (hv : v ∈ d.params) (b : Nat) :
    ∃ x < 256, ℓ.init d (.byte v.name none b) = .num x := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
  have hlen : d.params.length = ℓ.args.length := hℓ.args.symm
  have hmem : (d.params[idx], ℓ.args[idx]'(hlen ▸ hidx)) ∈ d.params.zip ℓ.args := by
    rw [List.mem_iff_getElem]
    exact ⟨idx, by simp [hlen ▸ hidx, hidx], by simp⟩
  obtain ⟨⟨p, arg⟩, hfind⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨_, hmem, by simp⟩ : ((d.params.zip ℓ.args).find? (·.1.name == d.params[idx].name)).isSome)
  refine ⟨arg / 256 ^ b % 256, Nat.mod_lt _ (by decide), ?_⟩
  simp [KLaunch.init, Loc.init, hfind, bits, pow_mul]

/-- A record of a run is a `Valid` step's. -/
theorem valid_at {env : Env Reg Loc} : ∀ {rs : List (StepOut Loc)} {s t : TState Reg} {i : Nat} {r : StepOut Loc},
    Run env s rs t → rs[i]? = some r → ∃ s0 s1, Valid env s0 r s1
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, s, _, i, _, ⟨s1, hv, h⟩, hi => by
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨s, s1, hv⟩
    | succ i => exact valid_at h (by simpa using hi)

/-- A record a thread issues (`Prog.Later`) has a valid step's events, besides a failure; or it is a failure alone. -/
theorem later_at {env : Env Reg Loc} {s : TState Reg} {rs : List (StepOut Loc)} {i : Nat} {r : StepOut Loc}
    (h : Prog.Later env s rs) (hi : rs[i]? = some r) :
    (∃ q s0 s1, Valid env s0 q s1 ∧ r.unit = q.unit ∧ ∀ {k j : Nat} {e : Ev Loc}, e ≠ .fail →
      ((r.own[k]?).bind (·[j]?) = some e ↔ (q.own[k]?).bind (·[j]?) = some e)) ∨ r = .fail ⟨[], []⟩ := by
  obtain ⟨z, h⟩ := h
  induction rs generalizing s i with
  | nil => simp at hi
  | cons r0 rs ih =>
    obtain ⟨s1, hv, h⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rcases hv with hv | hf
      · exact .inl ⟨_, _, _, hv, rfl, fun _ => .rfl⟩
      · obtain rfl | ⟨_, q, _, hv, rfl⟩ := hf.record
        exacts [.inr rfl, .inl ⟨q, _, _, hv, rfl, fun he => by simp [fail_at, he]⟩]
    | succ i => exact ih (by simpa using hi) h

theorem writes_mapR {R R' : Type} {p : Perf} (f : R → R') (a : Op R p) : (a.mapR f).writes = a.writes := by
  cases a <;> rfl

/-! ## No step writes a `.param` byte -/

/-- **A variable's byte** (`Vars.locate`) is no meeting word, and, the names distinct, a `.param` byte only through
`.param`: a variable of another space has its own name. -/
theorem vlocate_np {dyn c t al n : Nat} {sp : Space} {l : Loc} (h : (d.vars dyn).locate c t sp al n = some l) :
    (∀ c w μ m, l ≠ .meet c w μ m) ∧ ((d.V.vars.map (·.name)).Nodup → sp ≠ .param → d.V.spaceOf l ≠ .param) := by
  unfold Vars.locate at h
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  rw [List.mem_filter] at ha
  obtain ⟨ha, hsa⟩ := ha
  simp only [KDecoded.vars, List.mem_map] at ha
  obtain ⟨v, hv, hva⟩ := ha
  have hn' : a.name = v.name ∧ a.space = v.space := by rw [← hva]; split <;> simp
  split at hf
  · simp only [Option.some.injEq] at hf
    subst hf
    refine ⟨by simp, fun hn hsp => ?_⟩
    have hs : a.space ≠ .param := by simpa using (show a.space = sp by simpa using hsa) ▸ hsp
    have key : d.V.vars.any (fun x => x.name == a.name && x.space == .param) = false := by
      rw [List.any_eq_false]; intro x hx hxp
      simp only [Bool.and_eq_true, beq_iff_eq] at hxp
      have := List.inj_on_of_nodup_map hn hx hv (hxp.1.trans hn'.1)
      rw [this, ← hn'.2] at hxp; exact hs hxp.2
    cases hsp' : a.space <;> simp [Vars.spaceOf, key]
  · cases hf

/-- **What a launch's window names** (`KLaunch.locate`): a variable's byte, a cell or an allocation's byte, so no meeting
word, and, the names distinct, a `.param` byte only through `.sp .param` (`Vars.locateIn`, D-PWIN). -/
theorem locate_np (t : Fin ℓ.nctas × Fin ℓ.nthreads) {w : Win} {al n : Nat} {l : Loc}
    (h : ((ℓ.prog d).env t).locate w al n = some l) :
    (∀ c w μ m, l ≠ .meet c w μ m) ∧ ((d.V.vars.map (·.name)).Nodup → w ≠ .sp .param → d.V.spaceOf l ≠ .param) := by
  change ℓ.locate d t.1 t.2 w al n = some l at h
  have hin : (d.vars ℓ.dyn).locateIn (ℓ.clusters) t.1 t.2 w al n = some l →
      (∀ c w μ m, l ≠ .meet c w μ m) ∧ ((d.V.vars.map (·.name)).Nodup → w ≠ .sp .param → d.V.spaceOf l ≠ .param) := by
    intro h
    by_cases hg : w = .generic
    · subst hg
      rw [Vars.locateIn_generic] at h
      split_ifs at h <;> exact ⟨(vlocate_np h).1, fun hn _ => (vlocate_np h).2 hn (by decide)⟩
    unfold Vars.locateIn at h
    split at h <;> (try split_ifs at h) <;> first
      | exact absurd rfl hg
      | exact ⟨(vlocate_np h).1, fun hn _ => (vlocate_np h).2 hn (by decide)⟩
      | exact ⟨(vlocate_np h).1, fun hn hw => (vlocate_np h).2 hn (fun hs => hw (by rw [hs]))⟩
      | (cases h; simp [Vars.spaceOf])
  have halloc : ℓ.allocLoc al n = some l →
      (∀ c w μ m, l ≠ .meet c w μ m) ∧ ((d.V.vars.map (·.name)).Nodup → w ≠ .sp .param → d.V.spaceOf l ≠ .param) := by
    intro h
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h
    simp [Vars.spaceOf]
  simp only [KLaunch.locate] at h
  split at h
  all_goals first
    | exact hin h
    | (split at h
       · cases h; exact hin ‹_›
       · exact halloc h)

/-- An unpaired kernel's threads have no peer (`KDecoded.paired`): a `tcgen05` operation spans the thread's CTA. -/
theorem env_pair (hp : d.paired = false) (t : Fin ℓ.nctas × Fin ℓ.nthreads) : ((ℓ.prog d).env t).pair = none := by
  simp [KLaunch.prog, KLaunch.env, threadEnv, hp]

/-- **A launch's placed location** (`Placed`) is no meeting word. -/
theorem placed_nm {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i : Instr Reg} {wr : Bool} {l : Loc}
    (h : Placed ((ℓ.prog d).env t) i wr l) (c w μ m : Nat) : l ≠ .meet c w μ m := by
  rcases h with ⟨_, _, _, hl, -⟩ | ⟨b, rfl⟩ | ⟨m', rfl⟩ | hl | hl
  · exact (locate_np t hl).1 c w μ m
  · simp [env_bar]
  · simp [env_round]
  · obtain ⟨_, _, rfl⟩ := KLaunch.env_alloc hl; simp
  · obtain rfl : l = .wg t.1 (t.2 / 128) := (Option.some.inj hl).symm; simp

/-- **A launch's placed location written by an instruction writing nothing through `.param`** (`writesParam`) is no
`.param` byte, the names distinct. -/
theorem placed_np (hn : (d.V.vars.map (·.name)).Nodup) {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i : Instr Reg} {l : Loc}
    (hi : writesParam i = false) (h : Placed ((ℓ.prog d).env t) i true l) : d.V.spaceOf l ≠ .param := by
  rcases h with ⟨w, al, n, hl, hw⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | hl | hl
  · exact (locate_np t hl).2 hn fun he => by simp [hw rfl he] at hi
  · simp [Vars.spaceOf, env_bar]
  · simp [Vars.spaceOf, env_round]
  · obtain ⟨_, _, rfl⟩ := KLaunch.env_alloc hl; simp [Vars.spaceOf]
  · obtain rfl : l = .wg t.1 (t.2 / 128) := (Option.some.inj hl).symm; simp [Vars.spaceOf]

/-- **No step writes a `.param` byte** (`step_fp`): a written location is placed (`placed_np`) or the step's meeting
word; `st.param` is not decoded, and no other window names a parameter's byte (`Vars.locateIn`, D-PWIN). -/
theorem step_writes (hpd : d.paired = false) (hn : (d.V.vars.map (·.name)).Nodup)
    (hpw : d.body.all (fun gi => !writesParam gi.2) = true) {t : Fin ℓ.nctas × Fin ℓ.nthreads} {s0 s1 : TState Reg}
    {r : StepOut Loc} (hv : Valid ((ℓ.prog d).env t) s0 r s1) :
    (∀ st ∈ r.own, ∀ b : Access Loc Empty .thread, .acc b ∈ st → b.op.writes → ∀ l ∈ b.fp, d.V.spaceOf l ≠ .param) ∧
      ∀ us ∈ r.unit, ∀ b ∈ us, b.op.writes → ∀ l ∈ b.fp, d.V.spaceOf l ≠ .param := by
  obtain ⟨g, i, hc, hu, pre, sync, post, he, hs, hpre, hpost⟩ := step_fp (env_pair hpd t) hv
  have hi : writesParam i = false := by
    simpa using List.all_eq_true.1 hpw (g, i) (List.mem_of_getElem? (by simpa [env_code] using hc))
  have hb : ∀ {sy la : Bool} {b : Access Loc Empty .thread}, Beside (Placed ((ℓ.prog d).env t) i) ((ℓ.prog d).env t) s0 (i.maskAt ((ℓ.prog d).env t) s0) sy la (.acc b) →
      b.op.writes → ∀ l ∈ b.fp, d.V.spaceOf l ≠ .param := by
    rintro sy la b (hb | ⟨-, -, hfp, -⟩) hw l hl
    · exact placed_np hn hi (by simpa [hw] using hb l hl)
    · rw [hfp, List.mem_singleton] at hl; subst hl; simp [Vars.spaceOf, env_meet]
  refine ⟨fun st hst b hbs hw l hl => ?_, fun us hus b hb hw l hl =>
    placed_np hn hi (by simpa [hw] using hu us hus b hb l hl)⟩
  rw [he, List.mem_append, List.mem_append] at hst
  rcases hst with (hst | hst) | hst
  · exact hb (hpre st hst _ hbs) hw l hl
  · rcases hs with rfl | ⟨x, ord, told, rfl⟩
    · simp at hst
    · simp only [syncEvs, meetEv, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl <;> simp at hbs <;> subst hbs <;> simp at hl <;> subst hl <;>
        simp [Vars.spaceOf, env_meet]
  · exact hb (hpost st hst _ hbs) hw l hl

/-- **The `.param` premise**: in an admitted execution, of records issued past failed lines too (`Prog.Later`), a
`.param` load's read reads its bytes' initial values, the launch's argument (`KLaunch.init`): no instruction the front
end decodes writes a `.param` byte (`st.param` is not decoded, and a generic address names no parameter byte, D-PWIN). -/
theorem param_reads (hpd : d.paired = false) (hn : (d.V.vars.map (·.name)).Nodup)
    (hpw : d.body.all (fun gi => !writesParam gi.2) = true)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (hadm : G.Admitted) {e w : E} {l : Loc} (hp : G.space l = .param)
    (hw : G.rf w l e) : G.IsInit w := by
  obtain ⟨hW, -, hin, -⟩ := hadm.wf.rf_wf w l e hw
  rw [hx.space] at hp
  obtain ⟨name, -, -, hev, -⟩ := hx
  cases he : G.ev w with
  | init l' v => exact ⟨l', v, he⟩
  | own t rr k x =>
    obtain ⟨n, j, rfl, -, hx'⟩ := Prog.own_name hev he
    obtain ⟨rec, hrec, hj⟩ := Option.bind_eq_some_iff.1 hx'
    cases x with
    | acc b =>
      obtain ⟨q, s0, s1, hv, -, hq⟩ | rfl := later_at (hL t) hrec
      swap; · simp [fail_at] at hj
      obtain ⟨st, hst, hj⟩ := Option.bind_eq_some_iff.1 ((hq (by simp)).1 hj)
      simp only [Exec.Writes, Exec.acc?, he, Option.any_some, writes_mapR] at hW
      simp only [Exec.In, Exec.fp, he, Ev.fp] at hin
      exact ((step_writes hpd hn hpw hv).1 st (List.mem_of_getElem? hst) b (List.mem_of_getElem? hj) hW l hin hp).elim
    | _ => simp [Exec.Writes, Exec.acc?, he] at hW
  | unit i b =>
    obtain ⟨t, n, u, j, rec, b0, -, hrec, hb0, -, hb⟩ := Prog.unit_name hev he
    simp only [Access.mk.injEq] at hb
    simp only [Option.bind_eq_some_iff] at hb0
    obtain ⟨us, hus, hj⟩ := hb0
    obtain ⟨q, s0, s1, hv, hq, -⟩ | rfl := later_at (hL t) hrec
    swap; · simp [StepOut.fail] at hus
    rw [hq] at hus
    simp only [Exec.Writes, Exec.acc?, he, Option.any_some] at hW
    simp only [Exec.In, Exec.fp, he] at hin
    rw [← writes_mapR name, hb.2, writes_mapR] at hW
    rw [hb.1] at hin
    exact ((step_writes hpd hn hpw hv).2 us (List.mem_of_getElem? hus) b0 (List.mem_of_getElem? hj) hW l hin hp).elim

/-- **A `.param` load reads the launch's bytes** (`paramVal`), from `param_reads`, at every step of the runs. -/
theorem param_step (hpd : d.paired = false) (hℓ : ℓ.Admits d) (hn : (d.V.vars.map (·.name)).Nodup)
    (hpw : d.body.all (fun gi => !writesParam gi.2) = true)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) {E : Type}
    {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (hadm : G.Admitted) {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i : Nat} {s0 s1 : TState Reg} {r : StepOut Loc}
    (hri : (runs t)[i]? = some r) (hv : Valid ((ℓ.prog d).env t) s0 r s1)
    (covered : ∀ g sem k ds a, d.body[s0.pc]? = some (g, .ld sem (.sp .param) k ds a) →
      ∀ j fp sem' v, ownAt runs t i 0 j = some (.acc ⟨fp, .read sem' .ret v⟩) →
        ∃ e, G.ev e = .own t (t,i) 0 (.acc ⟨fp, .read sem' .ret v⟩)) :
    ParamOk (paramVal d ℓ) ((ℓ.prog d).env t) s0 r := by
  intro g sem k ds a hc hk j v ⟨fp, sem', hj⟩
  have hown : ownAt runs t i 0 j = some (.acc ⟨fp, .read sem' .ret v⟩) := by simpa [ownAt, hri] using hj
  obtain ⟨e, he⟩ := covered g sem k ds a hc j fp sem' v hown
  unfold Valid at hv
  rw [hc] at hv
  rcases post_of_step hv with ⟨-, told, pick, hs⟩ | ⟨-, rfl, -⟩
  swap
  · simp at hj
  simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨x, hx0, ls, hls, rfl, -⟩ := hs
  simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hj
  obtain ⟨⟨l, n⟩, hz, hlw⟩ := hj
  simp only [Ev.acc.injEq, Access.mk.injEq, Op.read.injEq] at hlw
  obtain ⟨rfl, -, -, hv'⟩ := hlw
  rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at hz
  obtain ⟨_, hz, e⟩ := hz
  cases e
  -- the element's bytes: `Env.elems`' `j`th, each a `.param` byte (`env_locate_param`)
  have hfp : (List.range k).mapM (fun b => paramLoc d ℓ (x + j * k + b)) = some l := by
    simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at hls
    obtain ⟨-, -, hls⟩ := hls
    have h1 := mapM_getElem hls j
    rw [hz] at h1
    have hj' : j < ds.length := by
      by_contra hh
      rw [List.getElem?_eq_none (by simpa using hh)] at h1
      cases h1
    rw [List.getElem?_range hj'] at h1
    simpa [paramLoc, env_locate_param] using h1.symm
  have hlen : l.length = k := by simpa using mapM_length hfp
  have hbyte : ∀ y ∈ l, ∃ v ∈ d.params, ∃ b, y = .byte v.name none b := by
    intro y hy
    obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hy
    have h1 := mapM_getElem hfp b
    rw [hb] at h1
    obtain ⟨b', -, hb'⟩ := Option.bind_eq_some_iff.1 h1.symm
    exact paramLoc_byte hb'
  have honly : ∀ w y, G.rf w y e → G.IsInit w := by
    intro w y hrf
    have hin := (hadm.wf.rf_wf w y e hrf).2.2.2
    simp only [Exec.In, Exec.fp, he, Ev.fp] at hin
    obtain ⟨v, hv, b, rfl⟩ := hbyte y hin
    exact param_reads hpd hn hpw hL hx hadm (by rw [hx.space]; exact param_space hv b) hrf
  have hnum : ∀ y ∈ l.map (ℓ.init d), ∃ x < 256, y = .num x := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    obtain ⟨v, hv, b, rfl⟩ := hbyte z hz
    exact param_init hℓ hv b
  obtain ⟨y, rfl, hy⟩ := load_of_inits hx hadm he (a := paramVal d ℓ k x j)
    (fun b z hb => by
      have h1 := bytesNum_byte hnum b (ℓ.init d z) (by simp [List.getElem?_map, hb])
      simpa [paramVal, hfp] using h1) honly
  have hlt : paramVal d ℓ k x j < 256 ^ k := by
    have h1 := bytesNum_lt hnum
    simpa [paramVal, hfp, hlen] using h1
  refine ⟨x, y, hx0, rfl, ?_⟩
  rw [hlen, Nat.mod_eq_of_lt hlt] at hy
  rw [show (2 : Nat) ^ (8 * k) = 256 ^ k by rw [pow_mul]; rfl, hy]

theorem runP_prefix {env : Env Reg Loc} {P : TState Reg → StepOut Loc → Prop} :
    ∀ {rs : List (StepOut Loc)} {s t : TState Reg}, Run env s rs t →
      (∀ (i : Nat) s0 r s1, rs[i]? = some r → Valid env s0 r s1 → Run env s (rs.take i) s0 → P s0 r) →
      RunP env P s rs t
  | [], _, _, h, _ => h
  | r :: rs, s, t, ⟨s1, hv, h⟩, hP =>
    ⟨s1, hv, hP 0 s r s1 rfl hv rfl, runP_prefix h fun i s0 r' s1' hi hv' hpre =>
      hP (i + 1) s0 r' s1' (by simpa using hi) hv' ⟨s1, hv, hpre⟩⟩

/-- **The `.param` premise over the runs** (from `param_reads`): one function of the address gives every `.param`
load's reads, in every thread's run. -/
def Inputs (ℓ : KLaunch) (d : KDecoded) (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)) : Prop :=
  ∀ {t i s r s'}, (runs t)[i]? = some r → Valid ((ℓ.prog d).env t) s r s' →
    Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start ((runs t).take i) s →
    ParamOk (paramVal d ℓ) ((ℓ.prog d).env t) s r

theorem Inputs.run (hP : Inputs ℓ d runs) (hr : (ℓ.prog d).Runs runs) (t : Fin ℓ.nctas × Fin ℓ.nthreads) :
    ∃ s, RunP ((ℓ.prog d).env t) (ParamOk (paramVal d ℓ) ((ℓ.prog d).env t)) ((ℓ.prog d).env t).start (runs t) s :=
  (hr.1 t).elim fun s hs => ⟨s, runP_prefix hs fun _ _ _ _ hi hv hpre => hP hi hv hpre⟩

/-- The inputs on a prefix are determined by the execution of all issued
records, including those after a failure. -/
theorem param_steps {issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
    (hpd : d.paired = false) (hℓ : ℓ.Admits d) (hn : (d.V.vars.map (·.name)).Nodup)
    (hpw : d.body.all (fun gi => !writesParam gi.2) = true)
    (sub : ∀ t, runs t <+: issued t)
    (hl : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (issued t))
    {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
    (hx : (ℓ.prog d).Executes issued G) (hadm : G.Admitted) : Inputs ℓ d runs := by
  intro t i s r s' hi hv _
  have here : (issued t)[i]? = some r := by
    obtain ⟨_,eq⟩ := sub t
    rwa [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose]
  exact param_step hpd hℓ hn hpw hl hx.upTo hadm here hv
    fun _ _ _ _ _ _ _ _ _ _ h => hx.own_event h

/-- Meetings of a warp at the same count are at one word, have the same site and agree on every certified operand,
given agreement of deallocation addresses, where only a run's last line may fail (`quiet`). -/
theorem meet_sites (hc : C.ok true true d.body d.sregs = true) (hb : Blk ℓ)
    (hr : (ℓ.prog d).Runs runs) (quiet : ∀ t, ∀ r ∈ (runs t).dropLast, r.fails = false) (hP : Inputs ℓ d runs)
    {t t' : Fin ℓ.nctas × Fin ℓ.nthreads} {i k j i' k' j' c w μ μ' m : Nat} {o o' : Offer} {ins ins' : Offers}
    (h : ownAt runs t i k j = some (.meet (.meet c w μ m) o ins))
    (h' : ownAt runs t' i' k' j' = some (.meet (.meet c w μ' m) o' ins')) :
    μ = μ' ∧ o.site = o'.site ∧ (Checked d.body o.site = true →
      (∀ g t n, d.body[o.site]? = some (g, .dealloc t n) →
        (Nat.unpair o.arg).2 = (Nat.unpair o'.arg).2) → o.arg = o'.arg) := by
  have hm := meetIn_of_ownAt h
  have hm' := meetIn_of_ownAt h'
  obtain ⟨s, hs⟩ := hP.run hr t
  obtain ⟨s', hs'⟩ := hP.run hr t'
  obtain ⟨_, _, -, hl⟩ := meets_ge hs.run hm
  obtain ⟨_, _, -, hl'⟩ := meets_ge hs'.run hm'
  obtain ⟨rfl, rfl, -⟩ := Loc.meet.inj hl
  obtain ⟨hct, hw, -⟩ := Loc.meet.inj hl'
  have hmt : Mates ((ℓ.prog d).env t) ((ℓ.prog d).env t') := mates hct hw
  have hW : WSync C ((ℓ.prog d).env t).code.length ((ℓ.prog d).env t).start ((ℓ.prog d).env t').start :=
    start_sync hc hb hct hw
  exact (lanes (PV := paramVal d ℓ) (μ := μ) (μ' := μ') (m := m) hmt hc _ (runs t) (runs t') le_rfl hW hs hs' (quiet t) (quiet t')
    (fun _ _ _ _ _ h h' => met_eq hr.2.1 h h') hm hm').imp_left fun h => (Loc.meet.inj h).2.2.1

/-- A deallocation's address agrees at each meeting word. Its column count already agrees
by the same certificate as for allocation. -/
def FreeAgrees (ℓ : KLaunch) (d : KDecoded) (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)) : Prop :=
  ∀ t i k j t' i' k' j' l o o' ins ins' g a n,
    ownAt runs t i k j = some (.meet l o ins) → ownAt runs t' i' k' j' = some (.meet l o' ins') →
    d.body[o.site]? = some (g, .dealloc a n) → (Nat.unpair o.arg).2 = (Nat.unpair o'.arg).2

/-- Pairwise agreement with one record covers every offer in its instance. -/
theorem offers_of_same (hr : (ℓ.prog d).Runs runs)
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i k j : Nat} {l : Loc} {o : Offer} {ins : Offers}
    (h : ownAt runs t i k j = some (.meet l o ins))
    (same : ∀ {t' i' k' j' o' ins'}, ownAt runs t' i' k' j' = some (.meet l o' ins') →
      o.site = o'.site ∧ (Checked d.body o.site = true →
        (∀ g a n, d.body[o.site]? = some (g, .dealloc a n) →
          (Nat.unpair o.arg).2 = (Nat.unpair o'.arg).2) → o.arg = o'.arg))
    (hD : ∀ g a n, d.body[o.site]? = some (g, .dealloc a n) →
      ∀ t' i' k' j' o' ins', ownAt runs t' i' k' j' = some (.meet l o' ins') →
        (Nat.unpair o.arg).2 = (Nat.unpair o'.arg).2) :
    ins.all (·.site == o.site) = true ∧ (Checked d.body o.site = true → ins.all (·.arg == o.arg) = true) := by
  have hq : ∀ (q : Fin 32) o', ins q = some o' → o'.site = o.site ∧ (Checked d.body o.site = true → o'.arg = o.arg) := by
    intro q o' hq
    obtain ⟨t', i', k', j', y, h', -⟩ := (hr.2.1 t i k j l o ins h q o').1 hq
    obtain ⟨hs, ha⟩ := same h'
    exact ⟨hs.symm, fun hk => (ha hk fun g a n hcode => hD g a n hcode t' i' k' j' o' y h').symm⟩
  have hall : ∀ p : Offer → Bool, (∀ (q : Fin 32) o', ins q = some o' → p o' = true) → ins.all p = true := by
    intro p hp
    simp only [Offers.all, List.all_eq_true, List.mem_finRange, true_implies]
    intro q
    cases hi : ins q with
    | none => rfl
    | some o' => simpa using hp q o' hi
  refine ⟨hall _ fun q o' h1 => by simp [(hq q o' h1).1], fun hk => hall _ fun q o' h1 => by simp [(hq q o' h1).2 hk]⟩

/-- Each offer in the instance agrees on the site and the certified operands. -/
theorem offers_agree (hc : C.ok true true d.body d.sregs = true) (hb : Blk ℓ)
    (hr : (ℓ.prog d).Runs runs) (quiet : ∀ t, ∀ r ∈ (runs t).dropLast, r.fails = false) (hP : Inputs ℓ d runs)
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i k j : Nat} {l : Loc} {o : Offer} {ins : Offers}
    (h : ownAt runs t i k j = some (.meet l o ins))
    (hD : ∀ g a n, d.body[o.site]? = some (g, .dealloc a n) →
      ∀ t' i' k' j' o' ins', ownAt runs t' i' k' j' = some (.meet l o' ins') →
        (Nat.unpair o.arg).2 = (Nat.unpair o'.arg).2) :
    ins.all (·.site == o.site) = true ∧ (Checked d.body o.site = true → ins.all (·.arg == o.arg) = true) :=
  offers_of_same hr h (fun h' => by
    obtain ⟨_, hs⟩ := hP.run hr t
    obtain ⟨_, _, -, rfl⟩ := meets_ge hs.run (meetIn_of_ownAt h)
    exact (meet_sites hc hb hr quiet hP h h').2) hD

end Launch

end Lachesis.Warp
