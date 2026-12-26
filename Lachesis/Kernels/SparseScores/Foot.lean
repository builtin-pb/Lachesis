import Kernels.SparseScores.Sim
import Proofs.Kit.Warp.Sites
import Proofs.Kit.Warp.Arrivals

/-! # Where a step's writes lie

No write of the text lies in a byte that stays (`Fixed`): it is in shared memory, in Tensor Memory, at a barrier's or an allocator's word, or, of the plain stores to global memory, where their address says, in the output (`Keep`).
-/

namespace Lachesis.SparseScores.Pf
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {ev : Env Reg Loc} {s z : State} {i : Instr Reg} {r : Rec}

/-- No access writes a byte that stays. -/
def Low (k : KLaunch) (r : Rec) : Prop := (∀ st ∈ r.own, ∀ b : Access Loc Empty .thread, .acc b ∈ st → b.op.writes = true → ∀ l ∈ b.fp, ¬Fixed k l) ∧
  ∀ u ∈ r.unit, ∀ b ∈ u, b.op.writes = true → ∀ l ∈ b.fp, ¬Fixed k l
theorem Low.nil : Low k ⟨[], []⟩ := ⟨by simp, by simp⟩

/-- No event of a step but its meeting's own is at a meeting's word. -/
abbrev Off_ (_ : Bool) (l : Loc) : Prop := ∀ c w μ m, l ≠ .meet c w μ m

theorem no_pair (h : Setup k d) (t : Thread k) : (env k d t).pair = none := Warp.env_pair h.dec.paired t
theorem Setup.apart (h : Setup k d) : Warp.Apart k d := .unpaired h.dec.paired
theorem foot (h : Setup k d) (hv : Valid (env k d t) s r z) : ∃ μ, Warp.Fp Off_ (env k d t) s μ r := by
  obtain ⟨g, i, -, hf⟩ := Warp.step_fp (no_pair h t) hv
  exact ⟨_, hf.mono rfl rfl fun _ _ h => Warp.placed_nm h⟩
theorem run_foot (h : Setup k d) {rs : List Rec} : ∀ {s z : State}, Run (env k d t) s rs z → ∀ {i : Nat} {r : Rec}, rs[i]? = some r → ∃ s0 μ, Warp.Fp Off_ (env k d t) s0 μ r := by
  induction rs with
  | nil => intro s z _ i r hi; simp at hi
  | cons r0 rs ih =>
    rintro s z ⟨s1, hv, hl⟩ i r hi
    cases i with
    | zero => obtain rfl : r0 = r := by simpa using hi
              exact ⟨s, foot h hv⟩
    | succ i => exact ih hl (by simpa using hi)

/-! ## Which places are fixed -/

theorem fixed_ne {l : Loc} (h : ∀ v b, l ≠ .byte v none b) (h' : ∀ i b, l ≠ .heap i b) : ¬Fixed k l := by
  rintro (⟨v, -, j, -, e⟩ | ⟨x, -, j, -, e⟩)
  · exact h _ _ e
  · obtain ⟨_, _, -, -, -, e⟩ := allocLoc_byte e; exact h' _ _ e

/-- The windows of the text's own writes, but for the stores to global memory. -/
def low : Win → Bool | .sp .shared | .cluster | .sp .tmem => true | _ => false
theorem locate_low (h : Setup k d) {w : Win} {al n : Nat} {l : Loc} (hw : low w = true) (hl : (env k d t).locate w al n = some l) : ¬Fixed k l := by
  have sh {c u n} (hl : (d.vars k.dyn).locate c u .shared al n = some l) : ¬Fixed k l := by
    rw [Vars.locate, h.sharedVars, List.findSome?_singleton] at hl
    split at hl
    · cases hl; exact fixed_ne (by simp [smemVar]) (by simp)
    · cases hl
  unfold low at hw
  split at hw
  · change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .shared) al n = some l at hl
    simp only [Vars.locateIn] at hl; split at hl
    · exact sh hl
    · cases hl
  · change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 .cluster al n = some l at hl
    simp only [Vars.locateIn] at hl; split at hl
    · exact sh hl
    · cases hl
  · change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) al n = some l at hl
    simp only [Vars.locateIn] at hl; split at hl
    · cases hl; exact fixed_ne nofun nofun
    · cases hl
  · cases hw
theorem bytes_low (h : Setup k d) {w : Win} {al m n : Nat} {ls : Fp} (hw : low w = true) (hl : (env k d t).bytes w al m n = some ls) : ∀ l ∈ ls, ¬Fixed k l := fun l hm => by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨_, -, hl⟩ := hl
  obtain ⟨_, -, hl⟩ := mapM_mem hl l hm
  exact locate_low h hw hl

/-- The output's bytes stay not. -/
theorem out_low (h : Setup k d) {n : Nat} {l : Loc} (hn : Arr.out.addr k ≤ n ∧ n < Arr.out.addr k + Arr.out.size k) (hl : (env k d t).locate (.sp .global) 1 n = some l) : ¬Fixed k l := by
  rw [h.global] at hl
  rintro (⟨v, -, j, -, e⟩ | ⟨x, hx, j, hj, e⟩)
  · obtain ⟨_, _, -, -, -, e'⟩ := allocLoc_byte hl; rw [e] at e'; cases e'
  · have h1 := h.host.apart x (by rcases hx with rfl | rfl <;> decide)
    have := KLaunch.allocLoc_inj hl e
    unfold Apart at h1; omega

/-! ## The lines -/

/-- The thread's environment without global memory. -/
def cut (env : Env Reg Loc) : Env Reg Loc := { env with locate := fun w al n => match w with | .sp .shared | .cluster | .sp .tmem | .sp .param => env.locate w al n | _ => none }

/-- The lines whose steps ask nothing of it. -/
def easy : Instr Reg → Bool
  | .ld .weak (.sp .param) .. | .ld .weak (.sp .shared) .. | .st .weak (.sp .shared) .. | .mbInit .. | .arrive _ (.sp .shared) .. | .bar .. | .barWarp .. | .tcLd .. | .tcWait .. | .elect .. | .shfl .. | .fence .. | .waitLoop ..
  | .policy .. | .mapa .. | .groupCommit .. | .asyncWait .. | .exit | .trap | .alu .. | .approx .. | .unpack .. | .bra .. | .setmaxnreg | .alloc .. | .dealloc .. => true
  | _ => false

set_option maxHeartbeats 1000000 in
theorem step_cut (hi : easy i = true) {told : Told} {pick : Pick} : Instr.step (cut ev) s told pick i = Instr.step ev s told pick i := by
  cases i
  case ld sem w _ _ _ =>
    rcases sem with _ | _ <;> cases w with
    | sp u => cases u <;> first | (cases hi; done) | rfl
    | _ => first | (cases hi; done) | rfl
  case st sem w _ _ _ =>
    rcases sem with _ | _ <;> cases w with
    | sp u => cases u <;> first | (cases hi; done) | rfl
    | _ => first | (cases hi; done) | rfl
  case arrive sem w _ _ _ _ =>
    cases w with
    | sp u => cases u <;> first | (cases hi; done) | rfl
    | _ => first | (cases hi; done) | rfl
  all_goals first | (cases hi; done) | rfl

theorem low_of_fp {P : Bool → Loc → Prop} {μ : Nat} (hP : ∀ l, P true l → ¬Fixed k l) (hm : ∀ μ m, ¬Fixed k (ev.meet μ m)) (hf : Warp.Fp P ev s μ r) : Low k r := by
  obtain ⟨h1, pre, sync, post, h2, h3, h4, h5⟩ := hf
  have bes {sy la : Bool} {a : Access Loc Empty .thread} (hb : Warp.Beside P ev s μ sy la (.acc a)) (hw : a.op.writes = true) : ∀ l ∈ a.fp, ¬Fixed k l := fun l hl => by
    rcases hb with hb | ⟨-, -, hb, -⟩
    · exact hP _ (hw ▸ hb l hl)
    · rw [hb] at hl; obtain rfl := List.mem_singleton.1 hl; exact hm _ _
  refine ⟨fun st hst a ha hw l hl => ?_, fun u hu a ha hw l hl => hP _ (hw ▸ h1 u hu a ha l hl)⟩
  rw [h2] at hst
  rcases List.mem_append.1 hst with hst | hst
  · rcases List.mem_append.1 hst with hst | hst
    · exact bes (h4 st hst _ ha) hw l hl
    · rcases h3 with rfl | ⟨x, o, told, rfl⟩
      · cases hst
      · have : l = ev.meet μ s.meets := by
          simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at hst
          rcases hst with rfl | rfl <;> simp [meetEv] at ha <;> subst ha <;> simpa using hl
        rw [this]; exact hm _ _
  · exact bes (h5 st hst _ ha) hw l hl

/-- The lines of the text by the way their writes are seen to lie where they do. -/
def kind : Instr Reg → Bool
  | .ld .weak (.sp .global) .. | .commit .. | .prefetchMap .. | .mma .. | .tcCp .. | .cpBulk .cluster (.sp .global) .. | .st .weak (.sp .global) 2 _ [_] => true
  | i => easy i
theorem kinds : ∀ p < 1848, kind (line p).2 = true := by decide +kernel

theorem sides_eq (h : Setup k d) : (env k d t).sides = some [.own] := by
  unfold Env.sides; rw [no_pair h]
theorem alloc_eq (h : Setup k d) : (env k d t).alloc = some (.alloc t.1 1) := by
  change some (if d.paired = true then Loc.alloc (evenCta k.clusters t.1) 2 else .alloc t.1 1) = _
  rw [h.dec.paired]; rfl

theorem placed_low (h : Setup k d) (hi : Warp.writesParam i = false) {l : Loc} (hl : Warp.Placed (cut (env k d t)) i true l) : ¬Fixed k l := by
  rcases hl with ⟨w, al, n, hl, hw⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | hl | hl
  · simp only [cut] at hl
    split at hl
    · exact locate_low h rfl hl
    · exact locate_low h rfl hl
    · exact locate_low h rfl hl
    · rw [hw rfl rfl] at hi; cases hi
    · cases hl
  · exact fixed_ne nofun nofun
  · exact fixed_ne nofun nofun
  · rw [show (cut (env k d t)).alloc = (env k d t).alloc from rfl, alloc_eq h] at hl; cases hl; exact fixed_ne nofun nofun
  · change some (Loc.wg _ _) = _ at hl; cases hl; exact fixed_ne nofun nofun

theorem tmem_cell (h : Setup k d) {al n : Nat} {l : Loc} (hl : (env k d t).locate (.sp .tmem) al n = some l) : ¬Fixed k l := locate_low h rfl hl

theorem noparam : ∀ p < 1848, Warp.writesParam (line p).2 = false := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- **No step writes a byte that stays**, if its store to global memory, where it is one, goes to the output. -/
theorem low_step (h : Setup k d) (hk : kind i = true) (hp : Warp.writesParam i = false) {told : Told} {pick : Pick} (hs : Instr.step (env k d t) s told pick i = some (r, z))
    (ho : ∀ n a v, i = .st .weak (.sp .global) n a [v] → ∃ x, s.val (env k d t) a = some x ∧ Arr.out.addr k ≤ x ∧ x + 2 ≤ Arr.out.addr k + Arr.out.size k) : Low k r := by
  by_cases he : easy i = true
  · rw [← step_cut he] at hs
    exact low_of_fp (ev := cut (env k d t)) (fun l hl => placed_low h hp hl) (fun μ m => by change ¬Fixed k (.meet _ _ _ _); exact fixed_ne nofun nofun) (Warp.instr_fp (show (cut (env k d t)).pair = none from no_pair h t) hs)
  cases i <;> first | (exact absurd rfl he) | (cases hk; done) | (exact absurd hk he) | skip
  case ld sem w n ds a =>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_, -, ls, -, hs⟩ := hs
    cases hs
    refine ⟨fun st hst b hb hw => ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hst
    obtain ⟨_, -, hb⟩ := List.mem_map.1 hb
    cases hb; cases hw
  case st sem w n a vs =>
    obtain ⟨rfl, rfl, rfl, v, rfl⟩ : sem = .weak ∧ w = .sp .global ∧ n = 2 ∧ ∃ v, vs = [v] := by
      unfold kind at hk; split at hk <;> simp_all [easy]
    obtain ⟨x, hx, h1, h2⟩ := ho _ _ _ rfl
    simp only [Instr.step, hx, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hs
    obtain ⟨ls, hls, xs, hxs, hs⟩ := hs
    cases hs
    refine ⟨fun st hst b hb hw l hl => ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hst
    obtain ⟨⟨fp, u⟩, hz, hb⟩ := List.mem_map.1 hb
    cases hb
    have hf := (List.of_mem_zip hz).1
    simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at hls
    obtain ⟨_, -, hls⟩ := hls
    obtain ⟨j, hj, hls⟩ := mapM_mem hls fp hf
    obtain ⟨j', hj', hls⟩ := mapM_mem hls l hl
    simp only [List.length_singleton, List.mem_range] at hj hj'
    exact out_low h (by omega) hls
  case commit mb cm =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, _, -, _, -, us, hus, rfl, -⟩ := hs
    refine ⟨by simp, fun u hu b hb hw l hl => ?_⟩
    obtain ⟨⟨⟨w, ad⟩, v⟩, hx, he⟩ := mapM_mem hus u hu
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨_, -, lb, hlb, rfl⟩ := he
    obtain rfl := List.mem_singleton.1 hb
    have hw : w = .cluster := by rcases Warp.dests_win _ (List.fst_mem_of_mem_zipIdx hx) with h | h <;> exact h
    subst hw
    exact bytes_low h rfl hlb l hl
  case prefetchMap a =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, _, -, rfl, -⟩ := hs
    exact .nil
  case mma =>
    simp only [Instr.step, sides_eq h, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, ss, rfl, _, -, _, -, us, hus, rfl, -⟩ := hs
    refine ⟨by simp, fun u hu b hb hw l hl => ?_⟩
    obtain ⟨_, -, he⟩ := mapM_mem hus u hu
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨rs, -, c, hc, ds, hds, rfl⟩ := he
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨⟨⟨fp, _⟩, _⟩, -, rfl⟩ := List.mem_map.1 hb; cases hw
    · split at hb
      · cases hb
      · obtain rfl := List.mem_singleton.1 hb
        have hc := List.mem_singleton.1 (List.mem_of_getElem? hc)
        subst hc
        unfold Env.mmaCells at hds
        obtain ⟨_, -, hl⟩ := mapM_mem hds l hl
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
        obtain ⟨l', hl, e⟩ := hl
        cases e
        exact tmem_cell h hl
  case tcCp =>
    simp only [Instr.step, sides_eq h, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, _, -, _, -, _, -, ss, rfl, us, hus, rfl, -⟩ := hs
    refine ⟨fun st hst b hb => ?_, fun u hu b hb hw l hl => ?_⟩
    · obtain rfl := List.mem_singleton.1 hst; simp at hb
    obtain ⟨⟨⟨c, _⟩, _⟩, hx, he⟩ := mapM_mem hus u hu
    have hc := List.fst_mem_of_mem_zipIdx hx
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hc
    obtain ⟨c', hc, _, -, rfl, rfl⟩ := hc
    obtain rfl := List.mem_singleton.1 hc
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨ls, -, sp, hsp, cs, hcs, rfl⟩ := he
    simp at hb; rcases hb with rfl | rfl
    · cases hw
    · obtain ⟨a, ha, h3⟩ := mapM_mem hcs l hl
      cases h3
      obtain ⟨n, -, h4⟩ := mapM_mem hsp l ha
      exact tmem_cell h h4
  case cpBulk dw sw dst src sz mb cm g =>
    obtain ⟨rfl, rfl⟩ : dw = .cluster ∧ sw = .sp .global := by unfold kind at hk; split at hk <;> simp_all [easy]
    refine ⟨fun st hst b hb hw => ?_, fun u hu b hb hw l hl => ?_⟩
    · obtain ⟨⟨rest, ho', hr⟩, -⟩ := cpBulk_own hs
      rw [ho'] at hst
      rcases List.mem_cons.1 hst with rfl | hst
      · simp at hb
      · rw [hr st hst] at hb; simp at hb
    · obtain ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨w, _, _, -, hw', hd⟩ := bulk_access hs hu hb
      · cases hw
      · cases hw
      · obtain rfl : w = .cluster := by rcases Warp.dests_win _ hw' with h | h <;> exact h
        rcases hd with ⟨_, _, _, _, -, rfl, hm⟩ | ⟨hd, -⟩
        · exact bytes_low h rfl hm l hl
        · obtain ⟨_, _, -, hn⟩ := hd l hl; exact locate_low h rfl hn
end
end Lachesis.SparseScores.Pf
