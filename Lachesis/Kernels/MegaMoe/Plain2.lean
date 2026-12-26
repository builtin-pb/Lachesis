import Kernels.MegaMoe.BarX
import Kernels.MegaMoe.Parts
import Kernels.MegaMoe.Foot

/-! # Where a step's accesses lie

But for the lines that count (`words`), an access is at the step's own meeting, or at a place that an address names, or at the pair's column of Tensor Memory and its keepers. `lies` says so for any class of places that holds these. -/

namespace Lachesis.MegaMoe.Lie
open Front Warp

variable {g' : Bool} {k : KLaunch} {d : KDecoded} {C : Call} {t : Thread k} {s z : TState Reg} {r : StepOut Loc} {i : Instr Reg}

/-- The windows by which lines name places other than parameters: of the block, the pair and Tensor Memory, and with `g'` of the device. -/
def winG (g' : Bool) : Win → Bool | .sp .shared | .cluster | .sp .tmem => true | .sp .global => g' | _ => false

/-- A class of places that holds what thread `t` can name in these windows, and its pair's keepers of Tensor Memory. -/
structure Shut (g' : Bool) (k : KLaunch) (d : KDecoded) (t : Thread k) (P : Loc → Prop) : Prop extends MegaMoe.Shut (winG g') k d t P where
  alloc : P (.alloc (ld t.1) 2)
  hand : P (.hand (ld t.1))

/-- The lines at a word of their own, and two that the text has not. -/
def words : Instr Reg → Bool | .bar .. | .cluArrive _ | .cluWait | .setmaxnreg | .relinquish | .casSpin .. => true | _ => false

/-- The lines that name places in those windows only: all but the loads of parameters. -/
def wins (g' : Bool) : Instr Reg → Bool
  | .ld _ sp .. | .st _ sp .. | .atom _ sp .. | .red _ sp .. | .spin _ sp .. | .arrive _ sp .. | .mbTx _ _ sp .. | .tmapReplace sp .. => winG g' sp
  | .cpBulk dw sw _ _ _ _ none false => g' && decide (dw = .cluster ∧ sw = .sp .global ∨ dw = .sp .global ∧ sw = .sp .shared)
  | .cpBulk .. | .redAsync .. | .tryCancel .. | .ldNc .. | .cpReduce .. | .cpAsync .. | .cpFenceProxy .. | .tmapAcquire .. => false
  | .prefetchMap _ => g'
  | _ => true

theorem step_bare {ev : Env Reg Loc} {b : BarId → Loc} {m : Nat → Loc} {q q' : Option Loc} (hi : asksPair i = false) (hn : words i = false) (hw : wins g' i = true) (hc : ∀ a m, i ≠ .commit a m) (hb : ∀ dw sw dst src sz mb cm g, i ≠ .cpBulk dw sw dst src sz mb cm g) {told : Told} {pick : Pick} : Instr.step (cut (winG g') ev b m q q') s told pick i = Instr.step ev s told pick i := by
  cases i
  case bar | cluArrive | cluWait | setmaxnreg | casSpin => cases hn
  case alloc | dealloc | mma | tcCp | relinquish => cases hi
  case waitLoop => simp only [Instr.step]; rfl
  case spin => exact spin_cut hw
  case redAsync | tryCancel | ldNc | cpReduce | cpAsync | cpFenceProxy | tmapAcquire => cases hw
  case prefetchMap => obtain rfl : g' = true := hw; rfl
  case commit => exact absurd rfl (hc _ _)
  case ld sem sp n ds a => rcases sp with _ | sp | _ <;> first | (cases hw; done) | rfl | (cases sp <;> first | (cases hw; done) | rfl | (obtain rfl : g' = true := hw; rfl))
  case st sem sp n a xs => rcases sp with _ | sp | _ <;> first | (cases hw; done) | rfl | (cases sp <;> first | (cases hw; done) | rfl | (obtain rfl : g' = true := hw; rfl))
  case atom sem sp n o x a xs => rcases sp with _ | sp | _ <;> first | (cases hw; done) | rfl | (cases sp <;> first | (cases hw; done) | rfl | (obtain rfl : g' = true := hw; rfl))
  case red sem sp n m o a xs => rcases sp with _ | sp | _ <;> first | (cases hw; done) | rfl | (cases sp <;> first | (cases hw; done) | rfl | (obtain rfl : g' = true := hw; rfl))
  case arrive sem sp x a n tx => rcases sp with _ | sp | _ <;> first | (cases hw; done) | rfl | (cases sp <;> first | (cases hw; done) | rfl | (obtain rfl : g' = true := hw; rfl))
  case mbTx e sc sp a tx => rcases sp with _ | sp | _ <;> first | (cases hw; done) | rfl | (cases sp <;> first | (cases hw; done) | rfl | (obtain rfl : g' = true := hw; rfl))
  case tmapReplace sp a f v => rcases sp with _ | sp | _ <;> first | (cases hw; done) | rfl | (cases sp <;> first | (cases hw; done) | rfl | (obtain rfl : g' = true := hw; rfl))
  case cpBulk => exact absurd rfl (hb _ _ _ _ _ _ _ _)
  all_goals rfl

/-- **What a bulk copy starts**: a read of what it copies, a write of it, of zeros where a tile is cut off, and a signal; before these a read of its map, where that lies in memory. -/
theorem bulk_units {dw sw : Win} {dst src : Src Nat} {sz : Span Nat} {mb : Option (Src Nat)} {told : Told} {pick : Pick} (hst : Instr.step (env k d t) s told pick (.cpBulk dw sw dst src sz mb none false) = some (r, z)) :
    ∃ vd vs vm, s.val (env k d t) dst = some vd ∧ s.val (env k d t) src = some vs ∧ mb.mapM (s.val (env k d t)) = some vm ∧ (∀ st ∈ r.own, ∀ b : Access Loc Empty .thread, Ev.acc b ∉ st) ∧
      ∃ M, (M = (env k d t).tmap (if sw = .sp .global then vs else vd) ∨ (∀ n, sz ≠ .bytes n) ∧ ∃ l, (env k d t).bytes (.sp .global) 128 128 (if sw = .sp .global then vs else vd) = some l) ∧ ∀ un ∈ r.unit, ∀ b ∈ un,
        ((∃ o v, b.op = .read .weak (.feed o) v) ∧ (∀ n, sz ≠ .bytes n) ∧ (env k d t).bytes (.sp .global) 128 128 (if sw = .sp .global then vs else vd) = some b.fp) ∨
        (∃ ps, (env k d t).copies s dw sw vd vs M sz = some ps ∧ ((∃ o v, b.op = .read .weak (.feed o) v) ∧ (∀ l ∈ b.fp, ∃ p ∈ ps, ∃ g, p.1 = some g ∧ (env k d t).locate sw 1 g = some l) ∨
          ((∃ c b1 o v, b.op = .copy c ∧ un[c]? = some b1 ∧ b1.op = .read .weak (.feed o) v) ∨ b.op = .write .weak 0) ∧ ∀ l ∈ b.fp, ∃ p ∈ ps, (env k d t).locate dw 1 p.2 = some l)) ∨
        ∃ m x v, vm = some m ∧ (env k d t).mbar dw m = some b.fp ∧ b = Access.signal b.fp (.mb 0 x) v := by
  simp only [Instr.step] at hst
  obtain ⟨vd, hvd, hst⟩ := bind_iff.1 hst
  obtain ⟨vs, hvs, hst⟩ := bind_iff.1 hst
  obtain ⟨vm, hvm, hst⟩ := bind_iff.1 hst
  obtain ⟨_, -, hst⟩ := bind_iff.1 hst
  obtain ⟨_, -, hst⟩ := bind_iff.1 hst
  obtain ⟨_, -, hst⟩ := bind_iff.1 hst
  obtain ⟨lm, hlm, hst⟩ := bind_iff.1 hst
  obtain ⟨cm, hcm, hst⟩ := bind_iff.1 hst
  obtain rfl : none = cm := Option.some.inj hcm
  obtain ⟨_, -, hst⟩ := bind_iff.1 hst
  have hst := (Prod.mk.inj (Option.some.inj hst)).1
  obtain ⟨A, hA⟩ : ∃ A, A = if sw = .sp .global then vs else vd := ⟨_, rfl⟩
  rw [← hA] at hst hlm
  refine ⟨vd, vs, vm, hvd, hvs, hvm, ?_, ?_⟩
  · intro st hst' b hb
    rcases ite_cases hst with h1 | h1 <;> rw [← h1] at hst'
    · rw [List.mem_singleton] at hst'; subst hst'; obtain ⟨_, -, h2⟩ := List.mem_map.1 hb; cases h2
    · rcases List.mem_append.1 hst' with h2 | h2
      · rw [List.mem_singleton] at h2; subst h2; obtain ⟨_, -, h2⟩ := List.mem_map.1 hb; cases h2
      · rw [List.mem_singleton] at h2; subst h2; rw [List.mem_singleton] at hb; cases hb
  rw [← hA]
  clear hA
  obtain ⟨M, hM⟩ : ∃ M : Option Tmap, M = (if lm.isSome then (match told.unit 0 0 with | .num n => (env k d t).mapOf n | _ => none) else (env k d t).tmap A) := ⟨_, rfl⟩
  have hlm' : lm = none ∨ (∀ n, sz ≠ .bytes n) ∧ ∃ l, lm = some l ∧ (env k d t).bytes (.sp .global) 128 128 A = some l := by
    rcases ite_split hlm with ⟨h2, h1⟩ | ⟨-, h1⟩
    · rw [Bool.and_eq_true] at h2
      obtain ⟨ls, h3, h4⟩ := Option.map_eq_some_iff.1 h1
      exact .inr ⟨fun n e => (by subst e; cases h2.1), ls, h4.symm, h3⟩
    · cases h1; exact .inl rfl
  have feeds : ∀ b ∈ lm.toList.map fun l => (⟨l, .read .weak (.feed (.map A)) (told.unit 0 0)⟩ : Access Loc Nat .unit), (∃ o v, b.op = .read .weak (.feed o) v) ∧ (∀ n, sz ≠ .bytes n) ∧ (env k d t).bytes (.sp .global) 128 128 A = some b.fp := fun b hb => by
    obtain ⟨l, h1, rfl⟩ := List.mem_map.1 hb
    rcases hlm' with rfl | ⟨h2, l', rfl, h3⟩
    · cases h1
    · rw [Option.toList_some, List.mem_singleton] at h1; subst h1
      exact ⟨⟨_, _, rfl⟩, h2, h3⟩
  refine ⟨M, ?_, ?_⟩
  · rcases hlm' with rfl | ⟨h2, l, -, h3⟩
    · exact .inl hM
    · exact .inr ⟨h2, l, h3⟩
  have hu : ∃ X, r.unit = Option.getD X (((env k d t).dests dw none).map fun _ => lm.toList.map fun l => (⟨l, .read .weak (.feed (.map A)) (told.unit 0 0)⟩ : Access Loc Nat .unit)) ∧
      ∀ us, X = some us → ∀ un ∈ us, ∀ b ∈ un, b ∈ (lm.toList.map fun l => (⟨l, .read .weak (.feed (.map A)) (told.unit 0 0)⟩ : Access Loc Nat .unit)) ∨
        (∃ ps, (env k d t).copies s dw sw vd vs M sz = some ps ∧ ((∃ o v, b.op = .read .weak (.feed o) v) ∧ (∀ l ∈ b.fp, ∃ p ∈ ps, ∃ g, p.1 = some g ∧ (env k d t).locate sw 1 g = some l) ∨
          ((∃ c b1 o v, b.op = .copy c ∧ un[c]? = some b1 ∧ b1.op = .read .weak (.feed o) v) ∨ b.op = .write .weak 0) ∧ ∀ l ∈ b.fp, ∃ p ∈ ps, (env k d t).locate dw 1 p.2 = some l)) ∨
        ∃ m x v, vm = some m ∧ (env k d t).mbar dw m = some b.fp ∧ b = Access.signal b.fp (.mb 0 x) v := by
    refine ⟨_, (ite_unit hst).symm, fun us hus un hun b hb => ?_⟩
    obtain ⟨ps, hps, hus⟩ := bind_iff.1 hus
    have hps : (env k d t).copies s dw sw vd vs M sz = some ps := by rw [hM]; exact hps
    obtain ⟨ls, hls, hus⟩ := bind_iff.1 hus
    simp only [Env.dests, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil] at hus
    obtain ⟨u, hu, hus⟩ := bind_iff.1 hus
    obtain ⟨_, hn, hus⟩ := bind_iff.1 hus
    cases hn
    cases hus
    obtain rfl := List.mem_singleton.1 hun
    obtain ⟨ld, h7, hu⟩ := bind_iff.1 hu
    obtain ⟨lf, h8, hu⟩ := bind_iff.1 hu
    obtain ⟨sg, h9, hu⟩ := bind_iff.1 hu
    cases hu
    have loc : ∀ {ps' : List (Option Nat × Nat)} {ls : List Loc}, (∀ p ∈ ps', p ∈ ps) → (ps'.mapM fun p => (some p.2 >>= fun a => (env k d t).locate dw 1 a)) = some ls → ∀ l ∈ ls, ∃ p ∈ ps, (env k d t).locate dw 1 p.2 = some l := fun h0 h1 l h2 => by
      obtain ⟨p, h4, h3⟩ := mapM_mem h1 _ h2; exact ⟨p, h0 p h4, h3⟩
    simp only [List.mem_append] at hb
    rcases hb with ((hb | hb) | hb) | hb
    · exact .inl hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · refine .inr (.inl ⟨ps, hps, .inl ⟨⟨_, _, rfl⟩, fun l hl => ?_⟩⟩)
        obtain ⟨g, h1, h2⟩ := mapM_mem hls l hl
        obtain ⟨p, h3, h4⟩ := List.mem_filterMap.1 h1
        exact ⟨p, by have h3 := h3; simp at h3; exact h3.1, g, h4, h2⟩
      · exact .inr (.inl ⟨ps, hps, .inr ⟨.inl ⟨_, ⟨ls, .read .weak (.feed .src) (told.unit 0 1)⟩, _, _, rfl, by simp, rfl⟩, loc (fun p hp => by have hp := hp; simp at hp; exact hp.1) h7⟩⟩)
    · right; right
      cases vm with
      | none => cases h9; cases hb
      | some m =>
        simp only [Option.mapM_some, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false, Option.pure_def] at h9
        cases hq : (env k d t).mbar dw m with
        | none => rw [hq] at h9; cases h9
        | some l1 =>
          rw [hq] at h9; cases h9
          obtain rfl := List.mem_singleton.1 hb
          exact ⟨_, _, _, rfl, hq, rfl⟩
    · split at hb
      · cases hb
      · obtain rfl := List.mem_singleton.1 hb
        exact .inr (.inl ⟨ps, hps, .inr ⟨.inr rfl, loc (fun p hp => by have hp := hp; simp at hp; exact hp.1) h8⟩⟩)
  obtain ⟨X, hX, hw2⟩ := hu
  intro un h2 b h3
  rw [hX] at h2
  cases X with
  | some us => exact (hw2 us rfl un h2 b h3).imp_left (feeds b)
  | none =>
    simp only [Option.getD_none, List.mem_map] at h2
    obtain ⟨_, -, rfl⟩ := h2
    exact .inl (feeds _ h3)

section
variable {V : Win → Bool} {P : Loc → Prop} {μ : Nat} (hP : ∀ {w al n l}, V w = true → (env k d t).locate w al n = some l → P l)
include hP
/-- A commit touches the barrier that it names, in the pair's window. -/
theorem commit_lies (hc : V .cluster = true) {a : Src Nat} {m : Option (Src Nat)} {told : Told} {pick : Pick} (hst : Instr.step (env k d t) s told pick (.commit a m) = some (r, z)) : Lies (env k d t) s μ P r := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
  obtain ⟨_, -, _, -, _, -, us, hu, rfl, -⟩ := hst
  refine ⟨fun u hu' b hb l hl => ?_, fun st hst b he => ?_⟩
  · obtain ⟨⟨⟨dw, ad⟩, j⟩, hm, hj⟩ := mapM_mem hu u hu'
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hj
    obtain ⟨_, -, ls, hls, rfl⟩ := hj
    rw [List.mem_singleton] at hb; subst hb
    have : V dw = true := by
      have := List.fst_mem_of_mem_zipIdx hm
      unfold Env.dests at this
      split at this
      · rw [List.mem_singleton] at this; cases this; exact hc
      · obtain ⟨_, -, h⟩ := List.mem_map.1 this; rw [← (Prod.mk.inj h).1]; exact hc
    exact bytes_in hP this hls l hl
  · rw [List.mem_singleton] at hst; subst hst
    obtain ⟨_, -, he⟩ := List.mem_map.1 he; cases he
/-- A bulk copy touches what its two windows name, and a map in the device's memory. -/
theorem bulk_lies (hg : V (.sp .global) = true) {dw sw : Win} (hdw : V dw = true) (hsw : V sw = true) {dst src : Src Nat} {sz : Span Nat} {mb : Option (Src Nat)} {told : Told} {pick : Pick} (hst : Instr.step (env k d t) s told pick (.cpBulk dw sw dst src sz mb none false) = some (r, z)) : Lies (env k d t) s μ P r := by
  obtain ⟨_, _, vm, -, -, -, hown, M, hM, hu⟩ := bulk_units hst
  refine ⟨fun un hun b hb l hl => ?_, fun st hst b hb => (hown st hst b hb).elim⟩
  rcases hu un hun b hb with ⟨-, -, h1⟩ | ⟨ps, -, ⟨-, h1⟩ | ⟨-, h1⟩⟩ | ⟨m, x, v, -, h1, -⟩
  · exact bytes_in hP hg h1 l hl
  · obtain ⟨_, -, _, -, h2⟩ := h1 l hl; exact hP hsw h2
  · obtain ⟨_, -, h2⟩ := h1 l hl; exact hP hdw h2
  · exact bytes_in hP hdw h1 l hl
end

/-- **Where a step's accesses lie**, but for the lines at words of their own. -/
theorem lies {P : Loc → Prop} (hP : Shut g' k d t P) (h : Setup k d C) (hb : ∀ g i, line s.pc = (g, i) → words i = false ∧ wins g' i = true) (hv : Valid (env k d t) s r z) : Lies (env k d t) s ((line s.pc).2.maskAt (env k d t) s) P r := by
  obtain ⟨g, i, hl⟩ : ∃ g i, line s.pc = (g, i) := ⟨_, _, rfl⟩
  have hnb := hb g i hl
  rw [hl]
  by_cases hcm : ∃ a m, i = .commit a m
  · obtain ⟨a, m, rfl⟩ := hcm
    rcases step_of_valid h hl hv with rfl | ⟨told, pick, hst⟩
    · exact ⟨by simp, by simp⟩
    · exact commit_lies hP.loc hP.clu hst
  by_cases hbk : ∃ dw sw dst src sz mb cm g, i = .cpBulk dw sw dst src sz mb cm g
  · obtain ⟨dw, sw, dst, src, sz, mb, cm, gg, rfl⟩ := hbk
    have hw : winG g' dw = true ∧ winG g' sw = true ∧ cm = none ∧ gg = false ∧ g' = true := by
      have hw := hnb.2
      cases cm with
      | some _ => cases hw
      | none => cases gg with
        | true => cases hw
        | false =>
          have hw : (g' && decide (dw = .cluster ∧ sw = .sp .global ∨ dw = .sp .global ∧ sw = .sp .shared)) = true := hw
          rw [Bool.and_eq_true] at hw
          obtain rfl := hw.1
          rcases of_decide_eq_true hw.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hdw, hsw, rfl, rfl, rfl⟩ := hw
    rcases step_of_valid h hl hv with rfl | ⟨told, pick, hst⟩
    · exact ⟨by simp, by simp⟩
    · exact bulk_lies hP.loc rfl hdw hsw hst
  exact (footprint hP.toShut h hl (fun _ => hP.alloc) (fun _ => hP.hand) (b := fun _ => .hand (ld t.1)) (m := fun _ => .hand (ld t.1)) (a := none) (w := none) (fun _ => hP.hand) (fun _ => hP.hand) nofun nofun
    (fun hp _ _ => step_bare hp hnb.1 hnb.2 (fun a m e => hcm ⟨a, m, e⟩) fun _ _ _ _ _ _ _ _ e => hbk ⟨_, _, _, _, _, _, _, _, e⟩) hv).lies
end Lachesis.MegaMoe.Lie
#print axioms Lachesis.MegaMoe.Lie.lies
