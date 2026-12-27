import Kernels.SparseAttention.ShieldAccess

/-! # The only possible output writers are the six stores

As in SparseScores.Foot, cut the global window for every instruction whose step
does not use it. The source reads of loads and copies are handled
separately. This applies even before the prologue has been verified. -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {ev : Env Reg Loc} {s z : State}
  {i : Instr Reg} {r : Rec}

structure Internal (r : Rec) : Prop where
  own : ∀ st ∈ r.own, ∀ b : Access Loc Empty .thread, .acc b ∈ st → b.op.writes = true →
    ∀ l ∈ b.fp, ¬l.ByteAt none
  unit : ∀ u ∈ r.unit, ∀ b ∈ u, b.op.writes = true → ∀ l ∈ b.fp, ¬l.ByteAt none

theorem Internal.nil : Internal ⟨[], []⟩ := ⟨by simp,by simp⟩
theorem Internal.fail (h : Internal r) : Internal r.fail := by
  refine ⟨fun st hst b hb => ?_,h.unit⟩
  rcases List.mem_append.1 (show st ∈ r.own ++ [[.fail]] from hst) with hs | hs
  · exact h.own st hs b hb
  · obtain rfl := List.mem_singleton.1 hs
    simp at hb

private theorem fixed_ne {l : Loc} (h : ∀ v b, l ≠ .byte v none b) (h' : ∀ i b, l ≠ .heap i b) :
    ¬l.ByteAt none := by
  cases l <;> simp
  · intro he; cases he; exact h _ _ rfl
  · exact h' _ _ rfl

/-- The windows of the text's own writes, but for the stores to global memory. -/
def low : Win → Bool | .sp .shared | .cluster | .sp .tmem => true | _ => false
theorem locate_low (h : Setup k d) {w : Win} {al n : Nat} {l : Loc} (hw : low w = true) (hl : (env k d t).locate w al n = some l) : ¬l.ByteAt none := by
  have sh {c u n} (hl : (d.vars k.dyn).locate c u .shared al n = some l) : ¬l.ByteAt none := by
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
theorem bytes_low (h : Setup k d) {w : Win} {al m n : Nat} {ls : List Loc} (hw : low w = true) (hl : (env k d t).bytes w al m n = some ls) : ∀ l ∈ ls, ¬l.ByteAt none := fun l hm => by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨_, -, hl⟩ := hl
  obtain ⟨_, -, hl⟩ := mapM_mem hl l hm
  exact locate_low h hw hl

/-- The thread's environment without global memory. -/
def cut (env : Env Reg Loc) : Env Reg Loc := { env with locate := fun w al n => match w with | .sp .shared | .cluster | .sp .tmem | .sp .param => env.locate w al n | _ => none }

/-- The lines whose steps ask nothing of it. -/
def localOnly : Instr Reg → Bool
  | .ld .weak (.sp .param) .. | .ld .weak (.sp .shared) .. | .st .weak (.sp .shared) .. | .mbInit .. | .arrive _ (.sp .shared) .. | .bar .. | .barWarp .. | .tcLd .. | .tcWait .. | .elect .. | .shfl .. | .fence .. | .waitLoop ..
  | .tcSt .. | .clcQuery .. | .vote .. | .relinquish | .cpArrive .. | .mbTx _ _ .cluster .. | .tryCancel _ _ false
  | .policy .. | .mapa .. | .groupCommit .. | .asyncWait .. | .exit | .trap | .alu .. | .approx .. | .unpack .. | .bra .. | .setmaxnreg | .alloc .. | .dealloc .. => true
  | _ => false

set_option maxHeartbeats 1000000 in
theorem step_cut (hi : localOnly i = true) {told : Told} {pick : Pick} : Instr.step (cut ev) s told pick i = Instr.step ev s told pick i := by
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
  case mbTx _ _ w _ _ => cases w <;> first | (cases hi; done) | rfl
  case tryCancel _ _ b => cases b <;> first | (cases hi; done) | rfl
  all_goals first | (cases hi; done) | rfl

theorem low_of_fp {P : Bool → Loc → Prop} {μ : Nat} (hP : ∀ l, P true l → ¬l.ByteAt none) (hm : ∀ μ m, ¬(ev.meet μ m).ByteAt none) (hf : Warp.Fp P ev s μ r) : Internal r := by
  obtain ⟨h1, pre, sync, post, h2, h3, h4, h5⟩ := hf
  have bes {sy la : Bool} {a : Access Loc Empty .thread} (hb : Warp.Beside P ev s μ sy la (.acc a)) (hw : a.op.writes = true) : ∀ l ∈ a.fp, ¬l.ByteAt none := fun l hl => by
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


def kind : Instr Reg → Bool
  | .ldNc .. | .cpAsync .. | .commit .. | .prefetchMap .. | .mma .. | .tcCp .. => true
  | .cpBulk dw .. => low dw
  | i => localOnly i

def stores : List Nat := [1170,1176,1553,1744,1935,2127]

noncomputable def globalTest (a : Nat) : Bool := (List.range 1000).all fun j =>
  let p := a+j
  !Nat.blt p 3212 || stores.any (Nat.beq p) ||
    (kind (line p).2 && !Warp.writesParam (line p).2)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem g0 : globalTest 0 = true := by decide +kernel
private theorem g1 : globalTest 1000 = true := by decide +kernel
private theorem g2 : globalTest 2000 = true := by decide +kernel
private theorem g3 : globalTest 3000 = true := by decide +kernel

private theorem kinds {p : Nat} (hp : p < 3212) (hs : p ∉ stores) :
    kind (line p).2 = true ∧ Warp.writesParam (line p).2 = false := by
  have key (a : Nat) (h : globalTest a = true) (h1 : a ≤ p) (h2 : p < a+1000) :
      kind (line p).2 = true ∧ Warp.writesParam (line p).2 = false := by
    have := List.all_eq_true.1 h (p-a) (List.mem_range.2 (by omega))
    rw [show a+(p-a) = p by omega] at this
    simp only [Bool.or_eq_true, Bool.not_eq_true',Bool.and_eq_true] at this
    apply this.resolve_left
    rintro (he|he)
    · rw [show p.blt 3212 = true from Nat.blt_eq.mpr hp] at he; contradiction
    obtain ⟨a,ha,he⟩ := List.any_eq_true.1 he
    exact hs ((Nat.eq_of_beq_eq_true he).symm ▸ ha)
  rcases show p < 1000 ∨ (1000 ≤ p ∧ p < 2000) ∨ (2000 ≤ p ∧ p < 3000) ∨
      3000 ≤ p by omega with h | h | h | h
  exacts [key _ g0 (by omega) h,key _ g1 h.1 h.2,key _ g2 h.1 h.2,key _ g3 h (by omega)]

theorem placed_low (h : Setup k d) (hi : Warp.writesParam i = false) {l : Loc} (hl : Warp.Placed (cut (env k d t)) i true l) : ¬l.ByteAt none := by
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

theorem tmem_cell (h : Setup k d) {al n : Nat} {l : Loc} (hl : (env k d t).locate (.sp .tmem) al n = some l) : ¬l.ByteAt none := locate_low h rfl hl


set_option maxHeartbeats 1000000 in
theorem internal_step (h : Setup k d) (hk : kind i = true) (hp : Warp.writesParam i = false)
    {told : Told} {pick : Pick} (hs : Instr.step (env k d t) s told pick i = some (r,z)) :
    Internal r := by
  by_cases he : localOnly i = true
  · rw [← step_cut he] at hs
    exact low_of_fp (ev := cut (env k d t)) (fun l hl => placed_low h hp hl) (fun μ m => by change ¬(Loc.meet _ _ _ _).ByteAt none; simp) (Warp.instr_fp (show (cut (env k d t)).pair = none from no_pair h) hs)
  cases i <;> first | (exact absurd rfl he) | (cases hk; done) | (exact absurd hk he) | skip
  case ldNc n ds a =>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_, -, ls, -, hs⟩ := hs
    cases hs
    refine ⟨fun st hst b hb hw => ?_, by simp⟩
    obtain rfl := List.mem_singleton.1 hst
    obtain ⟨_, -, hb⟩ := List.mem_map.1 hb
    cases hb; cases hw

  case cpAsync dst src width n =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at hs
    obtain ⟨_,_,_,_,_,_,ld,hld,_,_,hs⟩ := hs
    have hd := bytes_low h (w := .sp .shared) rfl hld
    split at hs
    all_goals
      simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,exists_eq_left'] at hs
      first | obtain ⟨rfl,_⟩ := hs | obtain ⟨_,_,rfl,_⟩ := hs
      refine ⟨by simp,fun us hu b hb hw l hl => ?_⟩
      obtain rfl := List.mem_singleton.mp hu
      rcases List.mem_append.mp hb with hb | hb
      · first
        | (simp at hb; done)
        | (simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
           rcases hb with rfl|rfl
           · cases hw
           · exact hd _ (List.mem_of_mem_take hl))
      · split at hb
        · simp at hb; subst hb; exact hd _ (List.mem_of_mem_drop hl)
        · cases hb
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
    change low dw = true at hk
    refine ⟨fun st hst b hb hw => ?_, fun u hu b hb hw l hl => ?_⟩
    · obtain ⟨⟨rest, ho', hr⟩, -⟩ := cpBulk_own hs
      rw [ho'] at hst
      rcases List.mem_cons.1 hst with rfl | hst
      · simp at hb
      · rw [hr st hst] at hb; simp at hb
    · obtain ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨w, _, _, -, hw', hd⟩ := bulk_access hs hu hb
      · cases hw
      · cases hw
      · have hlo : low w = true := by
          rcases Warp.dests_win _ hw' with he | he <;> change w = _ at he
          · rw [he]; exact hk
          · rw [he]; rfl
        rcases hd with ⟨_, _, _, _, -, rfl, hm⟩ | ⟨hd, -⟩
        · exact bytes_low h hlo hm l hl
        · obtain ⟨_, _, -, hn⟩ := hd l hl; exact locate_low h hlo hn

theorem internal (h : Setup k d) (hn : Next (env k d t) s r z) (hp : s.pc ∉ stores) :
    Internal r := by
  have valid {s' z' : State} {r : Rec} (he : s'.pc = s.pc)
      (hv : Valid (env k d t) s' r z') : Internal r := by
    obtain ⟨g,i,hc,_⟩ := Warp.stepFacts hv
    obtain ⟨hi,hl⟩ := line_at h hc
    rw [he] at hi hl
    have hk := kinds hi hp
    rw [hl] at hk
    unfold Valid at hv
    rw [hc] at hv
    rcases post_of_step hv with ⟨_,_,_,hv⟩ | ⟨_,rfl,rfl⟩
    · exact internal_step h hk.1 hk.2 hv
    · exact .nil
  rcases hn with hn | hn
  · exact valid rfl hn
  cases hn with
  | error => exact Internal.nil.fail
  | @unset _ _ r b full _ _ _ _ does _ =>
    exact (valid (s' := {s with regs := full}) (z' := b) rfl does).fail

end Lachesis.SparseAttention.Shield
#print axioms Lachesis.SparseAttention.Shield.internal
