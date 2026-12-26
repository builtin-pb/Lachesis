import Kernels.MegaMoeEightGpus.Params
import Kernels.MegaMoeEightGpus.Tm

/-! # Where the lines that `taps` does not list write shared memory -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k}

theorem ite_split {α : Type} {p : Prop} [Decidable p] {a b r : α} (h : (if p then a else b) = r) : (p ∧ a = r) ∨ (¬p ∧ b = r) := by
  by_cases hp : p
  · exact .inl ⟨hp, by rwa [ite_eq_left hp] at h⟩
  · exact .inr ⟨hp, by rwa [ite_eq_right hp] at h⟩

/-- No byte of the shared array. -/
def NS (k : Job) (l : Loc) : Prop := ∀ c o, l ≠ sm k c o

theorem ns_far : (∀ (t : Thread k) (μ m : Nat), NS k ((env k t).meet μ m)) ∧ (∀ c, NS k (k.own (.alloc c 2))) ∧ (∀ c, NS k (k.own (.hand c))) := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> intro c o h <;> rw [sm_def] at h <;> first | (rw [env_meet] at h; cases h; done) | cases h
theorem global_ns (h : Setup k C) {al v : Nat} {l : Loc} (hl : (env k t).locate (.sp .global) al v = some l) : NS k l := fun c o e => h.global_ne t (e ▸ hl)
theorem tmem_ns (_ : Setup k C) {al v : Nat} {l : Loc} (hl : (env k t).locate (.sp .tmem) al v = some l) : NS k l := by
  intro c o e
  rw [sm_def] at e; subst e
  rw [env_at] at hl
  obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.1 hl
  change (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 (.sp .tmem) al v = _ at hl
  simp only [Vars.locateIn] at hl
  split at hl <;> cases hl
  cases e

/-- The surroundings without shared memory, where a thread names no byte of the shared array. -/
abbrev blindS {R L : Type} (ev : Env R L) : Env R L := { ev with locate := fun w al n => if w = .sp .tmem ∨ w = .sp .global then ev.locate w al n else none }
theorem blindS_within (h : Setup k C) (t : Thread k) : Within (blindS (env k t)) (NS k) where
  locate {w al n l} hl := by
    dsimp only at hl
    split at hl
    · rename_i hw
      rcases hw with rfl | rfl
      · exact tmem_ns h hl
      · exact global_ns h hl
    · cases hl
  multi f hf _ _ _ h := by obtain ⟨_, _, rfl⟩ := (env_multi t).1 f hf h; intro _ _ e; rw [sm_def] at e; cases e
  bar b := by intro _ _ e; have : (env k t).bar b = _ := e; rw [env_bar, sm_def] at this; cases this
  round b := by intro _ _ e; have : (env k t).round b = _ := e; rw [env_round, sm_def] at this; cases this
  meet m n := ns_far.1 t m n
  alloc l h := by
    have h : (env k t).alloc = _ := h
    rw [Setup.alloc_eq ‹Setup k C› t] at h; cases h; exact ns_far.2.1 _
  wg l h := by intro _ _ e; have h : (env k t).wg = _ := h; rw [env_wg] at h; cases h; rw [sm_def] at e; cases e
  hand p h := by
    have h : (env k t).pair = some p := h
    rw [env_pair] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : (if k.g.d.paired then some (pairOf k.ℓ.clusters t.1) else none) = some p := hp
    split at this <;> cases this
    exact ns_far.2.2 _
  peer p h l l' hl := by
    have h : (env k t).pair = some p := h
    rw [env_pair] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : (if k.g.d.paired then some (pairOf k.ℓ.clusters t.1) else none) = some p := hp
    split at this <;> cases this
    intro c o e
    rw [sm_def] at e; subst e
    dsimp only at hl
    split at hl
    · obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 hl
      cases e
      cases hl : l.2 <;> rw [hl] at hq <;> simp [pairOf] at hq
    · cases hl
theorem side_ns (h : Setup k C) {ss : List (Lachesis.Side Loc)} (hs : (env k t).sides = some ss) {c : Lachesis.Side Loc} (hc : c ∈ ss) {l l' : Loc} (hl : c.tm l = some l') (hn : NS k l) : NS k l' :=
  sides_nm (ev := blindS (env k t)) (blindS_within h t) hs c hc l l' hl hn

/-- Lines that name nothing in shared memory. -/
def farS : Instr Nat → Bool
  | .dealloc .. | .tcLd _ false .. | .prefetchMap .. | .alu .. | .approx .. | .unpack .. | .policy .. | .bra .. | .fence .. | .bar .. | .cluArrive .. | .cluWait | .barWarp .. | .shfl .. | .vote .. | .redux .. | .elect .. | .mapa .. | .groupCommit .. | .asyncWait .. | .tcWait .. | .setmaxnreg | .exit | .trap => true
  | _ => false
theorem blindS_step {ev : Env Nat Loc} {s : State} {i : Instr Nat} (h : farS i = true) {told : Told} {pick : Pick} : i.step (blindS ev) s told pick = i.step ev s told pick := by
  cases i <;> first | (cases h; done) | rfl
theorem farS_foot (h : Setup k C) {z : State} (hv : Valid (env k t) s r z) (hf : ∀ g i, (env k t).code[s.pc]? = some (g, i) → farS i = true) : AllIn (NS k) r := by
  refine foot (ev := blindS (env k t)) (s := s) (z := z) (blindS_within h t) ?_
  generalize env k t = ev at hv hf
  unfold Valid at hv ⊢
  split at hv
  · rename_i g i hc
    obtain ⟨told, pick, hv⟩ := hv
    rw [show (blindS ev).code[s.pc]? = some (g, i) from hc]
    refine ⟨told, pick, ?_⟩
    have hg : g.eval (blindS ev) s = g.eval ev s := rfl
    unfold step at hv ⊢
    rw [hg, blindS_step (hf g i hc)]
    exact hv
  · cases hv

theorem special_plain : ((List.range len).all fun p => !special (line p).2 || (line p).1.isNone) = true := by decide +kernel
/-- The lines that `taps` does not list. -/
def kindS : Instr Nat → Bool | .st _ .generic .. | .ld .. | .cpBulk .. | .commit .. | .mma .. | .tcCp .. | .stmatrix .. | .alloc .. => true | i => farS i
theorem special_kinds : ((List.range len).all fun p => !special (line p).2 || kindS (line p).2) = true := by decide +kernel

/-- **Where a special line writes the shared array**: a generic store its bytes, should its address lie in the shared window, a bulk copy its room or its barrier, a commit its barriers, a transposed store at the lanes' offers, the allocation its address. -/
theorem sm_special (h : Setup k C) (N : Nx (env k t) ρ s r s') (hv : Valid (env k t) s r s') {g : Guard Nat} {i : Instr Nat} (hl : line s.pc = (g, i)) (hk : special i = true) {fp : List Loc} (hh : Holds r fp true) {c o : Nat} (hm : sm k c o ∈ fp) : g = none ∧
    match i with
    | .cpBulk dw sw dst src sz mb _ _ => ∃ vd vs, s.val (env k t) dst = some vd ∧ s.val (env k t) src = some vs ∧
        ((∃ M ps, (env k t).copies s dw sw vd vs M sz = some ps ∧ (M = (env k t).tmap (if sw = .sp .global then vs else vd) ∨ (env k t).tmap (if sw = .sp .global then vs else vd) = none ∧ ∃ l, (env k t).bytes (.sp .global) 128 128 (if sw = .sp .global then vs else vd) = some l) ∧ ∃ p ∈ ps, (env k t).locate dw 1 p.2 = some (sm k c o)) ∨
          ∃ q v j, mb = some q ∧ s.val (env k t) q = some v ∧ j < 8 ∧ (env k t).locate dw 1 (v + j) = some (sm k c o))
    | .st _ sp n a xs => sp = .generic ∧ ∃ v j, s.val (env k t) a = some v ∧ j < n * xs.length ∧ (env k t).locate .generic 1 (v + j) = some (sm k c o)
    | .commit a m => ∃ q vm v p j, m = some q ∧ s.val (env k t) q = some vm ∧ s.val (env k t) a = some v ∧ vm.testBit p = true ∧ j < 8 ∧ ∃ v', (env k t).mapa v p = some v' ∧ (env k t).locate .cluster 1 (v' + j) = some (sm k c o)
    | .stmatrix n tr a xs => ∃ (told : Told) (mm q : Nat) (hq : q < 32) (f : Offer) (off : Nat), (∃ v pick rest so ok, s.val (env k t) a = some v ∧ meetStep (env k t) s (.stmatrix n tr a xs) v false told pick rest so ok = some (r, s')) ∧
        mm < xs.length ∧ (∃ x < 4 / n, matrixCoord (env k t).lane n tr mm x = (q, off)) ∧ told.ins ⟨q, hq⟩ = some f ∧ f.site = s.pc ∧ ∃ j < n, (env k t).locate (.sp .shared) 1 (f.arg + off + j) = some (sm k c o)
    | .alloc a _ => ∃ v j, s.val (env k t) a = some v ∧ j < 4 ∧ (env k t).locate (.sp .shared) 1 (v + j) = some (sm k c o)
    | _ => False := by
  have h0 := List.all_eq_true.1 special_plain s.pc (List.mem_range.2 N.lt)
  have hw := List.all_eq_true.1 wr_forms s.pc (List.mem_range.2 N.lt)
  have hkk := List.all_eq_true.1 special_kinds s.pc (List.mem_range.2 N.lt)
  rw [hl] at h0 hw hkk
  simp only [hk, Bool.not_true, Bool.false_or, Option.isNone_iff_eq_none] at h0 hkk
  subst h0
  refine ⟨rfl, ?_⟩
  by_cases hfa : farS i = true
  · exfalso
    obtain ⟨h1, h2⟩ := farS_foot h hv fun g' i' hc => by rw [N.fetch, hl] at hc; cases hc; exact hfa
    rcases hh with ⟨st, h3, b, h4, rfl, -⟩ | ⟨u, h3, b, h4, rfl, -⟩
    · exact h2 st h3 b h4 _ hm _ _ rfl
    · exact h1 u h3 b h4 _ hm _ _ rfl
  have mt : ∀ {i' : Instr Nat} {x ord told pick rest so ok}, meetStep (env k t) s i' x ord told pick rest so ok = some (r, s') → ∃ st ∈ rest, ∃ b : Access Loc Empty .thread, Ev.acc b ∈ st ∧ sm k c o ∈ b.fp := fun h1 => by
    rcases meet_acc h1 hh with h3 | ⟨st, h3, b, h4, h5, -⟩
    · rw [h3] at hm; exact absurd (List.mem_singleton.1 hm).symm (ns_far.1 _ _ _ _ _)
    · exact ⟨st, h3, b, h4, h5 ▸ hm⟩
  have tms : ∀ {ss : List (Lachesis.Side Loc)} (_ : (env k t).sides = some ss) {c' : Lachesis.Side Loc} (_ : c' ∈ ss) {ts : List Nat} {ls ls' : List Loc}, ts.mapM ((env k t).locate (.sp .tmem) 1) = some ls → ls.mapM c'.tm = some ls' → ∀ l ∈ ls', NS k l := fun {_} hs {_} hc {_ _ _} h1 h2 l hl' => by
    obtain ⟨l0, h3, he⟩ := mapM_mem h2 l hl'
    obtain ⟨_, -, h4⟩ := mapM_mem h1 l0 h3
    exact side_ns h hs hc he (tmem_ns h h4)
  cases i with
  | st sem sp n a xs =>
    obtain rfl : sp = .generic := by rcases sp with _ | sp | _ <;> [rfl; (cases sp <;> first | (cases hk; done) | (cases hkk; done)); cases hk]
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨v, h0, ls, h1, ys, -, rfl, -⟩ := h1
    rcases hh with ⟨st, h2, b, h3, rfl, -⟩ | ⟨_, h2, -⟩
    · rw [List.mem_singleton.1 h2] at h3
      obtain ⟨⟨l1, j⟩, h5, h6⟩ := List.mem_map.1 h3
      injection h6 with h6; subst h6
      obtain ⟨j, h7, h8⟩ := mem_elems h1 (List.of_mem_zip h5).1 hm
      exact ⟨rfl, v, j, h0, h7, h8⟩
    · cases h2
  | ld sem sp n ds a =>
    exfalso
    obtain ⟨v, ls, u, pk, -, -, rfl, -⟩ := N.rec_ld hl hv
    rcases hh with ⟨st, h2, b, h3, rfl, hw3⟩ | ⟨_, h2, -⟩
    · rw [List.mem_singleton.1 h2] at h3
      obtain ⟨_, -, h6⟩ := List.mem_map.1 h3
      injection h6 with h6; subst h6
      have := hw3.2 rfl; cases this
    · cases h2
  | cpBulk dw sw dst src sz mb cm g =>
    cases cm with
    | some _ => cases hw
    | none =>
    cases g with
    | true => cases hw
    | false =>
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨vd, hvd, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨vs, hvs, h1⟩ := h1
    refine ⟨vd, vs, hvd, hvs, ?_⟩
    replace h1 := bind_iff.1 h1
    obtain ⟨vm, hvm, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨lm, hlm, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨cm, hcm, h1⟩ := h1
    obtain rfl : none = cm := Option.some.inj hcm
    clear hcm
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    have h1 := (Prod.mk.inj (Option.some.inj h1)).1
    obtain ⟨A, hA⟩ : ∃ A, A = if sw = .sp .global then vs else vd := ⟨_, rfl⟩
    rw [← hA] at h1 hlm ⊢
    clear hA
    obtain ⟨M, hM⟩ : ∃ M : Option Tmap, M = (if lm.isSome then (match told.unit 0 0 with | .num n => (env k t).mapOf n | _ => none) else (env k t).tmap A) := ⟨_, rfl⟩
    have hM' : M = (env k t).tmap A ∨ (env k t).tmap A = none ∧ ∃ l, (env k t).bytes (.sp .global) 128 128 A = some l := by
      rcases ite_split hlm with ⟨h2, hlm⟩ | ⟨-, hlm⟩
      · rw [Bool.and_eq_true] at h2
        refine .inr ⟨by simpa using h2.2, ?_⟩
        cases h3 : (env k t).bytes (.sp .global) 128 128 A with
        | none => rw [h3] at hlm; cases hlm
        | some l => exact ⟨l, rfl⟩
      · cases hlm; exact .inl hM
    have h1u := ite_unit h1
    have h1 := ite_cases h1
    have hu : ∃ X, r.unit = Option.getD X (((env k t).dests dw none).map fun _ => lm.toList.map fun l => (⟨l, .read .weak (.feed (.map A)) (told.unit 0 0)⟩ : Access Loc Nat .unit)) ∧
        ∀ us, X = some us → ∀ un ∈ us, ∀ b ∈ un, b.op.writes = true → sm k c o ∈ b.fp → ((∃ ps, (env k t).copies s dw sw vd vs M sz = some ps ∧ ∃ p ∈ ps, (env k t).locate dw 1 p.2 = some (sm k c o)) ∨
          ∃ q v j, mb = some q ∧ s.val (env k t) q = some v ∧ j < 8 ∧ (env k t).locate dw 1 (v + j) = some (sm k c o)) := by
      refine ⟨_, h1u.symm, fun us hus un hun b hb hbw hl => ?_⟩
      replace hus := bind_iff.1 hus
      obtain ⟨ps, hps, hus⟩ := hus
      have hps : (env k t).copies s dw sw vd vs M sz = some ps := by rw [hM]; exact hps
      replace hus := bind_iff.1 hus
      obtain ⟨ls, -, hus⟩ := hus
      simp only [Env.dests, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil] at hus
      replace hus := bind_iff.1 hus
      obtain ⟨u, hu, hus⟩ := hus
      replace hus := bind_iff.1 hus
      obtain ⟨_, hn, hus⟩ := hus
      cases hn
      cases hus
      obtain rfl := List.mem_singleton.1 hun
      replace hu := bind_iff.1 hu
      obtain ⟨ld, h7, hu⟩ := hu
      replace hu := bind_iff.1 hu
      obtain ⟨lf, h8, hu⟩ := hu
      replace hu := bind_iff.1 hu
      obtain ⟨sg, h9, hu⟩ := hu
      cases hu
      have loc : ∀ {ps' : List (Option Nat × Nat)} {ls : List Loc}, (∀ p ∈ ps', p ∈ ps) → (ps'.mapM fun p => (some p.2 >>= fun a => (env k t).locate dw 1 a)) = some ls → sm k c o ∈ ls → ∃ ps, (env k t).copies s dw sw vd vs M sz = some ps ∧ ∃ p ∈ ps, (env k t).locate dw 1 p.2 = some (sm k c o) := fun h0 h1 h2 => by
        obtain ⟨p, h4, h3⟩ := mapM_mem h1 _ h2; exact ⟨ps, hps, p, h0 p h4, h3⟩
      simp only [List.mem_append] at hb
      rcases hb with ((hb | hb) | hb) | hb
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb; cases hbw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · cases hbw
        · exact .inl (loc (fun p hp => by have hp := hp; simp at hp; exact hp.1) h7 hl)
      · right
        cases mb with
        | none => cases hvm; cases h9; cases hb
        | some mq =>
          simp only [Option.mapM_some, Option.bind_eq_bind, Option.map_eq_map, Option.map_eq_some_iff] at hvm
          obtain ⟨m, hm1, rfl⟩ := hvm
          simp only [Option.mapM_some, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false, Option.pure_def] at h9
          cases hq : (env k t).mbar dw m with
          | none => rw [hq] at h9; cases h9
          | some l1 =>
            rw [hq] at h9; cases h9
            obtain rfl := List.mem_singleton.1 hb
            obtain ⟨j, h3, h4⟩ := mem_bytes hq hl
            exact ⟨_, m, j, rfl, hm1, h3, h4⟩
      · split at hb
        · cases hb
        · obtain rfl := List.mem_singleton.1 hb; exact .inl (loc (fun p hp => by have hp := hp; simp at hp; exact hp.1) h8 hl)
    obtain ⟨X, hX, hw2⟩ := hu
    have feeds : ∀ b ∈ lm.toList.map fun l => (⟨l, .read .weak (.feed (.map A)) (told.unit 0 0)⟩ : Access Loc Nat .unit), b.op.writes = false := fun b hb => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb; rfl
    rcases hh with ⟨st, h2, b, h3, rfl, -⟩ | ⟨un, h2, b, h3, rfl, hw3⟩
    · exfalso
      have : r.own = [r.own.headD []] ∨ r.own = [r.own.headD [], [.fail]] := by rcases h1 with h1 | h1 <;> rw [← h1] <;> simp [StepOut.fail]
      have hq : ∀ x ∈ r.own.headD [], ∃ c, x = .issue c := by
        rcases h1 with h1 | h1 <;> rw [← h1] <;> (simp only [StepOut.fail, List.headD_cons, List.cons_append]; intro x hx; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact ⟨_, rfl⟩)
      rcases this with h4 | h4 <;> rw [h4] at h2 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      · subst h2; obtain ⟨c, hc⟩ := hq _ h3; cases hc
      · rcases h2 with rfl | rfl
        · obtain ⟨c, hc⟩ := hq _ h3; cases hc
        · simp at h3
    · have hbw : b.op.writes = true := hw3.2 rfl
      rw [hX] at h2
      cases X with
      | some us =>
        rcases hw2 us rfl un h2 b h3 hbw hm with ⟨ps, h4, h5⟩ | h4
        · exact .inl ⟨M, ps, h4, hM', h5⟩
        · exact .inr h4
      | none =>
        simp only [Option.getD_none, List.mem_map] at h2
        obtain ⟨_, -, rfl⟩ := h2
        rw [feeds _ h3] at hbw; cases hbw
  | commit a m =>
    cases m with
    | none => cases hw
    | some m =>
    obtain ⟨v, vm, us, h01, h02, h1, h2⟩ := N.rec_commit hl hv
    rcases hh with ⟨st, h3, b, h4, rfl, -⟩ | ⟨un, h3, b, h4, rfl, -⟩
    · rw [h2] at h3; rw [List.mem_singleton.1 h3] at h4
      obtain ⟨_, -, h5⟩ := List.mem_map.1 h4; cases h5
    · obtain ⟨⟨⟨dw, ad⟩, u⟩, h5, h6⟩ := mapM_mem h1 _ h3
      obtain ⟨p, hp, hd⟩ : ∃ p, vm.testBit p = true ∧ (dw, ad) = (Win.cluster, fun n => do guard ((env k t).locate .cluster 1 n).isSome; (env k t).mapa n p) := by
        have := List.fst_mem_of_mem_zipIdx h5
        simp only [Env.dests, List.mem_map, List.mem_filter] at this
        obtain ⟨p, ⟨-, hp⟩, h⟩ := this; exact ⟨p, hp, h.symm⟩
      cases hd
      replace h6 := bind_iff.1 h6
      obtain ⟨a1, ha1, h6⟩ := h6
      replace ha1 := bind_iff.1 ha1
      obtain ⟨_, -, ha1⟩ := ha1
      replace h6 := bind_iff.1 h6
      obtain ⟨l1, h7, h6⟩ := h6
      cases h6
      rw [List.mem_singleton.1 h4] at hm
      obtain ⟨j, h8, h9⟩ := mem_bytes h7 hm
      exact ⟨m, vm, v, p, j, rfl, h02, h01, hp, h8, a1, ha1, h9⟩
  | mma kd a o1 a1 aT b i ms sc en =>
    obtain ⟨x, ss, rs, ds, v, u, -, h2, h3, rfl⟩ := N.rec_mma hl hv
    rcases hh with ⟨st, h4, b, h5, rfl, -⟩ | ⟨un, h4, b, h5, rfl, hw3⟩
    · rw [List.mem_singleton.1 h4] at h5
      obtain ⟨_, -, h6⟩ := List.mem_map.1 h5; cases h6
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h4
      rw [List.mem_range] at hj
      obtain ⟨-, c', h6, h7⟩ := h3 j hj
      have hbw := hw3.2 rfl
      rcases List.mem_append.1 h5 with h5 | h5
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h5; cases hbw
      · split at h5
        · cases h5
        · obtain rfl := List.mem_singleton.1 h5
          obtain ⟨⟨r1, n1⟩, -, h8⟩ := mapM_mem h7 _ hm
          replace h8 := bind_iff.1 h8
          obtain ⟨l1, h9, h8⟩ := h8
          exact side_ns h h2 (List.mem_of_getElem? h6) h8 (tmem_ns h h9) _ _ rfl
  | tcCp sh a o1 q =>
    obtain ⟨v, w, dc, ss, -, -, -, h2, h3, -, h4⟩ := N.rec_cp hl hv
    rcases hh with ⟨st, h5, b, h6, rfl, -⟩ | ⟨un, h5, b, h6, rfl, hw3⟩
    · rw [h3] at h5; rw [List.mem_singleton.1 h5] at h6
      obtain ⟨_, -, h6⟩ := List.mem_map.1 h6; cases h6
    · obtain ⟨c', hc, q, -, ls, cs, u, rfl, -, xs, h7, h8⟩ := h4 un h5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
      rcases h6 with rfl | rfl
      · have := hw3.2 rfl; cases this
      · exact tms h2 hc h7 h8 _ hm _ _ rfl
  | stmatrix n tr a xs =>
    obtain ⟨v, ws, told, pick, rest, so, h0, h1, h2⟩ := N.rec_stm hl hv
    obtain ⟨st, hst, b, hb, hlb⟩ := mt h1
    rcases h2 with rfl | ⟨ls, h2, rfl⟩
    · cases hst
    · rw [List.mem_singleton.1 hst] at hb
      obtain ⟨⟨fp, y⟩, h3, h4⟩ := List.mem_map.1 hb
      cases h4
      have h5 := (List.of_mem_zip h3).1
      obtain ⟨m, q, hq, f, off, h6, h7, h8, h9⟩ := mem_cells h2 h5
      obtain ⟨j, h10, h11⟩ := mem_bytes h9 hlb
      have h12 : MeetOk s told.ins = true := by
        by_contra h12
        obtain ⟨-, h1, -⟩ := meetStep_read h1
        dsimp only at h1
        rw [show MeetOk s told.ins = false by simpa using h12] at h1
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, Option.isSome_none] at h1
        rw [← h1] at hh
        rcases hh with ⟨st, h13, b, h14, rfl, -⟩ | ⟨_, h13, -⟩
        · simp only [StepOut.fail, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h13
          rcases h13 with rfl | rfl <;> simp [meetEv] at h14
        · cases h13
      have h13 : f.site = s.pc := by
        have := h12
        unfold MeetOk Offers.all at this
        have := List.all_eq_true.1 this ⟨q, hq⟩ (List.mem_finRange _)
        rw [h8] at this; simpa using this
      exact ⟨told, m, q, hq, f, off, ⟨v, pick, _, so, _, h0, h1⟩, h6, h7, h8, h13, j, h10, h11⟩
  | alloc a n =>
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step] at h1
    iterate 3 (replace h1 := bind_iff.1 h1; obtain ⟨_, h01, h1⟩ := h1)
    rw [h.alloc_eq t] at h01; cases h01
    replace h1 := bind_iff.1 h1
    obtain ⟨x, hx, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨ld, hld, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨ss, hss, h1⟩ := h1
    obtain ⟨rs, h2, h1⟩ := tcStep_iff h1
    let Q : List (List (Ev Loc)) → Prop := fun l => ∀ st ∈ l, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → sm k c o ∈ b.fp → b.fp = ld
    have two : ∀ {l1 l2 : List (List (Ev Loc))}, Q l1 → Q l2 → Q (l1 ++ l2) := fun h1 h2 st hst => (List.mem_append.1 hst).elim (h1 st) (h2 st)
    have one : ∀ {b0 : Access Loc Empty .thread}, (sm k c o ∈ b0.fp → b0.fp = ld) → Q [[Ev.acc b0]] := fun h1 st hst b hb => by
      rw [List.mem_singleton.1 hst] at hb
      injection List.mem_singleton.1 hb with hb; subst hb; exact h1
    have hd : ∀ (f : Pair Loc → List (Ev Loc)), (∀ p, ∃ o, f p = [.acc ⟨[p.hand], o⟩]) → Q ((env k t).pair.toList.map f) := fun f hf st hst b hb hl => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hst
      obtain ⟨o', ho⟩ := hf p
      rw [ho] at hb
      injection List.mem_singleton.1 hb with hb; subst hb
      exact absurd (List.mem_singleton.1 hl).symm ((blindS_within h t).hand p (Option.mem_toList.1 hp) _ _)
    have far : ∀ {l0 : Loc}, NS k l0 → sm k c o ∈ [l0] → [l0] = ld := fun h1 h2 => absurd (List.mem_singleton.1 h2).symm (h1 _ _)
    have hrs : Q rs := by
      split at h2
      · split at h2
        · cases h2
          exact two (two (two (hd _ fun p => ⟨_, rfl⟩) (one fun _ => rfl)) (hd _ fun p => ⟨_, rfl⟩)) (one (far (ns_far.1 _ _ _)))
        · replace h2 := bind_iff.1 h2
          obtain ⟨_, -, h2⟩ := h2
          replace h2 := bind_iff.1 h2
          obtain ⟨cs, h4, h2⟩ := h2
          cases h2
          have pair : ∀ {l1 l2 : List (Ev Loc)}, Q [l1] → Q [l2] → Q [l1, l2] := fun h1 h2 => two (l1 := [_]) h1 h2
          refine two (two (two (two (two (pair (one (far (ns_far.2.1 _))) (one ?_)) (hd _ fun p => ⟨_, rfl⟩)) (hd _ fun p => ⟨_, rfl⟩)) (one fun _ => rfl)) ?_) (one (far (ns_far.1 _ _ _)))
          · intro hl
            obtain ⟨cl, h5, h6⟩ := List.mem_flatten.1 hl
            obtain ⟨c', hc, h7⟩ := mapM_mem h4 _ h5
            replace h7 := bind_iff.1 h7
            obtain ⟨sp, h8, h7⟩ := h7
            exact absurd rfl (tms hss hc h8 h7 _ h6 _ _)
          · split
            · intro st hst; cases hst
            · exact hd _ fun p => ⟨_, rfl⟩
      · cases h2; intro st hst; cases hst
    obtain ⟨st, hst, b, hb, hlb⟩ := mt h1
    rcases List.mem_append.1 hst with hst | hst
    · have h3 := hrs st hst b hb hlb
      rw [h3] at hlb
      obtain ⟨j, h4, h5⟩ := mem_bytes hld hlb
      exact ⟨x, j, hx, h4, h5⟩
    · rw [List.mem_singleton.1 hst] at hb
      injection List.mem_singleton.1 hb with hb; subst hb
      exact absurd (List.mem_singleton.1 hlb).symm (ns_far.1 _ _ _ _ _)
  | tcLd sh pk => cases pk <;> [exact absurd rfl hfa; cases hw]
  | _ => first | (cases hkk; done) | exact absurd rfl hfa
end Lachesis.MegaMoeEightGpus
