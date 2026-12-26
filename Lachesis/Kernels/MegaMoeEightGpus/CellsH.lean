import Kernels.MegaMoeEightGpus.BarFoot

/-! # Who touches the cells of Tensor Memory: by the lines -/

namespace Lachesis.MegaMoeEightGpus
open Front Warp

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

variable {k : Job} {C : Calls} {t : Thread k} {s z : TState Reg} {r : StepOut Loc}

def isTm : Win → Bool | .sp .tmem => true | _ => false
/-- No cell of Tensor Memory. -/
def NoCell (k : Job) (l : Loc) : Prop := ∀ c x y, l ≠ k.own (.cell c x y)

theorem locate_nc {w : Win} (hw : isTm w = false) {al n : Nat} {l : Loc} (h : (env k t).locate w al n = some l) : NoCell k l := by
  rw [env_locate] at h
  obtain ⟨p, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  intro c x y e; cases e; clear h
  have vl : ∀ {V : Vars} {c' u : Nat} {sp : Space} {al m : Nat}, V.locate c' u sp al m ≠ some (.cell c x y) := by
    intro V c' u sp al m h
    unfold Vars.locate at h
    obtain ⟨y, -, h⟩ := List.exists_of_findSome?_eq_some h
    split at h <;> cases h
  have hin : (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 w al n ≠ some (.cell c x y) := by
    intro h
    by_cases hg : w = .generic
    · subst hg
      rw [Vars.locateIn_generic] at h
      split_ifs at h <;> exact vl h
    unfold Vars.locateIn at h
    split at h <;> (try split_ifs at h) <;> first
      | (cases hw; done)
      | exact absurd rfl hg
      | exact vl h
      | cases h
  have halloc : k.ℓ.allocLoc al n ≠ some (.cell c x y) := by
    intro h
    obtain ⟨_, _, _, _, _, e⟩ := allocLoc_byte h
    cases e
  change k.ℓ.locate k.g.d t.1 t.2 w al n = some (.cell c x y) at hq
  simp only [KLaunch.locate] at hq
  split at hq
  all_goals first
    | exact hin hq
    | exact halloc hq
    | (split at hq
       · cases hq; exact hin ‹_›
       · exact halloc hq)
theorem bytes_nc {w : Win} (hw : isTm w = false) {al m n : Nat} {ls : List Loc} (h : (env k t).bytes w al m n = some ls) : ∀ l ∈ ls, NoCell k l := fun l hl => by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨_, -, hj⟩ := mapM_mem h l hl
  exact locate_nc hw hj

namespace Tc
/-- The lines whose windows are not on Tensor Memory. -/
def free : Instr Reg → Bool
  | .alloc .. | .dealloc .. | .relinquish | .mma .. | .tcCp .. | .tcLd .. | .tcSt .. | .redAsync .. | .tryCancel .. | .ldNc .. | .cpReduce .. | .cpAsync .. | .cpFenceProxy .. | .tmapAcquire .. | .casSpin .. | .mbTx .. | .tmapReplace .. => false
  | .ld _ (.sp .tmem) .. | .st _ (.sp .tmem) .. | .atom _ (.sp .tmem) .. | .red _ (.sp .tmem) .. | .spin _ (.sp .tmem) .. | .arrive _ (.sp .tmem) .. => false
  | .cpBulk dw sw _ _ _ _ none false => !isTm dw && !isTm sw
  | .cpBulk .. => false
  | _ => true
theorem lines : ((List.range len).all fun p => free (line p).2 || [146, 5771].any (Nat.beq p) || match line p with | (none, .mma ..) | (none, .tcCp ..) | (none, .tcLd _ false ..) => true | _ => false) = true := by decide +kernel

/-- A thread's surroundings without the windows on Tensor Memory, and without its pair. -/
abbrev cut (ev : Env Reg Loc) : Env Reg Loc := { ev with pair := none, locate := fun w al n => bif isTm w then none else ev.locate w al n }
theorem step_cut {ev : Env Reg Loc} {i : Instr Reg} (hi : free i = true) (hc : ∀ dw sw dst src sz mb cm g, i ≠ .cpBulk dw sw dst src sz mb cm g) {told : Told} {pick : Pick} : Instr.step (cut ev) s told pick i = Instr.step ev s told pick i := by
  have hb : ∀ {w}, isTm w = false → (cut ev).bytes w = ev.bytes w := fun {w} hw => by
    funext al k n; simp only [Env.bytes, cut, hw, Bool.cond_false]
  have hw : TState.val (R := Reg) (cut ev) = TState.val ev := rfl
  cases i
  case alloc | dealloc | mma | tcCp | relinquish | casSpin | tcLd | tcSt | redAsync | tryCancel | ldNc | cpReduce | cpAsync | cpFenceProxy | tmapAcquire | mbTx | tmapReplace => cases hi
  case waitLoop => simp only [Instr.step, Env.mbar, hb (w := .sp .shared) rfl, Cond.loop, closeBody_in (s := s) (congrFun hw s), iter, Exits, Guard.eval] <;> rfl
  case spin sem sp n d a body p pos =>
    have : isTm sp = false := by rcases sp with _ | sp | _ <;> first | rfl | (cases sp <;> first | rfl | cases hi)
    simp only [Instr.step, hb this, Cond.loop, closeBody_in (s := s) (congrFun hw s), iter, Exits, Guard.eval] <;> rfl
  case ld sem sp n ds a => rcases sp with _ | sp | _ <;> first | (cases hi; done) | rfl | (cases sp <;> first | (cases hi; done) | rfl)
  case st sem sp n a xs => rcases sp with _ | sp | _ <;> first | (cases hi; done) | rfl | (cases sp <;> first | (cases hi; done) | rfl)
  case atom sem sp n o x a xs => rcases sp with _ | sp | _ <;> first | (cases hi; done) | rfl | (cases sp <;> first | (cases hi; done) | rfl)
  case red sem sp n m o a xs => rcases sp with _ | sp | _ <;> first | (cases hi; done) | rfl | (cases sp <;> first | (cases hi; done) | rfl)
  case arrive sem sp x a n tx => rcases sp with _ | sp | _ <;> first | (cases hi; done) | rfl | (cases sp <;> first | (cases hi; done) | rfl)
  case cpBulk => exact absurd rfl (hc _ _ _ _ _ _ _ _)
  case commit a m =>
    simp only [Instr.step]
    refine congrArg _ (funext fun mb => ?_)
    refine congrArg _ (funext fun c => ?_)
    refine congrArg _ (funext fun _ => ?_)
    refine congrArg (· >>= _) (mapM_congr' fun x hx => ?_)
    obtain ⟨⟨dw, ad⟩, u⟩ := x
    have : isTm dw = false := by
      rcases dests_win _ (List.fst_mem_of_mem_zipIdx hx) with h | h <;> (simp only at h; rw [h]; rfl)
    simp only [Env.mbar, hb this]
  all_goals rfl
theorem valid_cut {ev : Env Reg Loc} (hb : ∀ g i, ev.code[s.pc]? = some (g, i) → free i = true ∧ ∀ dw sw dst src sz mb cm g, i ≠ .cpBulk dw sw dst src sz mb cm g) (hv : Valid ev s r z) : Valid (cut ev) s r z :=
  valid_in (e := ev) (e' := cut ev) rfl (fun g => by cases g <;> rfl) (fun g i hc told pick => step_cut (hb g i hc).1 (hb g i hc).2) hv
theorem within_cut {ev : Env Reg Loc} {A : Loc → Prop} (h1 : ∀ {w al n l}, isTm w = false → ev.locate w al n = some l → A l) (hm : ∀ f ∈ ev.multi, ∀ {al n l}, f al n = some l → A l) (h2 : ∀ b, A (ev.bar b)) (h3 : ∀ m, A (ev.round m)) (h4 : ∀ m n, A (ev.meet m n)) (h5 : ∀ l, ev.alloc = some l → A l) (h6 : ∀ l, ev.wg = some l → A l) : Within (cut ev) A := by
  refine ⟨fun {w al n l} h => ?_, hm, h2, h3, h4, h5, h6, nofun, nofun⟩
  cases hw : isTm w with
  | true => simp [hw] at h
  | false => simp only [hw, Bool.cond_false] at h; exact h1 hw h
end Tc

theorem nc_within (t : Thread k) : Within (Tc.cut (env k t)) (NoCell k) := by
  refine Tc.within_cut (fun hw h => locate_nc hw h) (fun f hf {_ _ _} h => ?_) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨_, _, rfl⟩ := (env_multi t).1 f hf h; intro c x y e; cases e
  · intro b c x y e; rw [env_bar] at e; cases e
  · intro m c x y e; rw [env_round] at e; cases e
  · intro m n c x y e; rw [env_meet] at e; cases e
  · intro l h c x y e; obtain ⟨_, _, rfl⟩ := alloc_at (t := t) h; cases e
  · intro l h c x y e; rw [env_wg] at h; cases h; cases e
theorem either {α : Type} {c : Prop} [Decidable c] {x y r : α} (h : (if c then x else y) = r) : r = x ∨ r = y := by split at h <;> [exact .inl h.symm; exact .inr h.symm]
theorem bulk_nc {dw sw : Win} {dst src : Src Reg} {sz : Span Reg} {mb : Option (Src Reg)} {told : Told} {pick : Pick} (h1 : isTm dw = false) (h2 : isTm sw = false) (h : Instr.step (env k t) s told pick (.cpBulk dw sw dst src sz mb none false) = some (r, z)) : AllIn (NoCell k) r := by
  have own : ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, NoCell k l := by
    simp only [Instr.step] at h
    iterate 9 obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    have h := (Prod.mk.inj (Option.some.inj h)).1
    intro st hst b hb
    exfalso
    have key : ∀ {us : List (List (Access Loc Nat .unit))} {o : AsyncOp}, Ev.acc b ∈ us.map (fun _ => (.issue o : Ev Loc)) → False := fun h => by obtain ⟨_, -, h⟩ := List.mem_map.1 h; cases h
    rcases either h with h | h <;> rw [h] at hst
    · rw [List.mem_singleton.1 hst] at hb; exact key hb
    · rcases List.mem_append.1 hst with hst | hst <;> rw [List.mem_singleton.1 hst] at hb
      · exact key hb
      · cases List.mem_singleton.1 hb
  refine ⟨fun us hus b hb l hl => ?_, own⟩
  rcases Front.bulk_access h hus hb with ⟨ls, _, rfl, -, h3, -⟩ | ⟨ls, _, rfl, h3⟩ | ⟨w, ad, cm, -, hw, h3⟩
  · exact bytes_nc (w := .sp .global) rfl h3 l hl
  · obtain ⟨_, h3⟩ := h3 l hl; exact locate_nc h2 h3
  · have hw : isTm w = false := by rcases dests_win _ hw with h | h <;> (simp only at h; rw [h]) <;> [exact h1; rfl]
    rcases h3 with ⟨ls, _, _, _, -, rfl, h3⟩ | ⟨h3, -⟩
    · exact bytes_nc hw h3 l hl
    · obtain ⟨_, _, -, h3⟩ := h3 l hl; exact locate_nc hw h3
/-- **Other lines touch no cell.** -/
theorem nc_lies (h : Setup k C) (hb : Tc.free (line s.pc).2 = true) (hv : Valid (env k t) s r z) : AllIn (NoCell k) r := by
  have hf : ∀ g i, (env k t).code[s.pc]? = some (g, i) → line s.pc = (g, i) := fun g i hc => by
    rw [(h.text t).at (List.getElem?_eq_some_iff.1 hc).1] at hc; exact Option.some.inj hc
  by_cases hB : ∃ g dw sw dst src sz mb cm c, line s.pc = (g, .cpBulk dw sw dst src sz mb cm c)
  · obtain ⟨g, dw, sw, dst, src, sz, mb, cm, c, hl⟩ := hB
    rw [hl] at hb
    have hw : isTm dw = false ∧ isTm sw = false ∧ cm = none ∧ c = false := by
      cases cm with
      | some _ => cases hb
      | none => cases c with
        | true => cases hb
        | false =>
          have hw : (!isTm dw && !isTm sw) = true := hb
          rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hw
          exact ⟨hw.1, hw.2, rfl, rfl⟩
    obtain ⟨h1, h2, rfl, rfl⟩ := hw
    unfold Valid at hv
    split at hv
    case h_2 => cases hv
    rename_i g' i hc
    obtain ⟨told, pick, hst⟩ := hv
    have := hf _ _ hc
    rw [hl] at this; cases this
    unfold step at hst
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨b, -, hst⟩ := hst
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨rfl, -⟩ := hst
      exact ⟨by simp, by simp⟩
    | true => exact bulk_nc (told := told) (pick := pick) h1 h2 hst
  · refine foot (nc_within t) (Tc.valid_cut (fun g i hc => ⟨?_, fun dw sw dst src sz mb cm c e => hB ⟨g, dw, sw, dst, src, sz, mb, cm, c, ?_⟩⟩) hv)
    · rw [hf g i hc] at hb; exact hb
    · rw [← e]; exact hf g i hc
end Lachesis.MegaMoeEightGpus
