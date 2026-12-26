import Kernels.MegaMoe.CellsF
import Kernels.MegaMoe.Plain2

/-! # Who touches the cells of Tensor Memory: by the lines -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i i' j j' c c' x y : Nat} {e e' f g : W.E}

def isTm : Win → Bool | .sp .tmem => true | _ => false
/-- The lines whose windows are not on Tensor Memory. -/
def tmFree : Instr Reg → Bool
  | .alloc .. | .dealloc .. | .relinquish | .mma .. | .tcCp .. | .tcLd .. | .tcSt .. | .redAsync .. | .tryCancel .. | .ldNc .. | .cpReduce .. | .cpAsync .. | .cpFenceProxy .. | .tmapAcquire .. | .casSpin .. => false
  | .ld _ sp .. | .st _ sp .. | .atom _ sp .. | .red _ sp .. | .spin _ sp .. | .arrive _ sp .. | .mbTx _ _ sp .. | .tmapReplace sp .. => !isTm sp
  | .cpBulk dw sw _ _ _ _ none false => !isTm dw && !isTm sw
  | .cpBulk .. => false
  | _ => true
theorem tm_free : ((List.range len).all fun p => tmFree (line p).2 || [146, 5399].any (Nat.beq p) || match line p with | (none, .mma ..) | (none, .tcCp ..) | (none, .tcLd _ false ..) => true | _ => false) = true := by decide +kernel
theorem step_cutTm {ev : Env Reg Loc} {s : State} {i : Instr Reg} (hi : tmFree i = true) (hb : ∀ dw sw dst src sz mb cm g, i ≠ .cpBulk dw sw dst src sz mb cm g) (hc : ∀ a m, i ≠ .commit a m) {told : Told} {pick : Pick} : Instr.step (cut (fun w => !isTm w) ev ev.bar ev.round ev.alloc ev.wg) s told pick i = Instr.step ev s told pick i := by
  cases i
  case waitLoop => simp only [Instr.step]; rfl
  case spin => exact spin_cut hi
  case alloc | dealloc | mma | tcCp | relinquish | casSpin | tcLd | tcSt | redAsync | tryCancel | ldNc | cpReduce | cpAsync | cpFenceProxy | tmapAcquire => cases hi
  case ld sem sp n ds a => rcases sp with _ | sp | _ <;> first | (cases hi; done) | rfl | (cases sp <;> first | (cases hi; done) | rfl)
  case st sem sp n a xs => rcases sp with _ | sp | _ <;> first | (cases hi; done) | rfl | (cases sp <;> first | (cases hi; done) | rfl)
  case atom sem sp n o x a xs => rcases sp with _ | sp | _ <;> first | (cases hi; done) | rfl | (cases sp <;> first | (cases hi; done) | rfl)
  case red sem sp n m o a xs => rcases sp with _ | sp | _ <;> first | (cases hi; done) | rfl | (cases sp <;> first | (cases hi; done) | rfl)
  case arrive sem sp x a n tx => rcases sp with _ | sp | _ <;> first | (cases hi; done) | rfl | (cases sp <;> first | (cases hi; done) | rfl)
  case mbTx e sc sp a tx => rcases sp with _ | sp | _ <;> first | (cases hi; done) | rfl | (cases sp <;> first | (cases hi; done) | rfl)
  case tmapReplace sp a f v => rcases sp with _ | sp | _ <;> first | (cases hi; done) | rfl | (cases sp <;> first | (cases hi; done) | rfl)
  case cpBulk => exact absurd rfl (hb _ _ _ _ _ _ _ _)
  case commit => exact absurd rfl (hc _ _)
  all_goals rfl

def NoCell (l : Loc) : Prop := ∀ c x y, l ≠ .cell c x y
theorem locate_nc {w : Win} (hw : (!isTm w) = true) {al n : Nat} {l : Loc} (h : (env k d t).locate w al n = some l) : NoCell l := by
  intro c b y e; subst e
  have vl : ∀ {V : Vars} {c' u : Nat} {sp : Space} {al x : Nat}, V.locate c' u sp al x ≠ some (.cell c b y) := by
    intro V c' u sp al x h
    unfold Vars.locate at h
    obtain ⟨y, -, h⟩ := List.exists_of_findSome?_eq_some h
    split at h <;> cases h
  have hin : (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 w al n ≠ some (.cell c b y) := by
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
  have halloc : k.allocLoc al n ≠ some (.cell c b y) := by
    intro h
    obtain ⟨_, _, _, _, _, e⟩ := allocLoc_byte h
    cases e
  change k.locate d t.1 t.2 w al n = some (.cell c b y) at h
  simp only [KLaunch.locate] at h
  split at h
  all_goals first
    | exact hin h
    | exact halloc h
    | (split at h
       · cases h; exact hin ‹_›
       · exact halloc h)
theorem bytes_nc {w : Win} (hw : (!isTm w) = true) {al m n : Nat} {ls : List Loc} (h : (env k d t).bytes w al m n = some ls) : ∀ l ∈ ls, NoCell l := bytes_in (V := fun w => !isTm w) (fun h1 h2 => locate_nc h1 h2) hw h

/-- **Other lines touch no cell.** -/
theorem nc_lies (h : Setup k d C) {s z : State} {r : Rec} (hb : tmFree (line s.pc).2 = true) (hv : Valid (env k d t) s r z) : ∃ μ, Lies (env k d t) s μ NoCell r := by
  obtain ⟨g, i, hl⟩ : ∃ g i, line s.pc = (g, i) := ⟨_, _, rfl⟩
  rw [hl] at hb
  rcases step_of_valid h hl hv with rfl | ⟨told, pick, hst⟩
  · exact ⟨0, by simp, by simp⟩
  by_cases hcm : ∃ a m, i = .commit a m
  · obtain ⟨a, m, rfl⟩ := hcm
    exact ⟨0, Lie.commit_lies (V := fun w => !isTm w) (fun h1 h2 => locate_nc h1 h2) rfl hst⟩
  by_cases hbk : ∃ dw sw dst src sz mb cm g, i = .cpBulk dw sw dst src sz mb cm g
  · obtain ⟨dw, sw, dst, src, sz, mb, cm, gg, rfl⟩ := hbk
    cases cm with
    | some _ => cases hb
    | none => cases gg with
      | true => cases hb
      | false =>
        have hw : (!isTm dw && !isTm sw) = true := hb
        rw [Bool.and_eq_true] at hw
        exact ⟨0, Lie.bulk_lies (V := fun w => !isTm w) (fun h1 h2 => locate_nc h1 h2) rfl hw.1 hw.2 hst⟩
  rw [← step_cutTm hb (fun _ _ _ _ _ _ _ _ e => hbk ⟨_, _, _, _, _, _, _, _, e⟩) (fun a m e => hcm ⟨a, m, e⟩)] at hst
  refine ⟨_, ((Warp.instr_fp (env := cut (fun w => !isTm w) (env k d t) (env k d t).bar (env k d t).round (env k d t).alloc (env k d t).wg) rfl hst).mono (Q := fun _ l => NoCell l) (env' := env k d t) rfl rfl fun _ l hl => ?_).lies⟩
  rcases hl with ⟨w, _, _, hl, -⟩ | ⟨b, rfl⟩ | ⟨m', rfl⟩ | hl | hl
  · cases hw : isTm w with
    | true => simp [hw] at hl
    | false => simp only [hw, Bool.not_false, Bool.cond_true] at hl; exact locate_nc (by rw [hw]; rfl) hl
  · exact nofun
  · exact nofun
  · obtain rfl := h.alloc_word t hl; exact nofun
  · cases hl; exact nofun
end Lachesis.MegaMoe
