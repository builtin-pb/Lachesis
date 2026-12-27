import Kernels.GatedDelta.TruthGate
import Proofs.Kit.Realizable.Front.LayoutLookup

/-! # Who comes to the first barrier of both groups

Only the lines of barriers touch a barrier's word. Barrier 1 is met at four lines, by warps 0 to 8 and 10, and by each thread once. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

/-- An environment whose barriers are other words. -/
def barEnv (e : Env Nat Loc) : Env Nat Loc := { e with bar := fun _ => .wg 0 0 }

theorem bar_step {e : Env Nat Loc} {s : State} {u : Told} {v : Pick} {i : Instr Nat} (hf : fits i = true) (hi : isBar i = false) : Instr.step (barEnv e) s u v i = Instr.step e s u v i := by
  cases i <;> simp only [fits, isBar, Bool.false_eq_true, Bool.true_eq_false] at hf hi
  all_goals rfl

/-- The record leaves the barriers. -/
def Free (r : Rec) : Prop :=
  (∀ st ∈ r.own, ∀ b : Access Loc Empty .thread, .acc b ∈ st → ∀ c x, .bar c x ∉ b.fp) ∧ ∀ us ∈ r.unit, ∀ b ∈ us, ∀ c x, .bar c x ∉ b.fp

theorem bar_free (h : Setup k d) {t : Thread k} {s z : State} {u : Told} {v : Pick} {i : Instr Nat} {r : Rec} (hf : fits i = true) (hi : isBar i = false)
    (hs : Instr.step (env k d t) s u v i = some (r, z)) : Free r := by
  have np : d.paired = false := by rw [h.program]; rfl
  have hpr := env_pair np t
  rw [← bar_step hf hi] at hs
  obtain ⟨hu, pre, sync, post, he, hsy, hpre, hpost⟩ := instr_fp (env := barEnv (env k d t)) (by exact hpr) hs (by rfl)
  have place : ∀ {w l}, Placed (barEnv (env k d t)) i w l → ∀ c x, l ≠ .bar c x := by
    rintro w l (⟨w, al, n, hl, hw⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | hl | hl) c x e
    · have := Realizable.Layout.locate (ℓ := k) (d := d) (c := t.1.val) (t := t.2.val) hl
      subst e
      unfold Realizable.Layout.Data at this
      split at this
      · obtain ⟨_, _, _, h⟩ := this; cases h
      · obtain ⟨_, h⟩ := this; cases h
    · cases e
    · cases e
    · obtain ⟨_, _, rfl⟩ := KLaunch.env_alloc (t := t.2.val) hl; cases e
    · obtain rfl : l = .wg t.1 (t.2 / 128) := (Option.some.inj hl).symm; cases e
  have hb : ∀ {sy la : Bool} {b : Access Loc Empty .thread}, Beside (Placed (barEnv (env k d t)) i) (barEnv (env k d t)) s (i.maskAt (barEnv (env k d t)) s) sy la (.acc b) →
      ∀ c x, .bar c x ∉ b.fp := by
    rintro sy la b (hb | ⟨-, -, hfp, -⟩) c x hl
    · exact place (hb _ hl) c x rfl
    · rw [hfp, List.mem_singleton] at hl; cases hl
  refine ⟨fun st hst b hbs => ?_, fun us hus b hb c x hl => place (hu us hus b hb _ hl) c x rfl⟩
  rw [he, List.mem_append, List.mem_append] at hst
  rcases hst with (hst | hst) | hst
  · exact hb (hpre st hst _ hbs)
  · intro c x hl
    rcases hsy with rfl | ⟨x, ord, told, rfl⟩
    · simp at hst
    · simp only [syncEvs, meetEv, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl <;> simp at hbs <;> subst hbs <;> simp at hl <;> cases hl
  · exact hb (hpost st hst _ hbs)

/-- The barriers of the text. -/
def barLines : List (Nat × Bar) := [(356, .start), (366, .alloc), (1288, .inverse), (1414, .inverse), (1476, .inverse), (1518, .inverse), (1598, .inverse), (1611, .inverse),
  (2130, .finish), (2147, .alloc), (2423, .state), (3873, .finish), (3895, .alloc), (4607, .alloc)]
theorem bar_lines0 : (List.range Site.length).all (fun p => !isBar (line p).2 || barLines.any fun z => Nat.beq z.1 p) = true := by decide +kernel
theorem bar_lines1 : ∀ z ∈ barLines, line z.1 = (none, .bar (.imm z.2.id.val) (.imm z.2.count) .sync) := by
  intro z hz; fin_cases hz <;> rfl

namespace History
variable {H : History k d} {t u : Thread k} {n i j : Nat} {r s : Rec}

/-- What a barrier's line records. -/
theorem cta_form (hr : (H.runs t)[i]? = some r) {x : Bar} (hl : line (H.st t i).pc = (none, .bar (.imm x.id.val) (.imm x.count) .sync)) :
    ∃ u : Told, r = Tree.meetRecord t (H.st t i).meets (H.st t i).pc x.id.val false (ArgOk x.id.val u.ins)
      (barEvs (.bar t.1 x.id) (x.count, none) 0 x.size 1 true (u.own 2) (u.own 3)) true u := by
  have T := H.st_tape t
  have hc := T.fetch H.setup hr
  rw [hl] at hc
  have st : ∀ u v, Instr.step (env k d t) (H.st t i) u v (.bar (.imm x.id.val) (.imm x.count) .sync) =
      meetStep (env k d t) (H.st t i) (.bar (.imm x.id.val) (.imm x.count) .sync) x.id.val false u v (barEvs (.bar t.1 x.id) (x.count, none) 0 x.size 1 true (u.own 2) (u.own 3)) (some (H.st t i)) (ArgOk x.id.val u.ins) := by
    intro u v
    have hid : (H.st t i).barId (env k d t) (.imm x.id.val) = some x.id := by cases x <;> rfl
    have hsz : (env k d t).ctaSize = 384 := by
      change 32 * ((k.nthreads + 31) / 32) = 384
      rw [H.setup.nthreads]
    have hw : weight (env k d t) = 1 := by unfold weight; rw [H.setup.peers t]; split <;> rfl
    have hc : (env k d t).barCount (x.count % 2 ^ 32) true = some x.size := by
      cases x <;> simp [Env.barCount, hsz, Bar.count, Bar.size]
    have hk : x.count % 2 ^ 32 = x.count := by cases x <;> rfl
    change (((H.st t i).barId (env k d t) (.imm x.id.val)).bind fun id => (some x.count).bind fun cnt =>
      ((env k d t).barCount (cnt % 2 ^ 32) true).bind fun c => _) = _
    rw [hid, Option.bind_some, Option.bind_some, hc, Option.bind_some, hw, hk]
    rfl
  rcases T.next hr with hv | hf
  · obtain ⟨u, v, hst⟩ := Flow.took hc rfl hv
    rw [st] at hst
    exact ⟨u, (Walk.meet_result H.setup (b := []) ⟨rfl, rfl, fun _ _ h => by simp at h, trivial⟩ rfl hst).1⟩
  · exfalso
    have can : Can (env k d t) (H.st t i) (.bar (.imm x.id.val) (.imm x.count) .sync) := ⟨.all, .all, by simp only [st]; exact Walk.meet_can rfl⟩
    obtain ⟨_, _, hz⟩ := can.valid hc rfl
    exact hf.noStep.2 _ _ hz

theorem free_rec (hr : (H.runs t)[i]? = some r) (hi : isBar (line (H.st t i).pc).2 = false) : Free r := by
  by_cases h1 : r = ⟨[], []⟩
  · rw [h1]; exact ⟨by simp, by simp⟩
  by_cases h2 : r = ⟨[[.fail]], []⟩
  · rw [h2]; exact ⟨fun st hst b hb => by simp at hst; subst hst; simp at hb, by simp⟩
  obtain ⟨u, v, hs⟩ := steps hr h1 h2
  exact bar_free H.setup (line_is ((H.st_tape t).lt H.setup hr)).fits hi hs

end History
end Lachesis.GatedDelta
