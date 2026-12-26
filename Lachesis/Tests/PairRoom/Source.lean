import Tests.PairRoom
import Proofs.Kit.Launch

/-!
# The two versions of the no-rescue test

The small test stops after the request and the two frees. In the
litmus file all four threads next arrive at a cluster barrier and
wait. We schedule through that wait, keeping each instruction at
its actual program counter. A return from the wait would require
all four arrivals, hence also the grant. We can therefore restore
the rest of the file at a joint stop.
-/

namespace Lachesis.PairRoom

open Front

/-- Where to stop reading the four scripts. -/
inductive Sample | request | barrier

namespace Sample

def source : Sample → String
  | .request => text
  | .barrier => include_str "../../../litmus/tcgen05/paired-alloc-256-complementary-holes-no-rescue.litmus"

def input (test : Sample) : LitmusRead :=
  (readLitmus test.source).toOption.get (by cases test <;> native_decide)

theorem read (test : Sample) : readLitmus test.source = .ok test.input := by
  have h : (readLitmus test.source).toOption = some test.input := (Option.some_get _).symm
  revert h
  cases readLitmus test.source <;> simp [Except.toOption]

private theorem four (test : Sample) : test.input.d.threads.length = 4 := by
  cases test <;> native_decide

/-- Every byte, including every cell of the grants and frees. -/
def program (test : Sample) : Prog (Fin 4) Nat Nat Loc Reg where
  env t := (test.input.d.threads[t.val]'(by rw [four]; exact t.isLt)).env
  cta t := (test.input.d.threads[t.val]'(by rw [four]; exact t.isLt)).cta
  clu := test.input.d.clusters.clu
  init l := l.init
    (fun v b => ((test.input.d.bytes.lookup (.byte v none b)).join.map Val.num).getD .leftover)
    (fun _ _ => .leftover)
  space := test.input.V.spaceOf
  home := Loc.home
  answer := Front.clcAnswer test.input.d.clusters

def script (test : Sample) (t : Fin 4) : List Line :=
  let sync : List Line := [.arrive, .wait]
  let tail : List Line := match test with
    | .request => [.exit]
    | .barrier => sync ++ [.exit]
  if t.val % 2 = 0 then sync ++ [.alloc 1024, .alloc 1024] ++ sync ++ [.free (128 * t.val)] ++ tail
  else sync ++ sync ++ [.alloc 1028] ++ tail

/-- The first record after the request or the free. -/
def third (t : Fin 4) : Nat := if t.val % 2 = 0 then 7 else 5

private def atEntry (test : Sample) (t : Fin 4) : List (Guard Reg × Instr Reg) :=
  List.replicate (test.program.env t).entry (none, .exit) ++ (test.script t).map (fun l => (none,l.instr))

/-- The early test already ends where we need it. In the longer one
we keep only the lines the thread can reach before the last barrier. -/
def core (test : Sample) : Prog (Fin 4) Nat Nat Loc Reg :=
  { test.program with env := fun t => { test.program.env t with
      code := match test with
        | .request => (test.program.env t).code
        | .barrier => test.atEntry t } }

variable (test : Sample)

/-- The code is the script's through the last wait, if there is one. -/
theorem original_at (t : Fin 4) {i : Nat} {l : Line} (hi : i < third t + 2)
    (h : (test.script t)[i]? = some l) :
    (test.program.env t).code[(test.program.env t).entry + i]? = some (none,l.instr) := by
  have check : ∀ u : Fin 4, ∀ j : Fin 9, j.val < third u + 2 → ((test.script u)[j.val]?).isSome →
      (test.program.env u).code[(test.program.env u).entry + j.val]? =
        ((test.script u)[j.val]?).map (fun a => (none,a.instr)) := by cases test <;> native_decide
  have bound : third t + 2 ≤ 9 := by unfold third; split <;> decide
  exact (check t ⟨i,hi.trans_le bound⟩ hi (by simp [h])).trans (by simp [h])

theorem code_at (t : Fin 4) {i : Nat} {l : Line} (h : (test.script t)[i]? = some l) :
    (test.core.env t).code[(test.core.env t).entry + i]? = some (none, l.instr) := by
  cases test with
  | request =>
    refine original_at _ t (Nat.lt_succ_of_lt ((List.getElem?_eq_some_iff.mp h).1.trans_eq ?_)) h
    exact (show ∀ u, (script .request u).length = third u + 1 by native_decide) t
  | barrier =>
    change (atEntry .barrier t)[((program .barrier).env t).entry + i]? = _
    unfold atEntry
    rw [List.getElem?_append_right (by simp), List.length_replicate,Nat.add_sub_cancel_left,
      List.getElem?_map,h]
    rfl

private theorem clusters (test : Sample) : test.input.d.clusters = K := by
  have hg : test.input.d.clusters.grid = (2, 1, 1) := by cases test <;> native_decide
  have hs : test.input.d.clusters.shape = (2, 1, 1) := by cases test <;> native_decide
  cases h : test.input.d.clusters with
  | mk g sh => rw [h] at hg hs; subst hg hs; rfl

theorem layout (t : Fin 4) :
    (test.core.env t).locate = test.input.V.locateIn K (t.val / 2) (t.val % 2 * 32) ∧
    (test.core.env t).meet = Loc.meet (t.val / 2) (t.val % 2) ∧
    (test.core.env t).round = Loc.cround 0 ∧
    (test.core.env t).alloc = some (.alloc 0 2) ∧
    (test.core.env t).pair = some (pairOf K (t.val / 2)) := by
  have hplace : ∀ t : Fin 4, test.core.cta t = t.val / 2 ∧ (test.core.env t).tid = t.val % 2 * 32 := by cases test <;> native_decide
  have hpaired : ∀ t : Fin 4, (test.core.env t).pair.isSome = true := by cases test <;> native_decide
  have hmem : test.input.d.threads[t.val]'(by rw [four]; exact t.isLt) ∈ test.input.d.threads := List.getElem_mem _
  have hl := litmus_thread_layout (read test) (by cases test <;> native_decide) hmem
  change (test.core.env t).locate = test.input.V.locateIn test.input.d.clusters (test.core.cta t) (test.core.env t).tid ∧
    (test.core.env t).meet = Loc.meet (test.core.cta t) ((test.core.env t).tid / 32) ∧
    (test.core.env t).round = Loc.cround (test.input.d.clusters.clu (test.core.cta t)) ∧
    ∀ p, (test.core.env t).pair = some p → p = pairOf test.input.d.clusters (test.core.cta t) ∧
      (test.core.env t).alloc = some (.alloc (evenCta test.input.d.clusters (test.core.cta t)) 2) at hl
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hpaired t)
  have hclu : K.clu (t.val / 2) = 0 := (show ∀ u : Fin 4, K.clu (u.val/2) = 0 by native_decide) t
  have hev : evenCta K (t.val / 2) = 0 := (show ∀ u : Fin 4, evenCta K (u.val/2) = 0 by native_decide) t
  have hw : t.val % 2 * 32 / 32 = t.val % 2 := by omega
  rw [clusters, (hplace t).1, (hplace t).2, hclu, hw, hev, hp] at hl
  obtain ⟨h1, h2, h3, h⟩ := hl
  exact ⟨h1, h2, h3, (h p rfl).2, hp.trans (congrArg some (h p rfl).1)⟩

theorem tmem_cell (t : Fin 4) {a : Nat} {l : Loc} (h : (test.core.env t).locate (.sp .tmem) 1 a = some l) :
    ∃ x y, l = .cell (t.val / 2) x y := by
  rw [(layout test t).1] at h
  simp only [Vars.locateIn] at h
  split at h
  · exact ⟨_, _, (Option.some.inj h).symm⟩
  · cases h

/-- Each thread leads its warp's collective calls (one lane per warp). -/
theorem leads_all : ∀ t : Fin 4, (test.core.env t).leads = true := by cases test <;> native_decide

/-- A thread's side of the pair is its CTA. -/
theorem side_all : ∀ t : Fin 4, (test.core.env t).rank (test.core.env t).window = some (t.val / 2) ∧
    (test.core.env t).side = t.val / 2 := by cases test <;> native_decide

end Sample

end Lachesis.PairRoom
