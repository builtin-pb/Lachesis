import Kernels.MegaMoe.CellsB
import Kernels.MegaMoe.OthersE

/-! # The byte of the hand-over is safe -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
theorem res_hand (W : World k d C) (c : Nat) : W.H.space (.hand c) = .shared ∧ W.H.home (.hand c) = c := by
  obtain ⟨_, _, _, _, _, -, -, hsp, hh, -⟩ := id W.he
  exact ⟨by rw [hsp]; rfl, by rw [hh]; rfl⟩

theorem hand_num {e : W.E} {c : Nat} (hl : W.H.In e (.hand c)) (hw : W.H.Writes e) : ∃ n, W.H.wv e = .num n := by
  by_cases hi : W.H.IsInit e
  · exact ⟨0, (hand_init hi hl).2⟩
  · obtain ⟨t, i, j, -, -, ⟨o, v, h⟩ | ⟨x, h⟩⟩ := hand_use hl hi
    · simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR] at hw
    · exact ⟨x, (give_is h).2.1⟩

/-- **The byte of the hand-over is safe**: all that is done there is atomic, and what is written is a number. -/
theorem hand_safe (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hx : (k.prog d).Executes W.runs W.H) {c : Nat} (hc : c < 148) : Safe W (.hand c) := by
  have use : ∀ {e : W.E}, W.H.In e (.hand c) → ¬W.H.IsInit e → ∃ (t : Thread k) (i j : Nat) (y : Op Empty .thread), W.H.ev e = .own t (t, i) j (.acc ⟨[.hand c], y⟩) ∧ W.pc t i = 146 ∧ ld t.1 = c ∧ y.scope? = some .cluster ∧ y.obj = false := fun hl hi => by
    obtain ⟨t, i, j, h1, h2, ⟨o, v, h⟩ | ⟨x, h⟩⟩ := hand_use hl hi
    · exact ⟨t, i, j, _, h, h1, h2, rfl, rfl⟩
    · exact ⟨t, i, j, _, h, h1, h2, rfl, rfl⟩
  refine ⟨fun hne hw hm hi hi' hl hl' hu => .inl ?_, fun {r w} _ _ _ _ hw hl => .inl (hand_num hl hw), ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, i, j, y, h, -, h1, h2, -⟩ := use hl hi
    obtain ⟨t', i', j', y', h', -, h1', h2', -⟩ := use hl' hi'
    refine .inl (.of_acc h h' (.inr ⟨?_, ?_⟩) (by rintro _ rfl; cases h2) (by rintro _ rfl; cases h2'))
    · simp [ScopeIncludes, scope?, acc?, h, h2, clu_own h, clu_own h', h1, h1']
    · simp [ScopeIncludes, scope?, acc?, h', h2', clu_own h, clu_own h', h1, h1']
  · intro hf e hi hm hl op hop
    obtain ⟨t, i, j, h1, h2, ⟨o, v, h⟩ | ⟨x, h⟩⟩ := hand_use hl hi
    · have hv := hf.value W.ha (r := e) (by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR]) (by simp [Exec.obj, Exec.acc?, h, Op.obj, Op.mapR]; rfl)
      obtain ⟨n, hn⟩ := hv
      simp only [Exec.rv, Exec.acc?, h, Op.mapR, Option.map_some, Op.rv?] at hn
      simp [Exec.acc?, h, Op.mapR] at hop; subst hop
      simp at hn; subst hn; rfl
    · simp [Exec.acc?, h, Op.mapR] at hop; subst hop; rfl
  · intro a b hco _ ho _ _ hl _
    obtain ⟨n, hn⟩ := hand_num hl (W.ha.wf.co_wf _ _ hco).1
    rw [hn] at ho; cases ho
  · intro _ e _ _ _ _; rw [(res_hand W c).1]; exact nofun
  · intro hd e hr
    rw [(res_hand W c).2]
    obtain ⟨t, i, j, y, h, h1, h2, -⟩ := use hr.2.1 hr.not_init
    exact own_life R hx hd h h1 hc (by rw [← h2]; unfold ld; omega)
  · intro _ _ a hw hi hl _
    obtain ⟨n, hn⟩ := hand_num hl hw
    rw [hn]; rfl
end World
end Lachesis.MegaMoe
