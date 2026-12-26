import Kernels.MegaMoeEightGpus.CellsF

/-! # The byte of the hand-over is safe -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
theorem hand_num {e : W.E} {c : Nat} (hl : W.H.In e (k.own (.hand c))) (hw : W.H.Writes e) : ∃ n, W.H.wv e = .num n := by
  by_cases hi : W.H.IsInit e
  · obtain ⟨l', z, hz⟩ := hi
    simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at hl; subst hl
    exact ⟨0, by simp only [Exec.wv, hz, Exec.acc?, W.he.initial_value hz]; exact init_hand k⟩
  · obtain ⟨t, i, j, -, -, -, ⟨-, ⟨-, v, h⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, v, h⟩ | ⟨-, b, h⟩⟩⟩ := hand_use hl hi
    all_goals first | (simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR] at hw; done) | exact ⟨_, by simp only [Exec.wv, Exec.acc?, h, Op.mapR]; rfl⟩

/-- **What a thread does itself in the opening falls into the life of either block of its pair**, in a run that ended. -/
def Opens (W : World k C) : Prop := k.prog.Complete W.X.all → ∀ {e : W.E} {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread}, W.H.ev e = .own t (t, i) j (.acc b) → W.pc t i = 146 → ∀ {c : Nat}, c < 148 → ld c = ld t.1 → W.H.InLifetime (k.κ.val, c) e

/-- **The byte of the hand-over is safe**: all that is done there is atomic, and what is written is a number. -/
theorem hand_safe (hO : Opens W) {c : Nat} (hc : c < 148) : Safe W (k.own (.hand c)) := by
  have use : ∀ {e : W.E}, W.H.In e (k.own (.hand c)) → ¬W.H.IsInit e → ∃ (t : Thread k) (i j : Nat) (y : Op Empty .thread), W.H.ev e = .own t (t, i) j (.acc ⟨[k.own (.hand c)], y⟩) ∧ W.pc t i = 146 ∧ ld t.1 = c ∧ y.scope? = some .cluster ∧ y.obj = false := fun hl hi => by
    obtain ⟨t, i, j, h1, h2, -, ⟨-, ⟨-, v, h⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, v, h⟩ | ⟨-, b, h⟩⟩⟩ := hand_use hl hi <;> exact ⟨t, i, j, _, h, h1, h2, rfl, rfl⟩
  refine ⟨fun hne hw hm hi hi' hl hl' hu => .inl ?_, fun {r w} _ _ _ _ hw hl => .inl (hand_num hl hw), ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, i, j, y, h, -, h1, h2, -⟩ := use hl hi
    obtain ⟨t', i', j', y', h', -, h1', h2', -⟩ := use hl' hi'
    refine .inl (.of_acc h h' (.inr ⟨?_, ?_⟩) (by rintro _ rfl; cases h2) (by rintro _ rfl; cases h2'))
    · simp [ScopeIncludes, scope?, acc?, h, h2, clu_own h, clu_own h', h1, h1']
    · simp [ScopeIncludes, scope?, acc?, h', h2', clu_own h, clu_own h', h1, h1']
  · intro hf e hi hm hl op hop
    have nm : ∀ {t : Thread k} {i j : Nat} {o : Cmp} {v : Val}, W.H.ev e = .own t (t, i) j (.acc (handA k c o v)) → op.2.defined = true := fun {t i j o v} h => by
      obtain ⟨n, hn⟩ := hf.value W.ha (r := e) (by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR]) (by simp [Exec.obj, Exec.acc?, h, Op.obj, Op.mapR]; rfl)
      simp only [Exec.rv, Exec.acc?, h, Op.mapR, Option.map_some, Op.rv?] at hn
      simp [Exec.acc?, h, Op.mapR] at hop; subst hop
      simp at hn; subst hn; rfl
    obtain ⟨t, i, j, h1, h2, -, ⟨-, ⟨-, v, h⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, v, h⟩ | ⟨-, b, h⟩⟩⟩ := hand_use hl hi
    · exact nm h
    · simp [Exec.acc?, h, Op.mapR] at hop; subst hop; rfl
    · exact nm h
    · simp [Exec.acc?, h, Op.mapR] at hop; subst hop; rfl
  · intro a b hco _ ho _ _ hl _
    obtain ⟨n, hn⟩ := hand_num hl (W.ha.wf.co_wf _ _ hco).1
    rw [hn] at ho; cases ho
  · intro _ e _ _ _ _; rw [res_space W (q := .shared) rfl]; exact nofun
  · intro hd e hr
    obtain ⟨t, i, j, y, h, h1, h2, -⟩ := use hr.2.1 hr.not_init
    have : W.H.home (k.own (.hand c)) = (k.κ.val, c) := by
      obtain ⟨_, _, _, _, _, -, -, -, hh, -⟩ := id W.he
      rw [hh]; rfl
    rw [this]
    exact hO hd h h1 hc (by rw [← h2]; unfold ld; omega)
  · intro _ _ a hw hi hl _
    obtain ⟨n, hn⟩ := hand_num hl hw
    rw [hn]; rfl
end World
end Lachesis.MegaMoeEightGpus
