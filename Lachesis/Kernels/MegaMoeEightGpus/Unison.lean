import Kernels.MegaMoeEightGpus.Open

/-! # What a meeting gives the lanes of a warp alike, and the one lane that a warp elects -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- Two records of one instance hear the same offers. -/
theorem heard {t u : Thread k} {j j' : Nat} {r r' : Rec} (hr : (W.runs t)[j]? = some r) (hr' : (W.runs u)[j']? = some r') : Heard r r' := by
  intro l o o' y y' h3 h4
  obtain ⟨⟨a, b, h3'⟩, a', b', h4'⟩ := And.intro h3 h4
  have e1 := (own_of (runs := W.X.all) hr).2 h3'
  have e2 := (own_of (runs := W.X.all) hr').2 h4'
  refine ⟨⟨(env k t).lane, o, (W.met _ _ _ _ _ _ _ e1 _ _).2 ⟨t, j, a, b, y, e1, rfl⟩⟩, ?_⟩
  funext q
  apply Option.ext
  intro x
  rw [W.met _ _ _ _ _ _ _ e1 q x, W.met _ _ _ _ _ _ _ e2 q x]

variable {S : Thread k → Nat → Prop}

/-- **What the lanes of a warp share after a meeting.** -/
theorem _root_.Lachesis.MegaMoeEightGpus.World.Prem.alike (P : Prem W S) {t u : Thread k} (hm : Mate t u) {i i' : Nat} (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i') (hc : W.Clean t (i + 1)) (hc' : W.Clean u (i' + 1))
    (h1 : (line (W.pc t i)).2.mask.isSome) (h2 : (line (W.pc u i')).2.mask.isSome) (hS : S t (W.st t i).meets) (hn : (W.st t i).meets = (W.st u i').meets) :
    W.pc t i = W.pc u i' ∧ Tog (env k t).code.length (W.st t) (W.st u) (W.ρ t) (W.ρ u) i i' ∧ Alike (W.pc t i) (W.st t (i + 1)) (W.st u (i' + 1)) := by
  obtain ⟨⟨hT, hpc⟩, -⟩ := P.meet hm hi hi' hp hp' (fun h => hc (by omega)) (fun h => hc' (by omega)) h1 h2 hS hn
  have hr := List.getElem?_eq_getElem hi
  have hr' := List.getElem?_eq_getElem hi'
  refine ⟨hpc, hT, alike_step (W.nx hr) (W.nx hr') (W.mates hm).meet (W.mates hm).elects hpc hn hT.same (fun _ => ⟨hc (Nat.lt_succ_self i) hr h1, hc' (Nat.lt_succ_self i') hr' h2, heard hr hr'⟩) fun hs => ?_⟩
  exfalso
  have key : ((List.range len).all fun p => (line p).2.mask.isNone || (!infoLoad p && !Nat.beq p 3092 && match line p with | (_, .ld ..) => false | _ => true)) = true := by decide +kernel
  have h3 := List.all_eq_true.1 key _ (List.mem_range.2 (W.nx hr).lt)
  rw [Bool.or_eq_true, Option.isNone_iff_eq_none] at h3
  rcases h3 with h3 | h3
  · rw [show line (W.st t i).pc = line (W.pc t i) from rfl] at h3; rw [h3] at h1; cases h1
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
    rcases hs with hs | hs | ⟨g, sem, k', ds, a, hs⟩
    · rw [show infoLoad (W.st t i).pc = true from hs] at h3; cases h3.1.1
    · rw [show (W.st t i).pc = 3092 from hs] at h3; exact absurd h3.1.2 (by decide)
    · have h4 := h3.2; rw [show line (W.st t i).pc = _ from hs] at h4; cases h4

/-- **What an election gives**: every lane of the warp the same one, and each whether it is that. -/
theorem elect_gives {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) {x p : Nat} {m : Src Nat} (hl : line (W.pc t i) = (none, .elect x p m)) (hx : x ≠ p) (hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) (hf : (W.runs t)[i].fails = false) :
    ∃ l < 32, (∃ q, (env k t).elected full = some q ∧ q.val = l) ∧ (W.st t (i + 1)).regs x = some l ∧ (W.st t (i + 1)).regs p = some (if l = ln t then 1 else 0) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨m', v, h1, h2, h3⟩ := N.mask_full hl rfl
  cases h1
  obtain ⟨told, pick, hs⟩ := N.step_of hl hv
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs; obtain ⟨v', h4, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨q, hq, hs⟩ := hs
  rw [h2] at h4; cases h4
  rw [h3] at hq
  obtain ⟨u, h5, h6, -⟩ := meet_gives hs hf
  cases h5
  refine ⟨q.val, q.isLt, ⟨q, hq, rfl⟩, ?_, ?_⟩
  · rw [h6]; simp only [TState.set, hx, ite_false, ite_true]
  · rw [h6]; simp only [TState.set, ite_true]
    have : (q = (env k t).lane) ↔ q.val = ln t := by rw [Fin.ext_iff, Setup.lane]
    simp only [this]
end World
end Lachesis.MegaMoeEightGpus
