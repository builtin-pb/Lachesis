import Kernels.MegaMoeEightGpus.Others1
import Kernels.MegaMoeEightGpus.RanksTold
import Proofs.Kit.Loops

/-! # Who halts at a poll of a word has read it once, and that reaches nothing

A lane that waits for a word has read it once, and does nothing after that. So whatever comes behind that read, as each clear of a word that ranks share does, is not there. -/

namespace Lachesis.Exec
variable {I : Ids} {E : Type} {G : Exec I E}

/-- **A read of a thread that does nothing more reaches nothing**, if nothing waits for the thread's launch. -/
theorem no_path (ha : G.Admitted) {r z : E} {t q k fp s u v} (hr : G.ev r = .own t q k (.acc ⟨fp, .read s u v⟩)) (last : ∀ b, ¬G.po r b) (up : ∀ w, ¬G.AfterGrid r w) (un : ∀ b, G.issueOf b ≠ some r) : ¬G.BasePath r z := fun h => by
  have key : ∀ {b}, G.BaseEdge r b → False := fun {b} h => by
    rcases h r with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨i, j, a, b', ⟨h, -⟩, -⟩ | ⟨h, -⟩ | h
    · exact last _ h.1
    · rcases h.1 with h | ⟨w, r', ⟨h, -⟩, -⟩
      · obtain ⟨_, _, _, _, h⟩ := (ha.wf.sc_wf _ _ h).1; rw [hr] at h; cases h
      · simp [rel, acc?, hr, Op.rel] at h
    · have := h.1; simp [tcBeforeFence, issueOf, hr] at this
    · simp [issueOf, hr] at h
    · exact un _ h
    · exact h.elim (up _ ·.1) fun ⟨_, _, _, _, _, _, _, p, _⟩ => last _ p
  exact (Relation.TransGen.head'_iff.1 h).elim fun _ h => key h.1
end Lachesis.Exec

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i j : Nat} {a : Access Loc Empty .thread} {rc : Rec}

namespace World
/-- Who halts has not exited. -/
theorem Halts.no_exit (hh : W.Halts t i j a) {e : W.E} {n q : Nat} : W.H.ev e ≠ .own t (t, n) q .exit := fun he => by
  have h3 := hh.last he
  have hlt := hh.lt
  have hlen : (W.runs t).length = n + 1 := (W.X.all_there he).1
  obtain rfl : n = i := by omega
  -- the exit's record is the exit alone
  obtain ⟨n', m, e1, hm⟩ := W.X.own_at he
  obtain rfl : n = n' := by simpa using e1
  obtain ⟨m0, hs⟩ := hh.at_
  simp only [ownAt, Option.bind_eq_some_iff] at hm hs
  obtain ⟨rc', a1, st, a2, a3⟩ := hm
  obtain ⟨rc'', b1, st', b2, b3⟩ := hs
  rw [a1] at b1; cases b1
  obtain ⟨z, hz⟩ := W.X.issues t
  obtain ⟨_, _, -, a4, -⟩ := issues_at hz a1
  obtain rfl := a4.exit_alone (W.X.no_cancel t) (W.X.exit_free t) (List.mem_of_getElem? a2) (List.mem_of_getElem? a3)
  rcases j with _ | j <;> simp at b2
  subst b2
  rcases m0 with _ | m0 <;> simp at b3

/-- **Who halts at a poll of a word** has read the word once, which reaches nothing, and is not answered by what the word holds in the end. -/
theorem Halts.poll (hh : W.Halts t i j a) {l : List Loc} {s : Strength Rd} {c : Cond} {u0 u1 : Val} (hr : (W.runs t)[i]? = some ⟨[[.acc ⟨l, .read s (.test c) u0⟩], [.acc ⟨l, .read s (.wait c) u1⟩]], []⟩) :
    (∃ r : W.E, W.H.ev r = .own t (t, i) 0 (.acc ⟨l, .read s (.test c) u0⟩) ∧ ∀ z, ¬W.H.BasePath r z) ∧ ∃ v, W.X.Holding (l.map k.byte) v ∧ c.eval v ≠ some true := by
  obtain ⟨m0, hs⟩ := hh.at_
  replace hs := (own_of hr).1 hs
  have hbl := hh.blocks
  obtain ⟨rfl, rfl⟩ : j = 1 ∧ a = ⟨l, .read s (.wait c) u1⟩ := by
    match j, m0, hs with
    | 0, 0, hs => simp at hs; subst hs; cases hbl
    | 0, n + 1, hs => simp at hs
    | 1, 0, hs => simp at hs; exact ⟨rfl, hs.symm⟩
    | 1, n + 1, hs => simp at hs
    | j + 2, _, hs => simp at hs
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr0⟩ := hh.before (j' := 0) (m := 0) Nat.one_pos ((own_of hr).2 rfl)
    refine ⟨r, hr0, fun z => no_path W.ha hr0 (fun b hp => ?_) (fun w hw => ?_) fun b hi => ?_⟩
    · obtain ⟨t', q, q', j1, j2, y1, y2, e1, e2, e3⟩ := hp
      rw [hr0] at e1; obtain ⟨rfl, rfl, rfl, rfl⟩ := Event.own.inj e1
      obtain ⟨n, m, rfl, hm⟩ := W.X.own_at e2
      have h1 := hh.last e2
      rw [show W.H.ro = _ from W.X.ro] at e3
      simp only [Prod.mk.injEq, true_and] at e3
      have : n = i ∧ j2 = 1 := by omega
      obtain ⟨rfl, rfl⟩ := this
      exact hh.absent hr rfl e2
    · obtain ⟨t', h1, h2⟩ := hw
      obtain rfl : k.th t = t' := by simpa [Exec.thOf, hr0] using h1
      obtain ⟨e, n, q, he⟩ := W.X.exit_of h2
      exact hh.no_exit he
    · cases hb : W.H.ev b with
      | init => simp [issueOf, hb] at hi
      | own => simp [issueOf, hb] at hi
      | unit i0 b0 =>
        obtain rfl : i0 = r := by simpa [issueOf, hb] using hi
        obtain ⟨t', n, u, m, r', b1, y, _, e1, e2, e3, -⟩ := W.X.unit_at hb
        rw [show W.X.H.ev i0 = _ from hr0] at e3
        obtain ⟨rfl, e4, -⟩ := Event.own.inj e3
        obtain rfl : i = n := by simpa using e4
        rw [show (W.X.all t)[i]? = _ from hr] at e1; cases e1
        simp at e2
  · obtain ⟨v, h1, h2⟩ := hh.fails
    refine ⟨v, h1, fun h => ?_⟩
    simp only [Op.withVal, Op.answers, h] at h2
    revert h2; decide

/-- What a poll's line records, and which numbers end it: those with which its loop does not go on. -/
theorem poll_rec (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hr : (W.runs t)[i]? = some rc) {sm : Strength Rd} {sp : Win} {w x y : Nat} {ad : Src Nat} {body : LoopBody Nat} (hl : line (W.pc t i) = (none, .spin sm sp w x ad body y true)) (hy : y ∈ x :: body.map (·.2.1))
    {v : Nat} {l : List Loc} (ha : (W.st t i).val (env k t) ad = some v) (hb : (env k t).bytes sp w w v = some l) :
    ∃ c u0 u1, rc = ⟨[[.acc ⟨l, .read sm (.test c) u0⟩], [.acc ⟨l, .read sm (.wait c) u1⟩]], []⟩ ∧ ∀ z s1, iter (env k t) (W.st t i) x body z = some s1 → s1.regs y = some 0 → c.eval (.num z) = some true := by
  obtain ⟨told, pick, h⟩ := (W.nx hr).step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v', g1, h⟩ := h
  rw [ha] at g1; cases g1
  replace h := bind_iff.1 h; obtain ⟨l, g2, h⟩ := h
  rw [hb] at g2; cases g2
  replace h := bind_iff.1 h; obtain ⟨c, g3, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  exact ⟨c, _, _, (Prod.mk.inj (Option.some.inj h)).1.symm, fun z s1 h1 h2 => by rw [Cond.loop_iter g3 hy z, h1, Option.bind_some, h2]; rfl⟩
end World
end Lachesis.MegaMoeEightGpus
