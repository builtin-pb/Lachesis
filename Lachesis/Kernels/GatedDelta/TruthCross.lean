import Kernels.GatedDelta.TruthTile
import Proofs.Kit.Warp.Order

/-! # A warp's barrier orders what lanes did before it and do after it -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000


section
variable {ℓ : KLaunch} {d : KDecoded} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i k c w μ m n : Nat}
/-- `Warp.ordered` for runs that may have stopped. -/
theorem ordered' (hd : Apart ℓ d) (hr : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) (hx : (ℓ.prog d).ExecutesUpTo runs G) (ha : G.Admitted)
    {a b z : E} {r r' k' v v'}
    (he : G.ev a = .own u r k (.acc ⟨[.meet c w μ m],
      .rmw (.strong (.relaxed, .release) .cta) .rendezvousArrive none v⟩))
    (hb : G.ev b = .own t r' k' (.acc ⟨[.meet c w μ m], .read (.strong .acquire .cta) (.wait (.reached n)) v'⟩))
    (hcta : u.1 = t.1) (hz : G.Arrival (.meet c w μ m) z) (hrf : G.rf z (.meet c w μ m) b)
    (hco : a = z ∨ G.co a z) : G.BasePath a b := by
  classical
  have hC := meet_counted hd hr hx c w μ m
  obtain ⟨A, hA⟩ : ∃ A : Finset E, ∀ a, a ∈ A ↔ G.Arrival (.meet c w μ m) a :=
    ⟨(hx.finite_own (Q := G.Arrival (.meet c w μ m)) fun a ⟨th, r, k, s, u, he⟩ =>
      ⟨th, r, k, _, he⟩).toFinset, fun _ => by simp⟩
  have hfp : G.CountedFp [.meet c w μ m] A := Exec.CountedFp.of_word ha
    (fun w hw hl => (hC.writes hw hl).imp_right (hA w).2) fun a ha => by
      obtain ⟨_, _, _, _, u, he⟩ := (hA a).1 ha
      exact ⟨_, _, _, _, _, u, he, rfl, fun v => by cases v <;> simp [Upd.eval]⟩
  have hms : G.MorallyStrong a b := by
    have hcta' : G.ctaOf a = G.ctaOf b := by rw [hx.own_cta he, hx.own_cta hb]; exact congrArg Fin.val hcta
    exact Exec.MorallyStrong.of_cta he hb hcta' rfl rfl
  have hz' : G.AtomicWith z b := by
    obtain ⟨_, _, _, _, _, he'⟩ := hz
    exact Exec.AtomicWith.of_obj he' hb rfl rfl
  have hne : a ≠ b := by rintro rfl; rw [he] at hb; cases hb
  have hhop : G.ReadsFrom z b ∧ G.AtomicWith z b := ⟨.of_lone hrf fun l' hl' => by simpa [Exec.In, Exec.fp_own hb, Ev.fp] using hl', hz'⟩
  have hobs : Relation.TransGen (fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b) a b := by
    rcases hco with rfl | hco
    · exact .single hhop
    · exact .tail (hfp.chain ha a ((hA a).2 ⟨_, _, _, _, _, he⟩) z ((hA z).2 hz) hco) hhop
  have hs : G.Sync a b := Exec.Sync.of_obs (.inr ⟨hobs, hms⟩)
    (by simp [Exec.rel, Exec.acc?, he, Op.rel])
    (Exec.heads_own hb rfl (by simp [Op.query]))
    (by simp [Exec.acq, Exec.acc?, hb, Op.acq]) hms hne
  exact hs.base (Exec.not_restrictedFence_acc he) (Exec.not_restrictedFence_acc hb)

end

variable {k : KLaunch} {d : KDecoded} (H : History k d) {t u : Thread k} {i j m n : Nat} {r s : Rec}

namespace History

/-- What a warp's barrier records. -/
theorem bar_form (hr : (H.runs t)[i]? = some r) (hb : line (H.st t i).pc = (none, .barWarp (.imm full))) :
    ∃ u : Told, r = Tree.meetRecord t (H.st t i).meets (H.st t i).pc 0 true true [] true u := by
  have T := H.st_tape t
  have hc := T.fetch H.setup hr
  have hs := srcs_some (fun x => T.some_ H.setup hr (x := x)) (e := env k d t)
  have hn := T.next hr
  rw [hb] at hc hs
  have e : ∀ u v, Instr.step (env k d t) (H.st t i) u v (.barWarp (.imm full)) = meetStep (env k d t) (H.st t i) (.barWarp (.imm full)) 0 true u v [] (some (H.st t i)) := by
    intro u v
    simp only [Instr.step, TState.val, Option.bind_eq_bind, Option.bind_some]
    rw [show (guard (full % 2 ^ 32 = full) : Option Unit) = some () by rfl]; rfl
  rcases hn with hv | hn
  · obtain ⟨u, v, hst⟩ := Flow.took hc rfl hv
    rw [e] at hst
    exact ⟨u, (Walk.meet_result H.setup (b := []) ⟨rfl, rfl, fun _ _ h => by simp at h, trivial⟩ (by rfl) hst).1⟩
  · exfalso
    have can : Can (env k d t) (H.st t i) (.barWarp (.imm full)) := ⟨.all, .all, by simp only [e]; exact Walk.meet_can (by rfl)⟩
    obtain ⟨_, _, hz⟩ := can.valid hc rfl
    exact hn.noStep.2 _ _ hz

/-- **A warp's barrier**: where lane `t` has passed it, what each lane did before its own arrival comes before what `t` does after. -/
theorem crosses (hr : (H.runs t)[i]? = some r) (hb : line (H.st t i).pc = (none, .barWarp (.imm full))) (hf : r.fails = false) (hh : H.Here t i)
    (hc : u.1 = t.1) (hw : wp u = wp t) :
    ∃ j s, (H.runs u)[j]? = some s ∧ (H.st u j).meets = (H.st t i).meets ∧ H.Past u j ∧ (∃ l o ins, MeetR s l o ins) ∧ ((H.st u j).pc = (H.st t i).pc →
      ∃ a e x y, H.X.ev a = .own u (u, j) 0 (.acc x) ∧ H.X.ev e = .own t (t, i) 1 (.acc y) ∧ H.X.tcgen05 a = false ∧ H.X.tcgen05 e = false ∧ H.X.BasePath a e) := by
  have single : d.paired = false := by rw [H.setup.program]; rfl
  have mask : ∀ q : Fin 32, full.testBit q = true := by decide
  obtain ⟨w, rfl⟩ := H.bar_form hr hb
  obtain ⟨h1, -, -, h4⟩ := Tree.meetRecord_ok hf
  obtain ⟨e, he⟩ := hh i le_rfl (p := 1) (q := 0) (by rw [own_at hr]; exact Tree.meetRecord_wait h1)
  have wait := he
  rw [← H.setup.peers t] at wait
  obtain ⟨z, hz, hrf, a, hJ, hco⟩ := Warp.joined (.unpaired single) H.issued.1 H.graph H.covered H.ok wait (u := u) (by rw [hc]) hw (mask _)
  obtain ⟨j, p, sm, y, ha, q, o, ins, hm⟩ := id hJ
  obtain ⟨s, hs, hx⟩ := H.got hm
  refine ⟨j, s, hs, (Loc.meet.inj (H.offer hs hx).1).2.2.2.symm, H.past_of ha, ⟨_, _, _, hx⟩, fun hpc => ?_⟩
  obtain ⟨w', rfl⟩ := H.bar_form hs (by rw [hpc]; exact hb)
  obtain ⟨i', q', e1, hq⟩ := H.own ha
  cases e1
  rw [own_at hs] at hq
  have : p = 0 ∧ sm = .strong (.relaxed, .release) .cta := by
    unfold Tree.meetRecord at hq
    split at hq
    · rcases p with _ | _ | p <;> rcases q' with _ | _ | q' <;> simp [Tree.met] at hq
      exact ⟨rfl, hq.2.1.symm⟩
    · rcases p with _ | _ | p <;> rcases q' with _ | q' <;> simp at hq
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨a, e, _, _, ha, he, by simp [Exec.tcgen05, ha], by simp [Exec.tcgen05, he], ordered' (.unpaired single) H.issued.1 H.graph H.ok ha he hc hz hrf hco⟩

end History
end Lachesis.GatedDelta
