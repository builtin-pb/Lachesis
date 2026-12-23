import Proofs.Snapshot.Fp8Gemm.Accum.Lead

/-! # The four waits after the last visit

They continue the visits' count: the `n`-th asks for what the wait before visit `last+1+n` would. -/
namespace Lachesis.Gemm.Accum
open Front Project Flow Reader Iterations Relay Prologue

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
trace_registers leave from text in program.body at 1025 => 1027 with [713,715,24] => [856,713,715]
private theorem skip : program.body[1027]? = some (some (856,true),.bra 1062) := by by_reduction
private theorem single : Interval.check ⟨0,1060,[]⟩ program.body := by by_reduction
theorem poll_sites : ∀ n : Fin 4, ∃ d a q x, waits n = [.disp a 32 0,q,.reg 861] ∧ program.body[1033+9*n.val]? =
    some (none,.waitLoop .relaxed .cluster d (.disp a 32 0) .parity q [] x false (some (.reg 861))) ∧ x = d := by
  intro n; fin_cases n
  · exact ⟨862,860,.reg 713,_,rfl,by by_reduction,rfl⟩
  · exact ⟨871,870,.reg 867,_,rfl,by by_reduction,rfl⟩
  · exact ⟨880,879,.reg 876,_,rfl,by by_reduction,rfl⟩
  exact ⟨889,888,.reg 885,_,rfl,by by_reduction,rfl⟩
end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {t : Thread ℓ} {k : Nat} {n : Fin 4} {win : Nat → Nat → Fin 32}
  (w : Mma.Worker v win t)
local notation "X" => v.run t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
include w

theorem exits : (X).reach (v.head t ((v.book t).last+1)) 1025 [(713,some (bit false ((v.book t).last+1))),(715,some (slot ((v.book t).last+1))),(24,some 0)] := by
  intro live
  have start := (v.lower t _).trans live
  obtain ⟨_,s,_⟩ := v.turns t w.role start
  refine ⟨s.visits.exit live,?_⟩
  obtain ⟨z,_,path,out,_⟩ := Mma.visits v (Mma.current v w.role w.seen w.lead le_rfl)
  obtain ⟨q,eq,atQ,le,before⟩ := v.boundary t w.role le_rfl start
  have same : z = q := by
    rcases lt_trichotomy z q with lt|e|gt
    · exact ((before z path.le lt (by omega)).ne (path.endAt (by omega))).elim
    · exact e
    exact ((path.inside le gt (by omega)).2.ne (atQ (by omega))).elim
  subst same
  have regs := (out (by omega)).2
  obtain ⟨g,o,site,_,frame⟩ := ((X).step (List.getElem?_eq_getElem (show z < (runs t).length by omega))).frame
  change program.body[_]? = _ at site
  rw [atQ (by omega)] at site
  cases site.symm.trans (backedge .mma)
  rw [eq]
  refine ⟨(frame _ (by simp [Instr.dsts])).trans regs.2.2.2.2.2.1,
    (frame _ (by simp [Instr.dsts])).trans regs.2.2.2.2.2.2.2.1,(frame _ (by simp [Instr.dsts])).trans regs.2.1,trivial⟩

/-- The `n`-th wait after the last visit comes after every visit and asks what the wait before visit `last+1+n` would. -/
theorem tail_poll (pos : v.entry t ≤ k) (live : k ≤ (runs t).length) (pc : ((X).st k).pc = 1033+9*n.val) :
    v.head t ((v.book t).last+1) ≤ k ∧ Polls (runs t) k .relaxed .cluster (bytes t.1 (272+8*slot (((v.book t).last+1)+n)) 8) ((((v.book t).last+1)+n)/4%2 == 0) := by
  obtain ⟨_,s,_⟩ := v.turns t w.role (pos.trans live)
  have after := s.past live (show 1024 < _ by omega)
  refine ⟨after,?_⟩
  obtain ⟨q,path,test⟩ := Calculation.move (X) (v.start t) leave_ok (exits w) (ws := [(856,some 0),(713,some (bit false ((v.book t).last+1))),
    (715,some (slot ((v.book t).last+1)))]) (by rw [leave_formula]; rfl)
  have enter : (X).reach (q+1) 1028 [(713,some (bit false ((v.book t).last+1))),(715,some (slot ((v.book t).last+1)))] := (X).jump_over (v.start t) skip test
  have low := h.rank_lt t.1
  obtain ⟨ok,first,last,none,gap⟩ := ending_ok
  have fix := fixed (t := t) h false (d := 715) (d' := 713) ((slot_lt ((v.book t).last+1)).trans (by decide)) (bit_lt false ((v.book t).last+1))
  obtain ⟨e,im⟩ := v.slice t fix ok (by rwa [first,last]) (by rwa [first]) (ending_in t.2 ((v.book t).last+1) R)
    (by simp [Slice.Fragment.Supplied,none])
  have walk := path.join (test.cross enter (by decide))
  have lo : q+1 ≤ k := by
    by_contra! lt
    have := (walk.inside after lt live).2; omega
  have hi : k ≤ e := by
    by_contra! lt
    have atE := im.walk.endAt (lt.le.trans live)
    have := (X).past_head single (k := e) (by omega) lt.le live; omega
  have vals := im.read fix (config h) (ending_wait t.2 ((v.book t).last+1) low n) lo hi live pc
  obtain ⟨d,a',q',x,regs,site,rfl⟩ := poll_sites n
  rw [regs] at vals
  rw [← pc] at site
  have bar := h.barrier (u := t.1) (t := t.2) layout .here (off := 272+8*slot (((v.book t).last+1)+n))
    (by have := slot_lt (((v.book t).last+1)+n); omega) (by omega)
  refine polls (Trace.atWait (v.start t) live site vals ⟨_,bar⟩).2 bar ?_
  refine Bool.eq_iff_iff.mpr ?_
  simp only [Phase.odd,bit,Rotation.lap,Rotation.bit,Bool.not_false,ite_true,beq_iff_eq]
  omega

end Lachesis.Gemm.Accum
