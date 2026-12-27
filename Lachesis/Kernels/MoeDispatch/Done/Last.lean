import Kernels.MoeDispatch.Done.Values

/-! # Last store through a call, including a counter with zero increments -/

namespace Lachesis.Dispatch.CounterWord
open Front Exec Classical
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {j r o i k : Nat} {w : Wr} {e f z : H.E} (B : CounterWord H r o w)
include B

theorem earlier_ticket (a : Increment H j r o w e) (b : Increment H j r o w f)
    (end_ : ticket H j r o w f + 1 = (adds H j r o w).card) : e = f ∨ H.X.co e f := by
  have x := mem_adds.mpr a
  have y := mem_adds.mpr b
  rcases CountedOver.compare H.ok (B.counted j) x y with co|eq|bad
  · exact .inr co
  · exact .inl eq
  have gt : ticket H j r o w f < ticket H j r o w e :=
    CountedOver.increasing H.ok (B.counted j) y x bad
  have := a.ticket_lt
  omega

private theorem latest (hz : Reset H j r o z) :
    ∃ x, (Reset H j r o x ∨ Increment H j r o w x) ∧
      H.X.Writes x ∧ ¬H.X.IsInit x ∧ H.X.fp x = globalBytes r o 4 ∧
      H.X.wv x = .num ((adds H j r o w).card % 2^32) ∧
      ∀ b < 4, ∀ f, H.X.Writes f → ¬H.X.IsInit f → H.X.In f (byte r (o+b)) →
        H.X.launchAt f < 48*(j+1) → f = x ∨ H.X.co f x := by
  have choose : ∃ x, (Reset H j r o x ∨ Increment H j r o w x) ∧
      H.X.wv x = .num ((adds H j r o w).card % 2^32) ∧
      ∀ f, Increment H j r o w f → f = x ∨ H.X.co f x := by
    rcases Nat.eq_zero_or_pos (adds H j r o w).card with eq|lt
    · refine ⟨z,.inl hz,?_,?_⟩
      · rw [eq]; exact (hz.facts B.rank).2.2.2
      intro f h
      have := h.ticket_lt
      omega
    obtain ⟨x,h,eq⟩ := B.ticket_surj
      (show (adds H j r o w).card-1 < (adds H j r o w).card by omega)
    refine ⟨x,.inr h,?_,fun _ a => B.earlier_ticket a h (by omega)⟩
    rw [(B.value h).2,eq,Nat.sub_add_cancel lt]
  obtain ⟨x,hx,val,last⟩ := choose
  have info : H.X.Writes x ∧ ¬H.X.IsInit x ∧ H.X.fp x = globalBytes r o 4 ∧
      ∃ s ≤ 1, LocalOp H j r s x := by
    rcases hx with h|h
    · obtain ⟨wr,ni,fp,_⟩ := h.facts B.rank
      exact ⟨wr,ni,fp,0,by decide,h.localOp⟩
    obtain ⟨_,wr,fp,ni⟩ := h.facts B.rank
    exact ⟨wr,ni,fp,1,le_rfl,h.localOp⟩
  obtain ⟨wr,ni,fp,s,hs,pos⟩ := info
  refine ⟨x,hx,wr,ni,fp,val,?_⟩
  intro b hb f wf nf hit le
  have before {m n} (a : LocalOp H m r n f) (c : LocalOp H j r s x)
      (hn : n ≤ 1) (lt : 2*m+n < 2*j+s) : H.X.co f x := by
    obtain ⟨diff,cause⟩ := a.earlier c B.rank hn hs lt
    exact H.ok.co_of_cause wf wr ⟨_,hit,by rw [In,fp]; exact List.mem_of_getElem? (AllReduce.globalBytes.get hb)⟩ diff cause
  rcases B.writes hb wf nf hit with ⟨m,h⟩|⟨m,h⟩
  · rw [h.localOp.launched,launch] at le
    by_cases past : m < j
    · exact .inr (before h.localOp pos (by decide) (by omega))
    obtain rfl : m = j := by omega
    rcases hx with reset|inc
    · exact .inl (B.once h reset)
    have : s = 1 := by have eq := pos.launched.symm.trans inc.localOp.launched; unfold launch at eq; omega
    exact .inr (before h.localOp pos (by decide) (by omega))
  rw [h.localOp.launched,launch] at le
  by_cases past : m < j
  · exact .inr (before h.localOp pos le_rfl (by omega))
  obtain rfl : m = j := by omega
  exact last f h

theorem leaves (hj : j < C.count)
    (exits : ∀ t : S.Thread, t.1.val = launch j 0 r → ∃ q k e, H.X.ev e = .own t q k .exit) :
    Dispatch.leaves H.X j r o ((adds H j r o w).card % 2^32) := by
  obtain ⟨_,zero⟩ := B.reset hj exits
  obtain ⟨x,hx,wr,ni,fp,val,last⟩ := B.latest zero
  have hr := B.rank
  intro b hb
  have pos : (H.X.fp x)[b]? = some (byte r (o+b)) := by rw [fp]; exact AllReduce.globalBytes.get hb
  refine ⟨x,⟨wr,b,pos,by rw [val]; rfl⟩,.inr ?_,?_⟩
  · rcases hx with h|h <;> rw [h.localOp.launched,launch] <;> omega
  intro f hit limit co
  have wf := (H.ok.wf.co_wf _ _ co).2.1
  apply H.ok.co_cycle co
  by_cases init : H.X.IsInit f
  · exact H.ok.wf.co_init _ _ init wr ⟨_,hit,List.mem_of_getElem? pos⟩ (fun h => ni (h ▸ init))
  exact (last b hb f wf init hit (limit.resolve_left init)).resolve_left
    (fun eq => H.ok.wf.co_irrefl x (eq ▸ co))

theorem read {v : Val}
    (idx : t.1.val = launch j 1 r)
    (ev : H.X.ev e = .own t (t,i) k
      (.acc ⟨heapBytes t.1.val r o 4,.read .weak .ret v⟩)) (past : H.PastGrid e)
    (all : ∀ a, Increment H j r o w a → H.X.Cause a e) :
    v = .num ((adds H j r o w).card % 2^32) := by
  have rd := LocalOp.read idx ev past
  obtain ⟨z,zero⟩ := B.reset_before rd
  obtain ⟨x,hx,wr,ni,fp,val,last⟩ := B.latest zero
  have fe := H.heap_own ev (H.buffers_at t.1 B.rank).memory
  have re : H.X.Reads e := by simp [Reads,acc?,ev,Op.reads]
  have ne : x ≠ e := by rintro rfl; simp [Writes,acc?,ev,Op.writes] at wr
  have cause : H.X.Cause x e := by
    rcases hx with h|h
    · exact (h.localOp.earlier rd B.rank (by decide) le_rfl (by omega)).2
    exact all _ h
  have source (l) (hl : H.X.In e l) : H.X.rf x l e := by
    obtain ⟨f,rf⟩ := H.ok.wf.rf_total _ _ re hl
    obtain ⟨wf,_,hf,_⟩ := H.ok.wf.rf_wf _ _ _ rf
    have hit : H.X.In x l := by rwa [In,fp,←fe]
    have nf : ¬H.X.IsInit f := fun init => H.ok.no_read_init rf init wr hit ni ne cause
    rw [In,fe] at hl
    obtain ⟨b,hb,rfl⟩ := AllReduce.globalBytes.mem.mp hl
    have before : H.X.launchAt f < 48*(j+1) := by
      by_contra! late
      have hr := B.rank
      apply H.ok.not_cause_rf rf
      rcases B.writes hb wf nf hf with ⟨m,h⟩|⟨m,h⟩ <;>
        rw [h.localOp.launched,launch] at late <;>
        exact (rd.earlier h.localOp hr le_rfl (by decide) (by omega)).2
    rcases last b hb f wf nf hf before with eq|co
    · rwa [←eq]
    exact (H.ok.no_read_overwritten rf wr hit (fun eq => H.ok.wf.co_irrefl f (eq ▸ co)) ne cause co).elim
  have reply := H.ok.rv_eq re source (fp.trans fe.symm) (.inr ⟨_,8,val,
    by rw [fe]; exact AllReduce.globalBytes.eight H.graph,
    by rw [fe,AllReduce.globalBytes.length]; exact Nat.mod_lt _ (by decide)⟩)
  simpa [rv,acc?,ev,Op.rv?] using reply.trans val

end Lachesis.Dispatch.CounterWord
#print axioms Lachesis.Dispatch.CounterWord.leaves
#print axioms Lachesis.Dispatch.CounterWord.read
