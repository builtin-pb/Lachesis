import Kernels.AllReduce.Ring.Initial
import Kernels.MoeDispatch.Done.Order

/-! # The numerical meaning of a counter, even in an unfinished call

An increment whose sources are all outside this call's increments reads
the prepare store on every byte. For the others the immediately preceding
increment supplies all four bytes. This turns the number returned by
the atom into the count of its coherence predecessors.
-/

namespace Lachesis.Dispatch.CounterWord
open Front Exec Classical
variable {S : Launches} {C : Calls} {H : History S C}
    {j r o : Nat} {w : Wr} {e f : H.E} (B : CounterWord H r o w)
include B

theorem counted (j : Nat) : H.X.CountedOver (globalBytes r o 4) (adds H j r o w) := by
  constructor
  · intro h
    have := congrArg List.length h
    simp at this
  · intro x l wr hl hit
    obtain ⟨b,hb,rfl⟩ := AllReduce.globalBytes.mem.mp hl
    by_cases init : H.X.IsInit x
    · left
      intro a ha
      obtain ⟨_,wa,fp,ni⟩ := (mem_adds.mp ha).facts B.rank
      exact H.ok.wf.co_init _ _ init wa ⟨_,hit,by rw [In,fp]; exact List.mem_of_getElem? (AllReduce.globalBytes.get hb)⟩
        (fun h => ni (h ▸ init))
    have separate {k s} (hs : s ≤ 1) (here : LocalOp H k r s x)
        (ne : 2*k+s ≠ 2*j+1) :
        (∀ a ∈ adds H j r o w, H.X.co x a) ∨ ∀ a ∈ adds H j r o w, H.X.co a x := by
      rcases ne.lt_or_gt with lt|gt
      · left
        intro a ha
        have add := mem_adds.mp ha
        obtain ⟨_,wa,fp,_⟩ := add.facts B.rank
        obtain ⟨diff,cause⟩ := here.earlier add.localOp B.rank hs le_rfl lt
        exact H.ok.co_of_cause wr wa ⟨_,hit,by rw [In,fp]; exact List.mem_of_getElem? (AllReduce.globalBytes.get hb)⟩ diff cause
      right
      intro a ha
      have add := mem_adds.mp ha
      obtain ⟨_,wa,fp,_⟩ := add.facts B.rank
      obtain ⟨diff,cause⟩ := add.localOp.earlier here B.rank le_rfl hs gt
      exact H.ok.co_of_cause wa wr ⟨_,by rw [In,fp]; exact List.mem_of_getElem? (AllReduce.globalBytes.get hb),hit⟩ diff cause
    rcases B.writes hb wr init hit with ⟨k,reset⟩|⟨k,add⟩
    · exact (separate (by decide) reset.localOp (by omega)).imp_right Or.inr
    by_cases eq : k = j
    · subst k
      exact .inr (.inl (mem_adds.mpr add))
    exact (separate le_rfl add.localOp (by omega)).imp_right Or.inr
  · exact fun _ h => (mem_adds.mp h).facts B.rank
  · exact fun _ a _ b => ((mem_adds.mp a).strong (mem_adds.mp b)).atomic
  exact ⟨8,AllReduce.globalBytes.eight H.graph⟩

private theorem first (he : e ∈ adds H j r o w)
    (old : ∀ l f, H.X.rf f l e → f ∉ adds H j r o w) : H.X.rv e = .num 0 := by
  have add := mem_adds.mp he
  obtain ⟨x,zero⟩ := B.reset_before add.localOp
  obtain ⟨wx,nx,fx,vx⟩ := zero.facts B.rank
  obtain ⟨rd,_,fe,_⟩ := add.facts B.rank
  obtain ⟨ne,cause⟩ := zero.localOp.earlier add.localOp B.rank (by decide) le_rfl (by omega)
  rw [← vx]
  refine H.ok.rv_eq rd ?_ (fx.trans fe.symm) (.inr ⟨0,8,vx,?_,?_⟩)
  · intro l hl
    obtain ⟨f,rf⟩ := H.ok.wf.rf_total _ _ rd hl
    obtain ⟨wf,_,hf,_⟩ := H.ok.wf.rf_wf _ _ _ rf
    have hx : H.X.In x l := by rwa [In,fx,←fe]
    have nf : ¬H.X.IsInit f := fun init => H.ok.no_read_init rf init wx hx nx ne cause
    have other {k s} (hs : s ≤ 1) (here : LocalOp H k r s f) (diff : j ≠ k) : False := by
      rcases diff.lt_or_gt with lt|gt
      · exact H.ok.not_cause_rf rf (add.localOp.earlier here B.rank le_rfl hs (by omega)).2
      obtain ⟨before,edge⟩ := here.earlier zero.localOp B.rank hs (by decide) (by omega)
      exact H.ok.no_read_overwritten rf wx hx before.symm ne cause
        (H.ok.co_of_cause wf wx ⟨l,hf,hx⟩ before edge)
    rw [In,fe] at hl
    obtain ⟨b,hb,rfl⟩ := AllReduce.globalBytes.mem.mp hl
    rcases B.writes hb wf nf hf with ⟨k,reset⟩|⟨k,inc⟩
    · by_cases eq : j = k
      · subst k
        rwa [B.once zero reset]
      exact (other (by decide) reset.localOp eq).elim
    by_cases eq : j = k
    · subst k
      exact (old _ _ rf (mem_adds.mpr inc)).elim
    exact (other le_rfl inc.localOp eq).elim
  · rw [fe]; exact AllReduce.globalBytes.eight H.graph
  rw [fe,AllReduce.globalBytes.length]
  decide

theorem value (h : Increment H j r o w e) :
    H.X.rv e = .num (ticket H j r o w e % 2^32) ∧
    H.X.wv e = .num ((ticket H j r o w e + 1) % 2^32) := by
  have wid : ((globalBytes r o 4).map fun l => (H.X.space l).bits).sum = 32 := by
    rw [width_sum (AllReduce.globalBytes.eight H.graph),AllReduce.globalBytes.length]
  have step (a) (ha : a ∈ adds H j r o w) (rv : H.X.rv a = .num (ticket H j r o w a % 2^32)) :
      H.X.wv a = .num ((ticket H j r o w a+1)%2^32) := by
    obtain ⟨t,i,v,_,_,ev⟩ := mem_adds.mp ha
    obtain rfl : v = .num (ticket H j r o w a % 2^32) := by simpa [Exec.rv,acc?,ev,Op.rv?] using rv
    simp only [wv,acc?,ev,Op.mapR,Upd.eval]
    change Val.num ((((ticket H j r o w a % 2^32) % 2^32 + 1) % 2^32) % 2^32) = _
    rw [Nat.mod_mod,Nat.mod_mod,Nat.mod_add_mod]
  have read := CountedOver.count H.ok (B.counted j)
    (P := fun A v => v = .num (A.card % 2^32))
    (fun A v eq => ⟨_,eq,by rw [wid]; exact Nat.mod_lt _ (by decide)⟩)
    (fun a ha old => by rw [B.first ha old]; rfl)
    (fun a ha v => by
      have ni : a ∉ (adds H j r o w).filter (H.X.co · a) :=
        fun m => H.ok.wf.co_irrefl a (Finset.mem_filter.mp m).2
      rw [Finset.card_insert_of_notMem ni]
      exact step a ha v)
  exact ⟨read e (mem_adds.mpr h),step e (mem_adds.mpr h) (read e (mem_adds.mpr h))⟩

theorem ticket_inj (a : Increment H j r o w e) (b : Increment H j r o w f)
    (eq : ticket H j r o w e = ticket H j r o w f) : e = f :=
  CountedOver.card_inj H.ok (B.counted j) (mem_adds.mpr a) (mem_adds.mpr b) eq

theorem ticket_surj {x : Nat} (hx : x < (adds H j r o w).card) :
    ∃ e, Increment H j r o w e ∧ ticket H j r o w e = x := by
  obtain ⟨a,h,t⟩ := CountedOver.card_surj H.ok (B.counted j) hx
  exact ⟨a,mem_adds.mp h,t⟩

end Lachesis.Dispatch.CounterWord
