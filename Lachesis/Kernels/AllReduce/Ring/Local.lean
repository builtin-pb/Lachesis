import Kernels.AllReduce.Ring.Causal
import Kernels.AllReduce.Ring.Min
import Kernels.AllReduce.Ring.Read

/-! # Coherent access to one aligned word in one physical memory -/

namespace Lachesis.AllReduce.History.Slots
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (B : H.Slots)
  {r b j k l l' base base' : Nat} {x y : H.E}

theorem clear_size (hr : r < 8) (hx : B.clear j r b x) : j < C.rows.length := by
  obtain ⟨-,-,t,q,u,v,idx,-⟩ := B.clears hx
  have := H.contract.calls.2
  have := t.1.isLt
  unfold push at idx
  omega

theorem clear_phase (hr : r < 8) (hx : B.clear j r b x) : j%3 = (C.phase b + 1)%3 :=
  H.contract.due_phase (B.clear_size hr hx).le (B.clears hx).2.1

theorem writes (hr : r < 8) (hb : b < 3*C.size) (al : b%4 = 0)
    (e l) (hl : l ∈ globalBytes r b 4) (wr : H.X.Writes e) (hit : H.X.In e l) (ni : ¬H.X.IsInit e) :
    ∃ i, (B.word r b).Store i e := by
  obtain ⟨i,hi|hi⟩ := B.uses hr hb al hl (.inr wr) ni hit
  · exact ⟨i,hi⟩
  · exact ((B.read_op hi).2 wr).elim

/-- A clear must first read a number. An object would need an earlier
clear as its source, since all other writes are ordinary data. Local
launch order excludes later clears independently of any rank drift. -/
theorem marker (hr : r < 8) (hb : b < 3*C.size) (al : b%4 = 0)
    (hx : B.clear j r b x) : H.X.wv x = .num (2^31) := by
  induction j using Nat.strong_induction_on generalizing x with
  | ind j ih =>
    obtain ⟨-,-,t,q,u,v,-,he⟩ := B.clears hx
    apply Word.clear_value H.ok he (by decide)
    intro w l rf
    obtain ⟨wr,-,wl,xl⟩ := H.ok.wf.rf_wf _ _ _ rf
    rw [In,(B.erase hr hx).fp] at xl
    by_cases ini : H.X.IsInit w
    · exact globalBytes.initial_plain H.graph xl ini wl
    obtain ⟨k,hw|hw⟩ := B.writes hr hb al w l xl wr wl ini
    · obtain ⟨-,-,n,-,val,-⟩ := B.send_op hw
      rw [val]
      rfl
    rcases lt_trichotomy k j with lt | eq | gt
    · rw [ih k lt hw]
      rfl
    · subst k
      have co := H.ok.rmwAfterSource _ _ _ rf (B.clear_op hx).1
      exact (H.ok.wf.co_irrefl _ (B.clear_once hw hx ▸ co)).elim
    · exact (H.ok.not_cause_rf rf (B.owner hr hx hw gt).2).elim

private theorem Place.same (u : Place H r b l base x) (v : Place H r b l' base' y)
    (same : H.X.thOf x = H.X.thOf y) : l = l' := by
  obtain ⟨t,ht,idx⟩ := u.thread
  obtain ⟨w,hw,idw⟩ := v.thread
  obtain rfl := Option.some.inj (ht.symm.trans (same.trans hw))
  exact idx.symm.trans idw

private theorem near (hr : r < 8) (hx : B.read j r b x ∨ B.clear j r b x) :
    ∃ l, Place H r b l (C.buffer r r) x := by
  rcases hx with hx | hx
  · obtain ⟨_,_,l,-,p⟩ := B.poll hr hx
    exact ⟨l,p⟩
  · exact ⟨_,B.erase hr hx⟩

/-- A thread cannot multicast and poll the same word. The only possible
send meeting its own poll uses the ordinary buffer allocation. -/
private theorem mixed (hr : r < 8) (hx : B.send j r b x)
    (hy : B.read k r b y ∨ B.clear k r b y)
    (same : H.X.thOf x = H.X.thOf y) : H.X.address x = H.X.address y := by
  obtain ⟨s,a,l,u,p⟩ := B.post hr hx
  have hs := u.source
  rcases hy with hy | hy
  · obtain ⟨s',a',l',v,q⟩ := B.poll hr hy
    have idx := p.same q same
    have loc := v.receiver
    unfold push norm at loc
    unfold push at idx
    have raw := (u.unique H.contract v).2.trans (v.unicast hr (by omega))
    rw [p.address,q.address,ite_eq_left raw,show s = r by omega]
  · have idx := p.same (B.erase hr hy) same
    have := u.phase H.contract
    have := B.clear_phase hr hy
    unfold push at idx
    omega

private theorem kinds (hx : (B.word r b).Use x) :
    (∃ j, B.send j r b x) ∨ ∃ j, B.read j r b x ∨ B.clear j r b x := by
  obtain ⟨i,(hp|hc)|hr⟩ := hx
  · exact .inl ⟨i,hp⟩
  · exact .inr ⟨i,.inr hc⟩
  · exact .inr ⟨i,.inl hr⟩

theorem strong (hr : r < 8) : ∀ x y, (B.word r b).Use x → (B.word r b).Use y →
    H.X.MorallyStrong x y := by
  refine Word.strong_of_sys (W := B.word r b) (X := H.X) ?_ ?_
  · intro x hx
    rcases B.kinds hx with ⟨j,hx⟩ | ⟨j,hx⟩
    · obtain ⟨_,_,_,-,p⟩ := B.post hr hx
      exact ⟨p.fp,p.scope,p.generic⟩
    · obtain ⟨_,p⟩ := B.near hr hx
      exact ⟨p.fp,p.scope,p.generic⟩
  · intro x y hx hy same
    rcases B.kinds hx with ⟨j,hx⟩ | ⟨j,hx⟩ <;> rcases B.kinds hy with ⟨k,hy⟩ | ⟨k,hy⟩
    · obtain ⟨s,a,l,u,p⟩ := B.post hr hx
      obtain ⟨s',a',l',v,q⟩ := B.post hr hy
      obtain ⟨rfl,rfl⟩ := u.unique H.contract v
      exact p.address.trans q.address.symm
    · exact B.mixed hr hx hy same
    · exact (B.mixed hr hy hx same.symm).symm
    · obtain ⟨_,p⟩ := B.near hr hx
      obtain ⟨_,q⟩ := B.near hr hy
      exact p.address.trans q.address.symm

end Lachesis.AllReduce.History.Slots
