import Kernels.MoeDispatch.Done.Word

/-! # The zero written before the first increment

The leader clears done before the prepare meeting. All eight lanes
clear a sent counter afterwards. The dispatch grid wait covers the
entire preparation, even if the dependent launch started earlier.
-/

namespace Lachesis.Dispatch
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {j r q o i k : Nat} {w : Wr} {e f : H.E}

theorem Reset.put (h : Reset H j r o e) (hr : r < 8) {b} (hb : b < 4) :
    puts H.X e r (o+b) (bits 0 (8*b) 8) := by
  obtain ⟨t,i,k,_,_,ev⟩ := h
  exact History.put_word hr hb ev

theorem Reset.facts (h : Reset H j r o e) (hr : r < 8) :
    H.X.Writes e ∧ ¬H.X.IsInit e ∧ H.X.fp e = globalBytes r o 4 ∧ H.X.wv e = .num 0 := by
  obtain ⟨t,i,k,_,_,ev⟩ := h
  exact ⟨by simp [Writes,acc?,ev,Op.writes],not_init_own ev,
    H.heap_own ev (H.buffers_at t.1 hr).memory,by rw [wv,acc?,ev]; rfl⟩

namespace CounterWord
variable (B : CounterWord H r o w)
include B

private theorem place : 4 ≤ o ∧ o < 40 := by
  rcases B.layout with rfl|⟨q,hq,rfl⟩
  · decide
  unfold At.sent
  omega

private theorem position (h : Reset H j r o e) :
    ∃ t : S.Thread, t.1.val = launch j 0 r ∧ t.2.2.val = (o-8)/4 ∧
      let i := if o = At.done then entry t.1.val + 19
        else Prepare.joinAt (entry t.1.val) t.2.2.val+7
      AtStep H t i 0 e ∧ ∃ P : H.Prefix t (fun _ => True), P.Aligned ∧
        ∃ x, (P.recd i).own[0]? = some [x] := by
  obtain ⟨t,i,k,it,h,ev⟩ := h
  have ho := B.place
  have off {a b op} (other : H.X.ev e = .own t (t,i) k
      (.acc ⟨heapBytes t.1.val a b 4,op⟩)) : o = b := by
    have eq := congrArg (fun x => x.fp[0]?) (Ev.acc.inj
      (Event.own.inj (ev.symm.trans other)).2.2.2)
    simp [AllReduce.heapBytes] at eq
    exact eq.2
  cases h with
  | previous _ _ _ _ _ _ he | advance _ _ _ _ _ _ he | phase _ _ _ _ _ he =>
    have := off he
    omega
  | received _ _ _ _ _ he =>
    have h := off he
    unfold At.received at h
    omega
  | done pa p zero hi hk _ he =>
    obtain rfl := off he
    subst i k
    refine ⟨t,it,zero,?_⟩
    simp only [ite_true]
    exact ⟨⟨_,he⟩,_,pa,_,by rw [p.done zero]; rfl⟩
  | sent pa p hi hk _ he =>
    obtain rfl := off he
    subst i k
    have diff : At.sent t.2.2.val ≠ At.done := by unfold At.sent At.done; omega
    refine ⟨t,it,by unfold At.sent; omega,?_⟩
    simp only [ite_eq_right diff]
    exact ⟨⟨_,he⟩,_,pa,_,by rw [p.sent]; rfl⟩

theorem once (he : Reset H j r o e) (hf : Reset H j r o f) : e = f := by
  have hr := B.rank
  obtain ⟨t,it,ut,h,_,pa,_,one⟩ := B.position he
  obtain ⟨u,iu,uu,g,_⟩ := B.position hf
  have bt := (H.prepare_dims t (by unfold launch at it; omega)).1
  have bu := (H.prepare_dims u (by unfold launch at iu; omega)).1
  obtain rfl := thread_ext (it.trans iu.symm) (by omega) (ut.trans uu.symm)
  exact h.once g pa one

theorem reset (hj : j < C.count)
    (ended : ∀ t : S.Thread, t.1.val = launch j 0 r → ∃ q k e, H.X.ev e = .own t q k .exit) :
    ∃ e, Reset H j r o e := by
  have hr := B.rank
  have ho := B.place
  obtain ⟨t,it,_,u⟩ := H.contract.lane hj (s := 0) (by decide) hr (x := 0) (u := (o-8)/4)
    (by change 0 < 1; decide) (by change (o-8)/4 < 8; omega)
  have tk : t.1.val/8%6 = 0 := by unfold launch at it; omega
  have rt : t.1.val%8 = r := by unfold launch at it; omega
  obtain ⟨P,pa⟩ := B.plans t tk
  obtain ⟨p⟩ := Prepare.trace P tk
  have store {i : Nat} (before : i < Prepare.joinAt (entry t.1.val) t.2.2.val+19)
      (eq : P.recd i = writeVec (heapVec t.1.val (t.1.val%8) o 4 1) .weak 4 [0]) :
      ∃ e, Reset H j r o e := by
    obtain ⟨e,ev⟩ := History.Prefix.precedes_exit pa (ended t it) p.walk (i := i) (b := 0)
      (z := .acc ⟨heapBytes t.1.val (t.1.val%8) o 4,.write .weak 0⟩)
      (by omega) (fun cut => by rw [ownAt,P.agree _ cut,eq]; rfl)
    have he := ev
    rw [rt] at he
    refine ⟨e,t,i,0,it,Prepare.access tk pa p ⟨⟨_,ev⟩,?_⟩,he⟩
    exact ⟨byte r (o+0),by rw [In,H.heap_own he (H.buffers_at t.1 hr).memory]; exact List.mem_of_getElem? (AllReduce.globalBytes.get (by decide : 0 < 4)),
      by rw [H.graph.space]; rfl⟩
  rcases B.layout with rfl|⟨q,hq,rfl⟩
  · have h0 : t.2.2.val = 0 := u
    exact store (by simp [Prepare.joinAt,h0,Site.prepareBarrier]) (p.done h0)
  · have eq : t.2.2.val = q := by unfold At.sent at u; omega
    apply store (i := Prepare.joinAt (entry t.1.val) t.2.2.val+7) (by omega)
    rw [← eq]
    exact p.sent

end CounterWord
end Lachesis.Dispatch
