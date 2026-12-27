import Kernels.MoeDispatch.Exchange.Forwarded

/-! # Per-bank order on received counts

A clear in call j prepares call j+1. A copy in j uses the opposite
bank. Thus two writes to the same word with different stamps are
always in different calls. To compare across devices the flag sender
takes the copy forward, and the return exchange takes old uses back.
-/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {F : Flags H} {j s r x b k l a c : Nat} {e w : H.E}

theorem Clear.once (h : Clear H j s r w) (h' : Clear H j s r e) (hr : r < 8) : w = e := by
  obtain ⟨t,idx,ht,ev,P,pa,_,single⟩ := h
  obtain ⟨u,id',hu,ev',_⟩ := h'
  have ct := (H.prepare_dims t (by unfold launch at idx; omega)).1
  have cu := (H.prepare_dims u (by unfold launch at id'; omega)).1
  obtain rfl := AllReduce.thread_ext (t:=t) (u:=u) (idx.trans id'.symm) (by omega) (ht.trans hu.symm)
  exact AtStep.once ⟨_,ev⟩ ⟨_,ev'⟩ pa single

inductive Version (D : H.Sends) (s r x : Nat) (w : H.E) : Nat → Prop where
  | clear {j : Nat} (eq : (C.before+j+1)%2 = x%2) (h : Clear H j s r w) : Version D s r x w (2*j)
  | copy {j : Nat} (eq : (C.before+j)%2 = x%2) (h : Copy D j s r w) : Version D s r x w (2*j+1)

theorem Receipts.version (R : Receipts D F) (hr : r < 8) (hs : s < 8) (hb : b < 4)
    (wr : H.X.Writes w) (ni : ¬ H.X.IsInit w) (hit : H.X.In w (byte r (At.received x s+b))) :
    ∃ a, Version D s r x w a := by
  rcases R.writes hr hs hb wr ni hit with ⟨j,h⟩|⟨j,h⟩
  · exact ⟨_,.clear h.1 h.2⟩
  exact ⟨_,.copy h.1 h.2⟩

namespace Version

private def AtGrid (H : History S C) (j k r : Nat) (e : H.E) : Prop :=
  ∃ t : S.Thread, H.X.thOf e = some t ∧ t.1.val = launch j k r ∧
    H.X.Plain e ∧ H.X.proxy e = .generic

private theorem consumer (take : Taken H j r e) : ∃ k, (k = 2 ∨ k = 4) ∧ AtGrid H j k r e := by
  obtain ⟨t,th,idx|idx,plain,g⟩ := take
  · exact ⟨2,.inl rfl,t,th,idx,plain,g⟩
  exact ⟨4,.inr rfl,t,th,idx,plain,g⟩

private theorem prep (h : Clear H j s r e) : AtGrid H j 0 r e := by
  obtain ⟨t,idx,_,ev,_⟩ := h
  exact ⟨t,by simp [thOf,ev],idx,by simp [Plain,tcgen05,issueOf,ev],proxy_own ev⟩

private theorem send (K : Clock H) (hr : r < 8) (hs : s < 8)
    (h : Copy D j s r e) : AtGrid H j 1 s e := by
  obtain ⟨t,_,_,idx,ev,_⟩ := h.store K hs hr
  exact ⟨t,by simp [thOf,ev],idx,by simp [Plain,tcgen05,issueOf,ev],proxy_own ev⟩

private theorem local_order (hr : r < 8) (h : AtGrid H j a r w) (g : AtGrid H k c r e)
    (ha : a < 6) (hc : c < 6) (lt : j < k) :
    w ≠ e ∧ H.X.Cause w e := by
  obtain ⟨t,ht,it,_⟩ := h
  obtain ⟨u,hu,iu,plain,gen⟩ := g
  unfold launch at it iu
  exact ⟨H.prior_ne ht hu (by omega),
    H.stream_cause ht hu (by omega) (by omega) (.inl (by omega)) plain gen⟩

variable (R : Receipts D F)
include R

private theorem later_dispatch (hr : r < 8) (hs : s < 8)
    (h : AtGrid H j a r w) (g : Copy D k s r e) (ha : a < 5) (lt : j < k) :
    w ≠ e ∧ H.X.Cause w e := by
  obtain ⟨t,ht,it,_,gw⟩ := h
  obtain ⟨u,hu,iu,plain,ge⟩ := send R.clock hr hs g
  unfold launch at it iu
  have ne := H.prior_ne ht hu (by omega)
  exact ⟨ne,.inl (R.fences.reuse (j:=j) hr hs ht (by omega) (by unfold launch; omega)
    hu (by omega) (by unfold launch; omega) plain gw ge ne)⟩

private theorem later_local (hr : r < 8) (hs : s < 8)
    (h : Copy D j s r w) (g : AtGrid H k c r e)
    (hc : c < 6) (lt : j < k ∨ j = k ∧ 1 < c) :
    w ≠ e ∧ H.X.Cause w e := by
  obtain ⟨t,ht,it,_,gw⟩ := send R.clock hr hs h
  obtain ⟨u,hu,iu,plain,ge⟩ := g
  unfold launch at it iu
  have ne := H.prior_ne ht hu (by omega)
  exact ⟨ne,.inl (R.fences.delivered hs hr (R.published hr hs h) hu
    (by omega) (by unfold launch; omega) plain gw ge ne)⟩

theorem earlier (hr : r < 8) (hs : s < 8)
    (h : Version D s r x w a) (g : Version D s r x e c) (lt : a < c) :
    w ≠ e ∧ H.X.Cause w e := by
  cases h with
  | clear _ h =>
    cases g with
    | clear _ g => exact local_order hr (prep h) (prep g) (by decide) (by decide) (by omega)
    | copy _ g => exact later_dispatch R hr hs (prep h) g (by decide) (by omega)
  | copy _ h =>
    cases g with
    | clear _ g => exact later_local R hr hs h (prep g) (by decide) (.inl (by omega))
    | copy _ g =>
      exact local_order hs (send R.clock hr hs h) (send R.clock hr hs g)
        (by decide) (by decide) (by omega)

theorem once (hr : r < 8) (hs : s < 8)
    (h : Version D s r x w a) (g : Version D s r x e c) (eq : a = c) : w = e := by
  cases h with
  | @clear i _ h =>
    cases g with
    | @clear j _ g =>
      obtain rfl : i = j := by omega
      exact h.once g hr
    | copy => omega
  | @copy i _ h =>
    cases g with
    | clear => omega
    | @copy j _ g =>
      obtain rfl : i = j := by omega
      exact h.once g R.election hs hr

theorem before_read (hr : r < 8) (hs : s < 8) (h : Version D s r x w a)
    (par : (C.before+j)%2 = x%2) (g : Taken H j r e) (le : a ≤ 2*j+1) :
    w ≠ e ∧ H.X.Cause w e := by
  obtain ⟨_,p,taken⟩ := consumer g
  cases h with
  | clear _ h => exact local_order hr (prep h) taken (by decide) (by omega) (by omega)
  | copy _ h => exact later_local R hr hs h taken (by omega) (by omega)

theorem after_read (hr : r < 8) (hs : s < 8) (h : Version D s r x w a)
    (g : Taken H j r e) (lt : 2*j+1 < a) : H.X.Cause e w := by
  obtain ⟨_,p,taken⟩ := consumer g
  cases h with
  | clear _ h => exact (local_order hr taken (prep h) (by omega) (by decide) (by omega)).2
  | copy _ h => exact (later_dispatch R hr hs taken h (by omega) (by omega)).2

end Version
end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.Version.earlier
#print axioms Lachesis.Dispatch.Exchange.Version.before_read
