import Kernels.AllReduce.Ring.Route

/-! # System scope and proxy addresses of the three kinds of access -/

namespace Lachesis.AllReduce.History.Slots
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    {r b j a s l base : Nat} {x y : H.E}

structure Place (H : History S C) (r b l base : Nat) (x : H.E) : Prop where
  thread : ∃ t : S.Thread, H.X.thOf x = some t ∧ t.1.val = l
  launch : H.X.launchAt x = l
  fp : H.X.fp x = globalBytes r b 4
  address : H.X.address x = some base
  scope : H.X.scope? x = some .sys
  generic : H.X.proxy x = .generic
  plain : H.X.Plain x
  grid : l%16 < 8 → H.PastGrid x

private theorem place {t : S.Thread} {q k op}
    (he : H.X.ev x = .own t q k (.acc ⟨heapBytes t.1.val a b 4,op⟩))
    (mem : S.launches[t.1].memory a = r)
    (addr : S.host.address (heapBytes t.1.val a b 4) = some base)
    (sys : op.scope? = some .sys) (ordinary : H.X.tcgen05 x = false)
    (past : t.1.val%16 < 8 → H.PastGrid x) :
    Place H r b t.1.val base x := by
  have sc : H.X.scope? x = some .sys := by simp [scope?,acc?,he,sys]
  refine ⟨⟨t,by simp [thOf,he],rfl⟩, H.own_launch he, H.heap_own he mem, ?_, sc,
    proxy_thread he (.inr (.inl ?_)), ?_, past⟩
  · rw [address_own he]
    exact addr
  · simp [Exec.strong,sc]
  · simp [Plain,ordinary,issueOf,he]

private theorem unicast (hr : r < 8) {t : S.Thread} {q k op}
    (he : H.X.ev x = .own t q k (.acc ⟨heapBytes t.1.val r b 4,op⟩))
    (sys : op.scope? = some .sys) (ordinary : H.X.tcgen05 x = false) (past : t.1.val%16 < 8 → H.PastGrid x) :
    Place H r b t.1.val (C.buffer (t.1.val%8) r) x := by
  have buf := (H.contract.call t.1).buffers_at (H.admits t.1) hr
  exact place he buf.memory (heapBytes.address buf (by decide)) sys ordinary past

variable (B : H.Slots)

theorem post (hr : r < 8) (h : B.send j r b x) :
    ∃ s a l, Route C j r b s a l ∧
      Place H r b (push j s) (if a = r then C.buffer s r else C.group s) x := by
  obtain ⟨past,t,q,k,a,s,l,v,u,idx,he,-⟩ := B.sends h
  have hs := u.source
  have rank : t.1.val%8 = s := by unfold push at idx; omega
  refine ⟨s,a,l,u,?_⟩
  rw [←idx]
  rcases u.allocation with rfl | rfl
  · rw [ite_eq_left rfl, ←rank]
    exact unicast hr he rfl (by simp [tcgen05,he]) (fun _ => past)
  · rw [ite_eq_right (by omega), ←rank]
    have launch := H.contract.call t.1
    have mem := launch.multicast.2 _ hr
    rw [launch.length] at mem
    exact place he mem (heapBytes.multicast launch hr (by decide)) rfl (by simp [tcgen05,he]) (fun _ => past)

theorem poll (hr : r < 8) (h : B.read j r b x) :
    ∃ s a l, Route C j r b s a l ∧ Place H r b l (C.buffer r r) x := by
  obtain ⟨t,q,k,a,s,u,v,route,he,past⟩ := B.reads h
  have rank : t.1.val%8 = r := by
    have := route.receiver
    unfold push norm at this
    omega
  have p := unicast hr he rfl (by simp [tcgen05,he]) past
  rw [rank] at p
  exact ⟨s,a,_,route,p⟩

theorem erase (hr : r < 8) (h : B.clear j r b x) :
    Place H r b (push j r) (C.buffer r r) x := by
  obtain ⟨past,-,t,q,k,v,idx,he⟩ := B.clears h
  have rank : t.1.val%8 = r := by unfold push at idx; omega
  have p := unicast hr he rfl (by simp [tcgen05,he]) (fun _ => past)
  rwa [rank,idx] at p

theorem send_op (h : B.send j r b x) : H.X.Writes x ∧ ¬H.X.IsInit x ∧
    ∃ v < 2^32, H.X.wv x = .num v ∧ v ≠ 2^31 := by
  obtain ⟨-,t,q,k,a,s,l,v,-,-,he,small,full⟩ := B.sends h
  exact ⟨by rw [Writes,acc?,he]; rfl, by simp [IsInit,he],
    v,small,by rw [wv,acc?,he]; rfl,full⟩

theorem read_op (h : B.read j r b x) : H.X.Reads x ∧ ¬H.X.Writes x := by
  obtain ⟨t,q,k,a,s,u,v,-,he,-⟩ := B.reads h
  exact ⟨by rw [Exec.Reads,acc?,he]; rfl, by rw [Writes,acc?,he]; exact Bool.false_ne_true⟩

theorem clear_op (h : B.clear j r b x) : H.X.Writes x ∧ H.X.Reads x := by
  obtain ⟨-,-,t,q,k,v,-,he⟩ := B.clears h
  exact ⟨by rw [Writes,acc?,he]; rfl, by rw [Exec.Reads,acc?,he]; rfl⟩

end Lachesis.AllReduce.History.Slots
