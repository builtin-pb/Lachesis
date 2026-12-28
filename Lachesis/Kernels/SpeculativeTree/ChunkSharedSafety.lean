import Kernels.SpeculativeTree.ChunkCell

/-! # Shared bytes have exactly one writer per even phase

Consecutive uses of the warp leaders' scratch words alternate store
and gather phases. The intervening barrier orders even the reads of a
previous plane with the later stores. -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t u : S.Thread} {s g w p : Nat} {a e : H.E}

theorem Put.unique (ok : Through H t.1.val) (x : Put H a t s) (y : Put H e u s) (ov : H.X.Overlap a e) : a = e := by
  obtain ⟨l,ha,he⟩ := ov
  rw [In,x.fp] at ha
  rw [In,y.fp] at he
  obtain ⟨hk,hc,hw⟩ := same_word ha he
  have := x.leader
  have := y.leader
  obtain rfl : t = u := AllReduce.thread_ext (congrArg Fin.val hk) hc (by omega)
  obtain ⟨pos,inj,_,valid,_⟩ := H.graph
  have one {b : H.E} (h : Put H b t s) :
      pos b = .own t (storeAt (calls (t.1.val/3)) t s) 0 0 := by
    obtain ⟨_,ev⟩ := h.ev
    obtain ⟨i,j,eq,hn,ho⟩ := Prog.own_name valid ev
    obtain rfl : i = storeAt (calls (t.1.val/3)) t s := (Prod.mk.inj eq.symm).2
    cases j with
    | zero => exact hn
    | succ j =>
      let Q := view H t h.grid
      have cut := ok rfl Q ev (.inr (.inr ⟨_,rfl,.inl (smem_local _ _ _)⟩))
      have seen := Q.walk.path.record (Trace.mem_events.mpr
        (.inr (.inr (.inr (.inr (.inl ⟨h.leader,s,h.slot,rfl,rfl⟩))))))
      rw [ownAt,Q.lane.agree _ cut,seen.2.2] at ho
      simp [stored,writeVec] at ho
  exact inj ((one x).trans (one y).symm)

theorem Put.before (ok : Through H t.1.val) (x : Put H a t s) (y : Put H e u p)
    (ov : H.X.Overlap a e) (lt : s < p) : H.X.Cause a e := by
  obtain ⟨l,ha,he⟩ := ov
  rw [In,x.fp] at ha
  rw [In,y.fp] at he
  obtain ⟨hk,hc,hw⟩ := same_word ha he
  have same : smem t (t.2.2.val/32) = smem u (u.2.2.val/32) := by rw [smem,smem,congrArg Fin.val hk,hc,hw]
  obtain ⟨_,hx⟩ := x.ev
  obtain ⟨_,hy⟩ := y.ev
  obtain ⟨ph,nobar⟩ := x.phase ok
  have qh := (y.phase (by rw [← hk]; exact ok)).1
  exact H.bar_cause hx hy hk hc (by omega) nobar (ad:=by simp [address,hx,hy,Ev.fp,same])

theorem Put.order (ok : Through H t.1.val) (x : Put H a t s) (y : Get H e u p g w)
    (ov : H.X.Overlap a e) :
    (s ≤ p → H.X.Cause a e) ∧ (p < s → H.X.Cause e a) := by
  obtain ⟨l,ha,he⟩ := ov
  rw [In,x.fp] at ha
  rw [In,y.fp] at he
  obtain ⟨hk,hc,hw⟩ := same_word ha he
  have same : smem t (t.2.2.val/32) = smem u w := by rw [smem,smem,congrArg Fin.val hk,hc,hw]
  obtain ⟨_,hx⟩ := x.ev
  obtain ⟨_,hy⟩ := y.ev
  obtain ⟨ph,nobar⟩ := x.phase ok
  obtain ⟨qh,no⟩ := y.phase (by rw [← hk]; exact ok)
  constructor
  · intro h
    exact H.bar_cause hx hy hk hc (by omega) nobar (ad:=by simp [address,hx,hy,Ev.fp,same])
  · intro h
    exact H.bar_cause hy hx hk.symm hc.symm (by omega) no (ad:=by simp [address,hx,hy,Ev.fp,same])

theorem Get.source (ok : Through H t.1.val) (y : Get H e t s g w) :
    let u := member t (32*w)
    ∃ b, Put H b u s ∧ H.X.fp b = H.X.fp e ∧
      H.X.wv b = .num ((blockTrace H t y.grid (32*w)).subtotal s % 2^32) := by
  intro u
  have hu : u.2.2.val = 32*w := member_val H y.grid (by have := y.bound; omega)
  have leader : u.2.2.val%32 = 0 := by omega
  have lane : u.2.2.val/32 = w := by omega
  let Q := view H u y.grid
  obtain ⟨_,he⟩ := y.ev
  have ph := (y.phase ok).1
  obtain ⟨p,no⟩ := store_phase (calls (u.1.val/3)) leader y.slot
  obtain ⟨cut,all⟩ := Q.prior (u:=t) (m:=2*s) ok rfl rfl he (by omega) (by simp [tcgen05,he]) p no
  have at_ := Q.walk.path.record (Trace.mem_events.mpr
    (.inr (.inr (.inr (.inr (.inl ⟨leader,s,y.slot,rfl,rfl⟩))))))
  obtain ⟨b,hb⟩ := all (k:=0) (j:=0)
    (x:=.acc ⟨smem u (u.2.2.val/32),.write .weak (Q.d.subtotal s % 2^32)⟩)
    (by rw [ownAt,Q.lane.agree _ cut,at_.2.2]; rfl)
  have put : Put H b u s := ⟨y.grid,leader,y.slot,_,hb⟩
  refine ⟨b,put,?_,?_⟩
  · rw [put.fp,y.fp,lane]; rfl
  · rw [wv,acc?,hb]; rfl

theorem put_of {κ c b : Nat} {nm : String} (ok : Through H κ) (hk : κ%3 = 1)
    (ni : ¬H.X.IsInit e) (wr : H.X.Writes e)
    (hl : H.X.In e (some κ,.byte nm (some (c,none)) b)) :
    ∃ t : S.Thread, ∃ s, t.1.val = κ ∧ Put H e t s := by
  rcases cell ok hk ni (.inr wr) hl with h | ⟨_,_,_,_,_,p⟩
  · exact h
  exact (p.not_write wr).elim

theorem get_of {κ c b : Nat} {nm : String} (ok : Through H κ) (hk : κ%3 = 1)
    (ni : ¬H.X.IsInit e) (rd : H.X.Reads e)
    (hl : H.X.In e (some κ,.byte nm (some (c,none)) b)) :
    ∃ t : S.Thread, ∃ s g w, t.1.val = κ ∧ Get H e t s g w := by
  rcases cell ok hk ni (.inl rd) hl with ⟨_,_,_,p⟩ | h
  · exact (p.not_read rd).elim
  exact h

theorem shared_safe {κ : Nat} (ok : Through H κ) (hk : κ%3 = 1)
    (c : Nat) (nm : String) (b : Nat) :
    ¬H.X.RaceAt (some κ,.byte nm (some (c,none)) b) ∧
      H.X.FedAt (some κ,.byte nm (some (c,none)) b) := by
  constructor
  · rintro ⟨a,e,wa,mem,na,ne,ha,he,diff,weak,ab,ba,_⟩
    obtain ⟨t,s,rfl,x⟩ := put_of ok hk na wa ha
    rcases cell ok hk ne mem he with ⟨u,p,hu,y⟩|⟨u,p,g,w,hu,y⟩
    · rcases lt_trichotomy s p with h|rfl|h
      · exact ab (x.before ok y ⟨_,ha,he⟩ h)
      · exact ne_of_conflict wa na diff weak (x.unique ok y ⟨_,ha,he⟩)
      · exact ba (y.before (hu.symm ▸ ok) x ⟨_,he,ha⟩ h)
    · rcases le_or_gt s p with h|h
      · exact ab ((x.order ok y ⟨_,ha,he⟩).1 h)
      · exact ba ((x.order ok y ⟨_,ha,he⟩).2 h)
  intro e a rd ne _ he wa ha
  by_cases na : H.X.IsInit a
  · obtain ⟨t,s,g,w,rfl,y⟩ := get_of ok hk ne rd he
    obtain ⟨f,p,fp,_⟩ := y.source ok
    have hf := show H.X.In f (some t.1.val,.byte nm (some (c,none)) b) by rw [In,fp]; exact he
    have cause := (p.order (t:=member t (32*w)) ok y ⟨_,hf,he⟩).1 le_rfl
    obtain ⟨_,ef⟩ := p.ev
    have wf : H.X.Writes f := by unfold Exec.Writes Exec.acc?; rw [ef]; rfl
    have ne' : f ≠ e := by intro h; exact y.not_write (h ▸ wf)
    exact .inr (.inr ⟨f,wf,hf,H.ok.wf.co_init a f na wf ⟨_,ha,hf⟩
      (fun eq => not_init_own ef (eq ▸ na)),ne',cause⟩)
  obtain ⟨_,_,_,p⟩ := put_of ok hk na wa ha
  obtain ⟨v,ev⟩ := p.ev
  exact .inl ⟨v,by rw [wv,acc?,ev]; rfl⟩

end Lachesis.SpeculativeTree.Chunk
#print axioms Lachesis.SpeculativeTree.Chunk.shared_safe
