import Kernels.SparseAttention.CancelContact

/-! # Initialization and isolation of the scheduler's two words -/

namespace Lachesis.SparseAttention.CLC.Clock
open Front Shield Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {t u : Thread k} {H : History k d}
  {start : Thread k → Nat} {C : Clock H start} {i j n p m c : Nat} {a q e z : H.E}
  {b : Bool} {y : Ev Loc}

theorem Fresh.unique (h : C.Fresh t i z b) (h' : C.Fresh u j e b)
    (hc : t.1.val = u.1.val) : z = e := by
  obtain ⟨rfl,rfl⟩ := C.one (Fin.ext hc) (H.past_of h.ev) (H.past_of h'.ev)
    h.pre h'.pre h.rec_ h'.rec_
  exact one_own h.ev h'.ev h.rec_ ⟨_,rfl⟩

theorem Fresh.fp (h : C.Fresh t i z b) : H.X.fp z = mb t.1 (offset b) := by
  simp [Exec.fp,h.ev,Ev.fp]

theorem Fresh.path (h : C.Fresh t i z b) (hc : t.1.val = u.1.val)
    (hi : C.Site u j) (he : H.X.ev e = .own u (u,j) p y) (ht : H.X.tcgen05 e = false) :
    H.X.BasePath z e := by
  obtain ⟨v,m,w,hv,hl,hr,hw,hp⟩ := C.path hi.le he ht b
  obtain rfl := h.unique (u := v) (j := m) (e := w) ⟨hl,hr,hw⟩ (by rw [hv,hc])
  exact hp

theorem Seat.obj (h : C.Seat t i n e b p) : H.X.obj e := by
  cases h with
  | pledge _ _ h | note _ _ h => simp [Exec.obj,Exec.acc?,h,arrival,Op.obj,Upd.obj]
  | signal _ _ _ h => simp [Exec.obj,Exec.acc?,h,Access.signal,Op.obj,Upd.obj]

def OnWord (C : Clock H start) (b : Bool) (t : Thread k) (i : Nat) (e : H.E) :=
  C.Fresh t i e b ∨ (∃ n p, C.Seat t i n e b p) ∨
    ∃ n v, C.Due t i b n ∧
      (H.X.ev e = .own t (t,i) 0 (tested t.1 (offset b) n v) ∨
       H.X.ev e = .own t (t,i) 1 (waited t.1 (offset b) n v))

theorem on_word (C : Clock H start) (hi : ¬H.X.IsInit e)
    (ha : H.X.Writes e ∨ H.X.obj e ∨ H.X.blocks e)
    (hp : offset b ≤ p ∧ p < offset b+8) (hl : H.X.In e (sm c p)) :
    ∃ (t : Thread k) (i : Nat), t.1.val = c ∧ C.OnWord b t i e := by
  have hpc : Protected p := by cases b <;> simp only [offset] at hp <;> exact .inl (by omega)
  obtain ⟨t,i,h⟩ := C.contact hi ha hpc hl
  have key {b' : Bool} (hf : H.X.fp e = mb t.1 (offset b')) : t.1.val = c ∧ b' = b := by
    rw [Exec.In,hf,mb,mem_word] at hl
    refine ⟨hl.1.symm,?_⟩
    cases b <;> cases b' <;> first | rfl | simp only [offset] at hp hl; omega
  have no (hf : H.X.fp e = smBytesAt t.1 230688 16) : False := by
    rw [Exec.In,hf,mem_word] at hl
    cases b <;> simp only [offset] at hp <;> omega
  cases h with
  | init h =>
    obtain ⟨hc,rfl⟩ := key h.fp
    exact ⟨t,i,hc,.inl h⟩
  | seat h =>
    obtain ⟨hc,rfl⟩ := key h.fp
    exact ⟨t,i,hc,.inr (.inl ⟨_,_,h⟩)⟩
  | @look b' n v h he =>
    obtain ⟨hc,rfl⟩ := key (b' := b') (by simp [Exec.fp,he,tested,Ev.fp])
    exact ⟨t,i,hc,.inr (.inr ⟨n,v,h,.inl he⟩)⟩
  | @wait b' n v h he =>
    obtain ⟨hc,rfl⟩ := key (b' := b') (by simp [Exec.fp,he,waited,Ev.fp])
    exact ⟨t,i,hc,.inr (.inr ⟨n,v,h,.inr he⟩)⟩
  | tell _ _ he => exact (no (by simp [Exec.fp,he,loaded,Ev.fp])).elim
  | put _ _ _ he => exact (no (by simp [Exec.fp,he,asked])).elim

private theorem initial_word (active : (C.plan c).Active b) :
    ∃ (t : Thread k) (i : Nat) (z : H.E), t.1.val = c ∧ C.Fresh t i z b := by
  obtain ⟨t,i,he,site,e,p,y,h,h0⟩ :
      ∃ (t : Thread k) (i : Nat), t.1.val = c ∧ C.Site t i ∧
        ∃ e p y, H.X.ev e = .own t (t,i) p y ∧ H.X.tcgen05 e = false := by
    obtain ⟨e,⟨_,_,t,i,hc,h⟩ | ⟨_,t,i,v,hc,d,he⟩⟩ := active
    · obtain ⟨hs,e,_,h0,ht,_⟩ := h.source
      exact ⟨_,_,hc,hs,_,_,_,h0,ht⟩
    exact ⟨_,_,hc,d.site,_,_,_,he,by simp [tcgen05,he,waited]⟩
  obtain ⟨u,j,z,hc,hl,hr,hz,_⟩ := C.path site.le h h0 b
  exact ⟨u,j,z,by rw [hc,he],hl,hr,hz⟩

set_option maxHeartbeats 700000 in
theorem Fresh.word (hz : C.Fresh u j z b) (hc : u.1.val = c) :
    (C.plan c).Word H.X b z := by
  have hfp := hz.fp
  rw [hc] at hfp
  have mem : H.X.In z (sm c (offset b)) := by
    rw [Exec.In,hfp,mb,mem_word]; exact ⟨rfl,le_rfl,by omega⟩
  have same {a : H.E} (h : H.X.fp a = mb c (offset b)) : H.X.SameFp a z :=
    fun l => by rw [Exec.In,Exec.In,h,hfp]
  have arr {a : H.E} (h : (C.plan c).Arr b a) : H.X.SameFp a z := by
    obtain ⟨_,_,t,i,ht,h⟩ := h
    exact same (by rw [h.fp,ht])
  have reader {e : H.E} (hr : H.X.Reads e) (ho : H.X.obj e ∨ H.X.blocks e)
      (hf : H.X.SameFp e z) (hi : ¬H.X.IsInit e) : H.X.Cause z e ∧ H.X.obj e := by
    obtain ⟨t,i,ht,h | ⟨n,p,h⟩ | ⟨n,v,h,he|he⟩⟩ :=
      C.on_word (b := b) hi (.inr ho) ⟨le_rfl,by omega⟩ ((hf _).2 mem)
    · simp [Exec.Reads,Exec.acc?,h.ev,Op.reads] at hr
    · have hob := h.obj
      refine ⟨?_,hob⟩
      cases h with
      | pledge _ h he | note _ h he =>
        exact H.ok.base_cause (hz.path (hc.trans ht.symm) h.toSite he (by simp [tcgen05,he,arrival]))
          (proxy_own hz.ev nofun) (proxy_own he (by simp [arrival]))
      | signal _ h hs he =>
        exact .inr (.inr (.inr ⟨⟨_,_,_,_,_,hz.ev⟩,hob,_,by simp [issueOf,he],
          BasePath.reach (hz.path (hc.trans ht.symm) h.toSite hs
            (by simp [tcgen05,hs,AsyncOp.tcgen05,AsyncOp.committed]))⟩))
    · exact ⟨H.ok.base_cause (hz.path (hc.trans ht.symm) h.site he (by simp [tcgen05,he,tested]))
        (proxy_own hz.ev nofun) (proxy_own he (by simp [tested])),
        by simp [Exec.obj,Exec.acc?,he,tested,Op.obj,Cond.obj]⟩
    · exact ⟨H.ok.base_cause (hz.path (hc.trans ht.symm) h.site he (by simp [tcgen05,he,waited]))
        (proxy_own hz.ev nofun) (proxy_own he (by simp [waited])),
        by simp [Exec.obj,Exec.acc?,he,waited,Op.obj,Cond.obj]⟩
  refine ⟨⟨_,mem⟩,by simp [Writes,Exec.acc?,hz.ev,Op.writes],
    by simp [Reads,Exec.acc?,hz.ev,Op.reads],?_,?_,
    fun _ _ hr ho hf hi => .inr (reader hr ho hf hi).1,fun _ h => arr h,?_,?_⟩
  · change _ = (mode b).state 0 ∅
    cases b <;> simp [wv,hz.ev,Exec.acc?,MbState.fresh,count,mode,Mode.state,Mode.came,Mode.debt,Mode.brought]
  · intro a _ hw ov
    by_cases hi : H.X.IsInit a
    · exact .inl ⟨hi, by rintro ⟨_,_,h⟩; rw [hz.ev] at h; cases h⟩
    right
    obtain ⟨l,hl,hz'⟩ := ov
    rw [Exec.In,hfp,mb,smBytesAt,List.mem_map] at hz'
    obtain ⟨p,hp,rfl⟩ := hz'
    rw [List.mem_range] at hp
    obtain ⟨t,i,ht,h | ⟨n,p,h⟩ | ⟨n,v,_,he | he⟩⟩ :=
      C.on_word (b := b) hi (.inl hw) (p := offset b+p) (by omega) hl
    · exact .inl (h.unique hz (ht.trans hc.symm))
    · exact .inr ⟨_,_,_,_,ht,h⟩
    · simp [Writes,Exec.acc?,he,tested,Op.writes] at hw
    · simp [Writes,Exec.acc?,he,waited,Op.writes] at hw
  · rintro q ⟨_,t,i,v,ht,_,h⟩
    exact same (by simp [Exec.fp,h,waited,Ev.fp,ht])
  · rintro a ha e _ hr ho hf hi
    have ha' := arr ha
    obtain ⟨_,_,_,_,_,h⟩ := ha
    exact .inr ⟨h.obj,(reader hr ho hf hi).2,fun l => (ha' l).trans (hf l).symm⟩

theorem word (active : (C.plan c).Active b) : ∃ z, (C.plan c).Word H.X b z := by
  obtain ⟨u,j,z,hc,hz⟩ := initial_word active
  exact ⟨z,hz.word hc⟩

end Lachesis.SparseAttention.CLC.Clock
