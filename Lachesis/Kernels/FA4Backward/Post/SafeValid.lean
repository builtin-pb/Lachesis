import Kernels.FA4Backward.Post.SafeLocation
import Kernels.FA4Backward.Post.SafeWait
import Kernels.FA4Backward.Pre.SafeValid

/-! # Validity for all three converter launches

Warp counters and CTA barrier state are different kinds of object.
The former use the counted-word invariant. For the latter BarWord
establishes that each update meets the form of the active phase. -/

namespace Lachesis.Backward.Post
open Front Setup Script Exec
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S} {x : Grad}
    {e : H.E} {i k j m : Nat} {u : Told} {y : Ev Place}

private theorem cta_valid (h : Active D x t) (ok : H.Sound) (who : H.X.thOf e = some t)
    (ni : ¬H.X.IsInit e) (slot : m = 1 ∨ x = .q ∧ m = 2)
    (hi : H.X.In e (ctaWord t x m)) : SimpleAccess H e := by
  have hw := h.word ok slot
  obtain ⟨u,_,action⟩ := hw.acc _ hi ni
  have rd : H.X.Reads e := by
    rcases action with arr|⟨_,wait⟩
    · exact (BarWord.arr_ev arr).1
    exact (BarWord.wait_ev wait).1
  apply SimpleAccess.assemble (h.isThread ok who) (h.placed ok who)
  · intro _ op mem
    obtain ⟨s,val,form⟩ := hw.rv_bar H.ok rd hi
    rcases action with ⟨_,_,_,ev⟩|⟨_,_,_,_,ev⟩
    · simp [acc?,ev,rv] at mem val
      subst op
      simp [Op.defined,val,Upd.eval,BarState.arrive,form]
    simp [acc?,ev,rv] at mem val
    subst op
    simp [Op.defined,val,Cond.eval]
  · rcases action with ⟨_,_,_,ev⟩|⟨_,_,_,_,ev⟩ <;> simp [mbUpdate,upd?,acc?,ev]
  · intro wr
    obtain ⟨s,wv,_⟩ := hw.wv_bar H.ok wr hi
    rw [wv]; rfl
  exact fun _ nr => (nr rd).elim

private theorem cta_or_warp {b : Lachesis.Access Place Empty .thread}
    (mem : Ev.acc b ∈ (syncAt t x m u).own.flatten) :
    (some t.1.val,Loc.meet (block t) (warp t) full m) ∈ b.fp ∨ ctaWord t x m ∈ b.fp := by
  unfold syncAt barRecord at mem
  dsimp only at mem
  split at mem
  · simp [syncEvs,meetEv,barEvs] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> simp [ctaWord,shuffle_slot,bar_slot]
  simp [meetEv] at mem

private theorem sync_valid (h : Active D x t) (ok : H.Sound)
    (who : H.X.thOf e = some t) (ev : H.X.ev e = .own t (t,i) k y)
    (slot : m = 1 ∨ x = .q ∧ m = 2)
    (mem : y ∈ (syncAt t x m u).own.flatten) : SimpleAccess H e := by
  have placed := h.placed ok who
  cases y with
  | acc b =>
    rcases cta_or_warp mem with warpHit|ctaHit
    · have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone
          (some t.1.val,.meet (block t) (warp t) full m) := inferInstance
      refine SimpleAccess.counter (h.isThread ok who) placed ?_ (h.counted ok m)
      rw [In,fp_own ev]
      exact lone.mem.mpr warpHit
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone
        (ctaWord t x m) := inferInstance
    apply cta_valid h ok who (not_init_own ev) slot
    rw [In,fp_own ev]
    exact lone.mem.mpr ctaHit
  | _ => exact SimpleAccess.direct D placed ev (by intro a; nofun)


theorem valid (D : Setup S) (x : Grad) (ok : H.Sound) (k : (H.X.ctaOf e).1 = launchId x)
    (ni : ¬H.X.IsInit e) : SimpleAccess H e := by
  obtain ⟨t,who,atT⟩ := H.issuer ni
  have h : Active D x t := ⟨atT.symm.trans k⟩
  have placed := h.placed ok who
  obtain ⟨i,k,j,y,ev,atJ⟩ := H.thread_event who (h.isThread ok who)
  obtain ⟨r,hr,hy⟩ := Option.bind_eq_some_iff.mp atJ
  have mem := Script.member hy
  obtain ⟨_,seen⟩ := (control D x ok).logged D (simulate h) h.launch
  rcases seen hr ⟨_,_,_,ev⟩ with quiet|⟨a,m,shape,_⟩
  · exact SimpleAccess.direct D placed ev (Direct.quiet quiet mem)
  change Shape D x t a m r at shape
  rcases shape.split mem with d|⟨_,met⟩
  · exact SimpleAccess.direct D placed ev d
  unfold meeting at met
  split at met
  · obtain ⟨_,rfl⟩ := met
    exact SimpleAccess.shuffle D placed ev hy (h.counted ok m)
  obtain ⟨slot,u,rfl⟩ := met
  exact sync_valid h ok who ev slot (u:=u) mem

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.valid
