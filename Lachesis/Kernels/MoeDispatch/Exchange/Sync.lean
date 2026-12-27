import Kernels.MoeDispatch.Exchange.Answer

/-! # One remote edge in each direction per pair

Dispatch publishes through a system release fence followed by a relaxed
store. Combine publishes through a release store. In both cases the
receiver uses a relaxed loop and a system acquire fence.
-/

namespace Lachesis.Dispatch.Exchange.Flags
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (F : Flags H)
    {i s r : Nat} {w e f g : H.E} {u t : S.Thread} {q k p m}

private theorem sync (hs : s < 8) (hr : r < 8) (hw : F.sent i s r w) (he : F.poll i s r e)
    (rel : H.X.RelPattern f w) (sc : H.X.scope? f = some .sys)
    (proxy : H.X.proxy f = .generic) (unrestricted : ¬H.X.IsRestrictedFence f)
    (hg : H.X.ev g = .own u q k (.fence (.thread .acquire .sys))) (po : H.X.po e g) :
    H.X.BasePath f g := by
  obtain ⟨_,_,_,_,_,ev⟩ := F.polls he
  have acq : H.X.AcqPattern e g := by
    refine ⟨?_,by rw [Exec.acq,hg]; rfl,.inr ⟨?_,po,.inl (by simp [Reads,acc?,hg])⟩⟩
    · rw [HeadsAcquire,acc?,ev]
      exact ⟨_,rfl,rfl,fun _ => rfl⟩
    · rw [Exec.strong,scope?,ev,acc?,ev]
      rfl
  have pair : H.X.MorallyStrong f g := by
    have scope : H.X.scope? g = some .sys := by rw [scope?,hg]
    refine ⟨.inr ⟨by simp [ScopeIncludes,sc],by simp [ScopeIncludes,scope]⟩,
      proxy.trans (proxy_own hg).symm,?_⟩
    simp [IsMemOp,Reads,Writes,acc?,hg]
  have ne : f ≠ g := by
    rintro rfl
    have bad := rel.1
    simp [Exec.rel,hg] at bad
  exact Sync.base ⟨.inr ⟨w,e,rel,F.observes hs hr hw he,acq⟩,pair,ne⟩
    unrestricted (by simp [IsRestrictedFence,hg])

theorem dispatch_sync (hs : s < 8) (hr : r < 8)
    (hw : F.sent (2*i) s r w) (he : F.poll (2*i) s r e)
    (hf : H.X.ev f = .own t p m (.fence (.thread .release .sys))) (send : H.X.po f w)
    (hg : H.X.ev g = .own u q k (.fence (.thread .acquire .sys))) (recv : H.X.po e g) :
    H.X.BasePath f g := by
  obtain ⟨_,_,_,_,ev⟩ := F.posts hw
  refine F.sync hs hr hw he ?_ (by rw [scope?,hf]) (proxy_own hf)
    (by simp [IsRestrictedFence,hf]) hg recv
  refine ⟨by rw [rel,hf]; rfl,.inr ⟨?_,.inl ⟨send,.inl (by simp [Writes,acc?,hf])⟩⟩⟩
  rw [Exec.strong,scope?,ev,acc?,ev]
  rfl

theorem combine_sync (hs : s < 8) (hr : r < 8)
    (hw : F.sent (2*i+1) s r w) (he : F.poll (2*i+1) s r e)
    (hg : H.X.ev g = .own u q k (.fence (.thread .acquire .sys))) (recv : H.X.po e g) :
    H.X.BasePath w g := by
  obtain ⟨_,_,_,_,ev⟩ := F.posts hw
  have mode' : mode (2*i+1) = .release := by rw [mode,ite_eq_right (by omega)]
  rw [mode'] at ev
  refine F.sync hs hr hw he ⟨?_,.inl rfl⟩ ?_ (proxy_own ev)
    (by simp [IsRestrictedFence,ev]) hg recv
  · rw [rel,ev,acc?,ev]
    rfl
  · rw [scope?,ev,acc?,ev]
    rfl

end Lachesis.Dispatch.Exchange.Flags
#print axioms Lachesis.Dispatch.Exchange.Flags.dispatch_sync
#print axioms Lachesis.Dispatch.Exchange.Flags.combine_sync
