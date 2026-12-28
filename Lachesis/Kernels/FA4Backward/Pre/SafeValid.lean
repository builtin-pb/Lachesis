import Kernels.FA4Backward.Pre.SafeValidity

/-! # Validity for preprocessing -/

namespace Lachesis.Backward
open Front Exec Setup Script
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S} {e : H.E}
    {i k j m pc x : Nat} {q : Fin 32} {u : Told} {y : Ev Place}

namespace SimpleAccess

theorem shuffle (D : Setup S)
    (placed : ∀ l, H.X.In e l → PlaceOK H e l)
    (ev : H.X.ev e = .own t (t,i) k y)
    (hy : ((shuffleRecord (S:=S) t m pc x q u).own[k]?).bind (·[j]?) = some y)
    (count : H.X.Counted (some t.1.val,.meet (block t) (warp t) full m)) :
    SimpleAccess H e := by
  cases y with
  | acc b =>
    refine counter ⟨_,_,_,_,ev⟩ placed ?_ count
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone
        (some t.1.val,.meet (block t) (warp t) full m) := inferInstance
    rcases Slots.access hy with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;>
      simp [In,fp_own ev,Ev.fp,shuffle_slot,lone.byte]
  | _ => exact direct D placed ev (by intro a; nofun)

end SimpleAccess

namespace Pre

theorem valid (D : Setup S) (ok : H.Sound) (k : (H.X.ctaOf e).1 = 0)
    (ni : ¬H.X.IsInit e) : SimpleAccess H e := by
  obtain ⟨t,who,atT⟩ := H.issuer ni
  have h : Active D t := ⟨atT.symm.trans k⟩
  have placed (l) (hi : H.X.In e l) : SimpleAccess.PlaceOK H e l := by
    rcases h.events ok who hi with aux|hp
    · exact .inl aux
    exact SimpleAccess.heap hp hi
  obtain ⟨i,k,j,y,ev,atJ⟩ := H.thread_event who (h.isThread ok who)
  obtain ⟨r,hr,hy⟩ := Option.bind_eq_some_iff.mp atJ
  have mem := Script.member hy
  have U := uniform D ok
  obtain ⟨_,seen⟩ := U.logged D (simulate h) h.launch
  rcases seen hr ⟨_,_,_,ev⟩ with quiet|⟨a,m,shape,_⟩
  · exact SimpleAccess.direct D placed ev (Direct.quiet quiet mem)
  change Shape D t a m r at shape
  rcases shape.split mem with d|⟨_,x,v,rfl⟩
  · exact SimpleAccess.direct D placed ev d
  exact SimpleAccess.shuffle D placed ev hy (Slots.counted D (align (U.all D h.launch m)))

end Pre
end Lachesis.Backward
#print axioms Lachesis.Backward.Pre.valid
