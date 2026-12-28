import Kernels.FA4SplitContext.CombineSound

/-! # Global proxy and blind-write obligations -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Exec
open Dispatch (Location)
variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w d : H.E} {l : Location}

theorem heap (F : Frame H) (G : Supply H) (U : H.Units)
    (ht : t.1.val = 2) (pres : H.Present t) (who : H.X.thOf w = some t)
    (hit : H.X.In w l) (sp : H.X.space l = .global) :
    H.X.Plain w ∧ H.X.proxy w ≠ .tensormap := by
  cases observe F G U ht pres who with
  | output _ _ ev =>
    exact ⟨by simp [Plain,tcgen05,issueOf,ev],by simp [proxy,ev]⟩
  | own ev role =>
    obtain ⟨_,_,_,_,e⟩ := role.heap ht ev hit sp
    exact ⟨by simp [Plain,tcgen05,issueOf,e],by simp [proxy,e]⟩
  | transfer _ _ D which =>
    rcases which with rfl|rfl
    · refine ⟨⟨by simp [tcgen05,D.read],?_⟩,?_⟩
      · intro e he
        rw [issueOf,D.read] at he
        cases he
        exact ⟨by simp [tcgen05,D.issue,AsyncOp.tcgen05,AsyncOp.committed],
          by simp [obj,acc?,D.read,Op.obj]⟩
      simp [proxy,D.read,Op.operand?,D.async,AsyncOp.asyncProxy,AsyncOp.bulk,
        AsyncOp.tcgen05,AsyncOp.committed]
    rw [In,D.footprint rfl] at hit
    cases (shared_space H ht hit).symm.trans sp

theorem no_blind (F : Frame H) (G : Supply H) (U : H.Units) (all : ∀ t, H.Present t)
    (ht : t.1.val = 2) (who : H.X.thOf w = some t)
    (co : H.X.co d w) (obj : (H.X.wv d).obj)
    (other : ∀ (u : S.Thread), u.1.val ≠ 2 → H.X.thOf d = some u → H.X.Writes d →
      ∀ l, H.X.In d l → H.X.space l = .global → (H.X.wv d).obj = false) :
    H.X.Reads w := by
  by_contra nr
  obtain ⟨wd,ww,l,hd,hw⟩ := H.ok.wf.co_wf _ _ co
  have tag := (sound F G U ht (all t) who).blind ww nr hw
  by_cases init : H.X.IsInit d
  · obtain ⟨x,v,ev⟩ := init
    rw [In,fp,ev,List.mem_singleton] at hd
    subst x
    rw [wv,ev,H.graph.initial_value ev] at obj
    rcases tag with sp|⟨⟨_,_,rfl⟩,_⟩
    · obtain ⟨_,_,_,_,_,_,_,hb,rfl⟩ := H.combine_confined ht who ww hw sp
      obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap hb
      change (match S.init _ _ with | some n => Val.num n.val | none => .leftover).obj = true at obj
      split at obj <;> cases obj
    simp only [Shared.addr,Launches.prog,Option.bind_some,H.launches] at obj
    cases obj
  obtain ⟨u,hd',_⟩ := H.by_thread init
  by_cases hu : u.1.val = 2
  · have sp := (sound F G U hu (all u) hd').object wd obj hd
    rcases tag with g|hl
    · cases sp.symm.trans g
    cases sp.symm.trans hl.space
  have sp := H.overlap_global (show u.1.val ≠ t.1.val by omega) hd' who hd hw
  cases obj.symm.trans (other u hu hd' wd _ hd sp)

end Lachesis.FA4SplitContext.Combine

#print axioms Lachesis.FA4SplitContext.Combine.no_blind
