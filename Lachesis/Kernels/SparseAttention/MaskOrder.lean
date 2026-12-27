import Kernels.SparseAttention.BankWriters
import Kernels.SparseAttention.MaskCross
import Kernels.SparseAttention.MaskEmit
import Kernels.SparseAttention.SoftMaskFeed

/-! # The source of every byte of the mask load -/

namespace Lachesis.SparseAttention.MaskRole
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {I i j x a b : Nat} {rd : H.E} {ls : List Loc} {v : Val}

private theorem source (exe : (k.prog d).Executes H.runs H.X) (sync : Mma.Synced H)
    (block : s.1 = t.1) (hw : wp s = 9) (hl : ln s < 8)
    (sent : Sent H s I x)
    (wait : H.AtTick t a (.wait (229576+8*(I%3)) (I/3+1)))
    (give : H.AtTick t b (.arrive (229600+8*(I%3)) (I/3) t.2))
    (load : H.X.ev rd = .own t (t,j) 0 (.acc ⟨ls,.read .weak .ret v⟩))
    (lo : a < j) (hi : j < b) :
    Soft.MaskSource H.X rd (sm s.1 (229376+8*(I%3)+ln s)) x := by
  obtain ⟨p,q,hr,before,pay,free⟩ := sent
  let addr := 229376+8*(I%3)+ln s
  have own : ownAt H.runs s p 0 0 = some (.acc ⟨[sm s.1 addr],.write .weak (x%2^8)⟩) := by
    rw [own_at hr]; rfl
  obtain ⟨wr,write⟩ := exe.own_event own
  refine ⟨wr,s,p,write,?_,?_⟩
  · exact cross exe sync block (by omega) pay wait write load before lo
      (by rw [tcgen05,write]) (by rw [tcgen05,load])
      (proxy_own write) (proxy_own load)
  intro y isw hit notinit ne
  obtain ⟨u,l,n,record',evt,warp,lane,cta⟩ :=
    History.maskWriter (H := H) (by unfold Bank.Mask; omega) isw hit notinit
  have same : u = s := by
    refine Prod.ext (Fin.ext cta) (Fin.ext ?_)
    unfold ln at lane hl
    unfold wp at warp hw
    omega
  subst u
  rcases lt_trichotomy l p with lt|rfl|lt
  · have po := CausalPo.ordinary (H.po evt write (.inl lt))
      (by rw [tcgen05,evt]) (by rw [tcgen05,write])
    exact .inl (po.base.reach.cause ne (proxy_own evt) (proxy_own write))
  · exact (ne (CLC.one_own (H := H) evt write hr ⟨_,rfl⟩)).elim
  obtain ⟨w,after,reuse⟩ := free l lt n record'
  exact .inr (cross exe sync block.symm (by omega) give reuse load evt hi after
    (by rw [tcgen05,load]) (by rw [tcgen05,evt]) (proxy_own load) (proxy_own evt))

end Lachesis.SparseAttention.MaskRole

namespace Lachesis.SparseAttention.History.Paths
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {r p I : Nat}

theorem maskOrder (paths : H.Paths) (full : (k.prog d).Complete H.runs)
    (exe : (k.prog d).Executes H.runs H.X) (sync : Mma.Synced H)
    (v : Visit k c 0 0 (tasks k H.runs c) r p I)
    (F : Soft.Family k H.runs c r I) (stamp : F.Stamped H.AtTick) :
    F.MaskOrder H.X := by
  intro b hb h hh j hj t i rd val load u hu
  have step := (F.valid b hb h hh).steps j hj
  have stamped := ((stamp b hb h hh).steps j hj).1
  have wait := Mma.tagged stamped step.sites.beginScores.mask rfl
  have give := Mma.tagged stamped step.sites.doneMask rfl
  let s : Thread k := (c,⟨288+(4*b+u),by rw [H.setup.nthreads]; omega⟩)
  have block : s.1 = t.1 := (F.block _ hb _ hh).symm
  have hw : wp s = 9 := by unfold wp s; dsimp; omega
  have lane : ln s = 4*b+u := by unfold ln s; dsimp; omega
  have hl : ln s < 8 := by omega
  have live : H.runs t ≠ [] := by
    obtain ⟨_,_,_,ho⟩ := H.own load
    intro eq
    simp [ownAt,eq] at ho
  have sent := MaskRole.sent (I := I+j) (r := r) (j := j) paths
    (active_lane full live block) hw hl ⟨_,_,v,hj,rfl⟩
  have result := MaskRole.source exe sync block hw hl sent wait give load
    (step.body.mono (by decide : 2 < 9)) (step.body.mono (by decide : 9 < 28))
  rw [lane] at result
  exact result

end Lachesis.SparseAttention.History.Paths
#print axioms Lachesis.SparseAttention.History.Paths.maskOrder
