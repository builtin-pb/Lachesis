import Kernels.SparseAttention.MemoryInputGather

/-! # Reusing rotary bytes

The first rotary tile follows the query release. Every following
tile can reuse the slot immediately after the rotary portion of QK.
-/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {r p I i j g c z n m o b l h u : Nat} {e x w y q : H.E}
    {v : Val}

private theorem toCopy (F : Fences H) (a : Traffic H c z e b m)
    (dst : Rope H c z y t n r p I j g)
    (ne : e ≠ y) (off : o = 229456 ∨ o = 229424)
    (tick : H.AtTick t i (.wait o h)) (lt : i < n)
    (ew : H.X.ev w = .own t (t,i) 1 (CLC.waited t.1 o h v))
    (pre : H.X.BaseCause e w) : H.X.Cause e y := by
  obtain ⟨_,head,path⟩ := fill_path dst.body
  rcases a.proxy with async|gen
  · obtain ⟨_,_,before,after,fence⟩ := F.rotary dst.warp off tick lt head
    have toFence := pre.path (waited ew fence (by rw [tcgen05,fence]) before)
    have fromFence := (CausalPo.ordinary (H.po fence head (.inl after))
      (by rw [tcgen05,fence]) (by rw [tcgen05,head];rfl)).base
    exact .inl (.cross ne toFence (.inr (.inl (async.fence a.hit dst.cta fence)))
      (.inl (genericFill dst.body)) (fromFence.trans path))
  · exact (pre.path ((waited ew head (by rw [tcgen05,head];rfl) lt).trans path)).cause
      ne gen (genericFill dst.body)

theorem Traffic.toRope (O : Order H) (he : (k.prog d).Executes H.runs H.X) (F : Fences H)
    (a : Traffic H c z e b m) (dst : Rope H c z y t n r p I j g)
    (lt : b < 8*(I+j)+2) : H.X.Cause e y := by
  have ne := a.ne O.clock (.rope dst) lt (.inr dst.body.written)
  have when_ := a.high dst.region.1
  obtain ⟨s,hc,hw⟩ := issuing H t.1
  have loc := dst.visit
  rw [← hc] at loc
  obtain ⟨_,head,_⟩ := dst.body.head
  cases j with
  | zero =>
    obtain ⟨_,before,site,_⟩ := dst.prior (.wait 229424 (p+1)) rfl
    obtain ⟨w,v,ew⟩ := wait_of O.clock site head before
    refine toCopy F a dst ne (.inr rfl) site before ew ?_
    refine a.carry O he F (by rw [hc,dst.cta]) hw (by omega) (on_route loc) (.ropeDone hw)
      (fun _ => ⟨_,_,.inr (.inl rfl),.ropeReady hw⟩) hc site ew ?_
    simp only [time] at when_ ⊢
    split at when_ <;> omega
  | succ j =>
    have early : b/8 ≤ I+j := by
      by_contra bad
      obtain ⟨_,_,vis⟩ := a.row dst.cta (by omega)
      have := vis.compare dst.visit
      have := dst.tile
      omega
    obtain ⟨_,before,site,_⟩ := dst.prior (.wait 229456 (I+j+1)) rfl
    obtain ⟨w,v,ew⟩ := wait_of O.clock site head before
    refine toCopy F a dst ne (.inl rfl) site before ew ?_
    have prev : j < tiles k r := Nat.lt_of_succ_lt dst.tile
    refine a.carry O he F (by rw [hc,dst.cta]) hw (by omega) (on_route loc) (.rotaryDone hw prev)
      (fun _ => ⟨_,_,.inr (.inr (.inl rfl)),.rotaryReady hw prev⟩) hc site ew ?_
    simp only [time] at when_ ⊢
    split at when_ <;> omega

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Traffic.toRope
