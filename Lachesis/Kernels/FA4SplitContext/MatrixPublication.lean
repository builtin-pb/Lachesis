import Kernels.FA4SplitContext.MatrixEarly
import Kernels.FA4SplitContext.MatrixHandle
import Proofs.Kit.Facts

/-! # Publication by the allocator at lane 384 -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i j k n x m : Nat}
  {y : Ev Location} {e : H.E}

open Exec

theorem leads (H : History c S p f a) (ht : t.1.val = 1) :
    (S.prog.env t).leads = true ↔ t.2.2.val%32 = 0 := by
  have fullWarp : (S.prog.env t).lanes = full := by
    have sz : S.launches[t.1].ℓ.nthreads = 512 := by
      rw [KLaunch.nthreads,(geometry H ht).2.1]
      rfl
    have hw : (S.launches[t.1].ℓ.env S.launches[t.1].d t.2.1.val t.2.2.val).lanes = full := by
      rw [KLaunch.env_lanes,List.filter_eq_self.mpr]
      · decide +kernel
      intro i hi
      have := (limits H ht).2
      rw [List.mem_range] at hi
      rw [decide_eq_true_eq]
      omega
    rw [Launches.env_own,Launches.late]
    split <;> exact hw
  unfold Env.leads
  rw [fullWarp,show (List.finRange 32).find? (fun k => full.testBit k.val) = some 0 by decide]
  simp only [decide_eq_true_eq,Option.some.injEq]
  rw [← Tile.lane t]
  exact ⟨fun eq => (congrArg Fin.val eq).symm,fun eq => Fin.ext eq.symm⟩

theorem collective_done {env : Env Reg Location} {pc arg : Nat} {stages : Stages}
    (shape : (collective env pc arg stages).shape m r)
    (reply : (collective env pc arg stages).reply r) :
    ∃ (s : State) (u : Told) (p : Pick) (rest : List (List (Ev Location))), s.pc=pc ∧ s.meets=m ∧
      stages s u p = some rest ∧ r = ⟨syncEvs env s full arg false u ++ rest,[]⟩ := by
  obtain ⟨s,u,p,rest,hs,hm,yes,rfl|⟨rfl,no⟩⟩ := shape
  · exact ⟨s,u,p,rest,hs,hm,yes,rfl⟩
  have hear := reply _ _ u.ins rfl
  have ok : (MeetOk s u.ins && ArgOk arg u.ins) = true := by
    simp only [MeetOk,ArgOk,Offers.all,List.all_eq_true,Bool.and_eq_true]
    constructor <;> intro j _ <;> simp [hear,hs]
  rw [ok] at no
  contradiction

structure Published (H : History c S p f a) (x : Nat) (t : S.Thread) (i : Nat)
    (g w : H.E) (b : Nat) : Prop where
  launch : t.1.val = 1
  cta : t.2.1.val = x
  leader : t.2.2.val = 384
  zero : 32*b % 2^32 = 0
  given : ∃ v, H.X.ev g = .own t (t,i) 3
    (.acc ⟨cells x 0 512,.rmw .weak (.alloc b 16) none v⟩)
  written : H.X.ev w = .own t (t,i) 4
    (.acc ⟨shared x 312 4,.write .weak (32*b)⟩)

theorem publish (F : Frame H) (ht : t.1.val = 1) (lead : t.2.2.val = 384)
    (ev : H.X.ev e = .own t (t,i) k y) (hit : Gate.Hit H t i m) :
    ∃ j < i, ∃ g w b, Published H t.2.1.val t j g w b := by
  obtain ⟨j,lt,r,l,hr,shape,ok⟩ := granted_first F ht (by omega) ev hit
  obtain ⟨s,u,d,rest,_,_,step,rfl⟩ := collective_done shape ok
  have leader := (leads H ht).mpr (by omega)
  unfold grant at step
  rw [if_pos leader] at step
  obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨cs,span,events⟩ := Option.bind_eq_some_iff.mp go
  have zero := full_span span
  have all : (S.prog.env t).span (32*d.num 0) 128 512 = some (cells t.2.1.val 0 512) := by
    rw [← (device H ht).tile 0 512 (by decide)]
    unfold Env.span
    rw [show tmemAt (32*d.num 0) = tmemAt 0 by funext r c; unfold tmemAt; omega]
  cases Option.some.inj (all.symm.trans span)
  cases events
  rw [if_pos leader] at hr
  have vis := H.visible_before ev lt hr
  obtain ⟨g,hg⟩ := vis (k:=3) (j:=0) rfl
  obtain ⟨w,hw⟩ := vis (k:=4) (j:=0) rfl
  exact ⟨j,lt,g,w,d.num 0,ht,rfl,lead,zero,⟨_,hg⟩,hw⟩

theorem published_before (F : Frame H) {u : S.Thread} {w q : H.E} {v d : Val}
    (site : Gate.At H u.2.1.val u 0 i)
    (arr : H.X.ev w = .own u (u,i) 2 (Gate.inc u.2.1.val v))
    (wait : H.X.ev q = .own u (u,i) 3 (Gate.checkPhase u.2.1.val v d)) :
    ∃ t j g a b, Published H u.2.1.val t j g a b ∧ H.X.BaseCause g q ∧ H.X.BasePath a q := by
  have count : S.launches[u.1].ℓ.nthreads = 512 := by
    rw [KLaunch.nthreads,(geometry H site.launch).2.1]
    rfl
  let leader : S.Thread := ⟨u.1,u.2.1,⟨384,by rw [count]; decide⟩⟩
  obtain ⟨l,h,v',mark,seen,_,sync⟩ := Gate.joined F (t:=leader)
    site arr wait site.launch rfl (by change 384 < 416; decide)
  obtain ⟨j,lt,g,a,b,grant⟩ := publish F mark.launch rfl seen mark.hit
  obtain ⟨y,hg⟩ := grant.given
  have link := sync.base (not_restrictedFence_acc seen) (not_restrictedFence_acc wait)
  have give := BaseCause.of_po_acc (H.po hg seen (.inl lt)) hg seen
  have write := CausalPo.ordinary (H.po grant.written seen (.inl lt))
    (by rw [tcgen05,grant.written]) (by rw [tcgen05,seen]; rfl)
  exact ⟨leader,j,g,a,b,grant,give.path link,write.base.trans link⟩

theorem handle_preceded (F : Frame H) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 12)
    {v : Val} (ev : H.X.ev e = .own t (t,i) 0
      (.acc ⟨shared t.2.1.val 312 4,.read .weak .ret v⟩))
    (hr : (H.runs t)[i]? =
      some ⟨[[.acc ⟨shared t.2.1.val 312 4,.read .weak .ret v⟩]],[]⟩) :
    ∃ u j g w b, Published H t.2.1.val u j g w b ∧ H.X.Cause w e := by
  obtain ⟨j,lt,_,_,_,_,site,arr,wait⟩ := before_handle F ht warp ev hr
  obtain ⟨u,j,g,w,b,grant,_,link⟩ := published_before F site arr wait
  have after := CausalPo.ordinary (H.po wait ev (.inl lt))
    (by rw [tcgen05,wait]; rfl) (by rw [tcgen05,ev])
  exact ⟨u,j,g,w,b,grant,H.ok.base_cause (link.trans after.base)
    (by rw [proxy,grant.written]) (by rw [proxy,ev])
    (by rw [address,grant.written,address,ev]; rfl)⟩

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.published_before
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.handle_preceded
