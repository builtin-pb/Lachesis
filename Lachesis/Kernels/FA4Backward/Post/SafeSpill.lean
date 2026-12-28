import Kernels.FA4Backward.Post.SafeEvents

/-! # A converter reload has a numeric source, even in a prefix

The read forces a barrier wait. The wait forces an arrival in the
specific source lane, even if that lane has not returned. Its present
arrival suffices to locate the required earlier store in the program.
-/

namespace Lachesis.Backward.Post
open Front Setup Script Exec Warp

set_option maxRecDepth 8192
set_option maxHeartbeats 1050000

variable {S : Launches} {D : Setup S} {H : History S} {x : Grad}
    {t u : S.Thread} {e a w : H.E} {l : Place} {i j k n : Nat}

private theorem spill_pos (D : Setup S) (x : Grad) (t : S.Thread) (hj : j < 16) :
    (program D x t)[34+j]? = some (.spill j) := by
  unfold program
  rw [show 34+j = 32+j+1+1 by omega,List.getElem?_cons_succ,List.getElem?_cons_succ,
    List.getElem?_append_right (by simp),List.length_map,List.length_range,
    Nat.add_sub_cancel_left,List.getElem?_append_left (by simpa using hj),
    List.getElem?_map,List.getElem?_range hj]
  rfl

private theorem after_spills {acts rest : List Act} {p : Nat}
    (seq : program D x t = acts ++ rest) (line : acts[p]? = some .sync)
    (count : 0 + ((acts.take p).map (plan D x t).meetings).sum = lastSlot x - 1) :
    50 ≤ p := by
  have active := (List.getElem?_eq_some_iff.mp line).1
  have hit : (program D x t)[p]? = some .sync := by
    rw [seq,List.getElem?_append_left active,line]
  have take := congrArg (List.take p) seq
  rw [List.take_append_of_le_length active.le] at take
  rw [← take] at count
  rcases p with _ | _ | p
  · cases hit
  · cases x <;> cases count
  change 50 ≤ p+1+1
  rw [program,List.getElem?_cons_succ,List.getElem?_cons_succ] at hit
  by_cases small : p < 32
  · rw [List.getElem?_append_left (by simpa using small),
      List.getElem?_map,List.getElem?_range small] at hit
    cases hit
  rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt small),
    List.length_map,List.length_range] at hit
  by_contra! lt
  have bound : p-32 < 16 := by omega
  rw [List.getElem?_append_left (by simpa using bound),List.getElem?_map,
    List.getElem?_range bound] at hit
  cases hit

open private clock from Kernels.FA4Backward.Post.Joined in
theorem Barrier.issued_spill (h : Active D x t) (ok : H.Sound)
    (site : Barrier.Site x H t n) (present : H.Present t n) (hj : j < 16) :
    ∃ i < n, ∃ z, (H.runs t)[i]? = some (spillRecord x t j z) := by
  obtain ⟨pc,v,hr,yes⟩ := site
  have met : MeetR (barRecord t (lastSlot x - 1) pc 0 0 v)
      ((S.prog.env t).meet full (lastSlot x - 1)) ⟨pc,0⟩ v.ins := ⟨0,0,bar_head⟩
  obtain ⟨pos,seen⟩ := (control D x ok).logged D (simulate h) h.launch
  rcases seen hr present with quiet|⟨act,m,shape,path⟩
  · exact (quiet.noMeet met).elim
  obtain ⟨rfl,eq⟩ := clock (D:=D) (x:=x) shape met
  have pass : (plan D x t).reply .sync m (barRecord t (lastSlot x - 1) pc 0 0 v) := by
    rw [eq]
    cases x <;> exact yes
  obtain ⟨rs,_,acts,_,_,p,trace,seq,read,line,rfl⟩ := path pass
  obtain ⟨_,_,found,shape',_⟩ := read.seen p _ line
  have hr' : rs[pos p]? = some (barRecord t (lastSlot x - 1) pc 0 0 v) := by
    rwa [trace,List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1] at hr
  obtain rfl := Option.some.inj (hr'.symm.trans found)
  have top := after_spills seq line (clock (D:=D) (x:=x) (a:=.sync) (u:=t)
    (m:=0 + ((acts.take p).map (plan D x t).meetings).sum)
    (q:=barRecord t (lastSlot x - 1) pc 0 0 v) shape' met).2
  have bound : 34+j < p := by omega
  have small := bound.trans (List.getElem?_eq_some_iff.mp line).1
  have hd := spill_pos D x t hj
  rw [seq,List.getElem?_append_left small] at hd
  obtain ⟨_,_,issued,⟨_,z,rfl⟩,_⟩ := read.seen _ _ hd
  exact ⟨_,read.mono bound,z,by rw [trace,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp issued).1,issued]⟩

theorem SharedEvent.source (h : Active D x t) (ok : H.Sound)
    (ev : SharedEvent H e x t l) (rf : H.X.rf w l e) :
    ∃ u : S.Thread, Active D x u ∧ block u = block t ∧ H.X.Cause w e ∧
      ∃ i j k z, H.X.ev w = .own u (u,i) 0
        (.acc ⟨sharedWord u (scatter x u j) k,.write .weak z⟩) := by
  obtain ⟨_,rd,_,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  cases ev with
  | spill _ _ _ _ _ _ he _ => simp [Exec.Reads,acc?,he,Op.reads] at rd
  | load i j k v hj hk read hit =>
    obtain ⟨u,⟨launch,cta,hu,matchAt⟩,_⟩ := h.gather_source hj
    obtain ⟨d,hd,eq⟩ := shared_mem.mp hit
    have id : l = sharedByte x (block t) (gather t j-1024+k*4+d) := by
      rw [sharedByte,← h.launch]; exact eq.symm
    rcases Barrier.side h ok (p:=gather t j-1024+k*4+d) read (by rwa [eq]) with ⟨⟨_,_,bad⟩,_⟩|⟨_,m,site,early⟩
    · cases bad
    obtain ⟨a,_,_,n,_,there,arrive,_⟩ := Barrier.prior h (Barrier.in_history h ok)
      read site early launch cta
    obtain ⟨p,lt,z,hr⟩ := Barrier.issued_spill hu ok there ⟨a,_,_,arrive⟩
      (Nat.mod_lt (tid t) (by decide : 0 < 16))
    obtain ⟨s,spill⟩ := H.earlier arrive (.inl lt) (spill_at hr hk)
    have cause := Barrier.cause h ok spill read launch cta
    have cover : l ∈ sharedWord u (scatter x u (tid t%16)) k := by
      rw [matchAt]
      exact shared_mem.mpr ⟨d,hd,
        by rw [launch,cta]; exact eq⟩
    have eqw : w = s := by
      refine Barrier.visible spill read cause cover ?_ rf
      intro a wr atA ni
      have ws : H.X.Writes s := by rw [Writes,acc?,spill]; rfl
      have atS : H.X.In s l := by rw [In,shared_fp spill]; exact cover
      rw [id] at atA atS
      exact shared_unique D ok wr ws ni (not_init_own spill) atA atS
    subst w
    exact ⟨u,hu,cta,cause,_,_,_,_,spill⟩

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.Barrier.issued_spill
#print axioms Lachesis.Backward.Post.SharedEvent.source
