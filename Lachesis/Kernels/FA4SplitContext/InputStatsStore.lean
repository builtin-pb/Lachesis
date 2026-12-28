import Kernels.FA4SplitContext.CorrWordEvents
import Kernels.FA4SplitContext.CorrWriterGraph
import Kernels.FA4SplitContext.SoftEarlier

/-! # The owner of a scalar and the iteration of an issued write -/
namespace Lachesis.FA4SplitContext.Tile.Input.Stats
open Front Flow Prepare Exec Corr.Fix Soft.Link
open Corr.Fix.Output (atByte)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t s : S.Thread} {w r : H.E} {i k j x d h : Nat}
  {v u : Nat} {fp : List Location} {B : Block c} {D : Soft.Transcript} {z : State}
  {P : Combine.Path H t (Soft.trace p f t B D) z (Soft.fuel B)}

private theorem where_written (ok : Combine.Checked P (Soft.trace p f t B D).length)
    (ev : H.X.ev w=.own t (t,i) k (.acc ⟨fp,.write .weak v⟩)) :
    ∃ n d, B.Word n d ∧ Combine.Point P i (Block.offerWordAt p f t B n d) ∧
      k=0 ∧ fp=Soft.laneWord t (316+1024*d) ∧ Stage H t i 0 fp (.write .weak v) w := by
  obtain ⟨_,_,eq,own⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,raw⟩ := Option.bind_eq_some_iff.mp own
  obtain ⟨j,y,pt,get,shape⟩ := at_record ok ev hr (by rintro rfl; simp at raw)
  have bad : ¬StoreFree y := by
    intro clean
    obtain ⟨_,hs,ha⟩ := Option.bind_eq_some_iff.mp raw
    exact clean shape _ _ (List.mem_flatten.mpr
      ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? ha⟩)
  have pos := (Soft.extent B H.contract).1
  rcases Soft.weak_at pos get bad with ⟨j,lt,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨rfl,_,rfl,rfl,_⟩ := Soft.scalar_record shape raw
    refine ⟨j+1,0,⟨by omega,?_,.inl rfl⟩,?_,rfl,rfl,ev,by rw [hr];rfl⟩
    · rw [Block.turns_size]; omega
    rw [Block.offerWordAt,if_neg (by omega)]
    exact pt
  · obtain ⟨rfl,_,rfl,rfl,_⟩ := Soft.scalar_record shape raw
    refine ⟨Soft.size B,0,⟨pos,?_,.inl rfl⟩,?_,rfl,rfl,ev,by rw [hr];rfl⟩
    · rw [Block.turns_size]; omega
    rw [Block.offerWordAt,if_pos rfl]
    exact pt
  obtain ⟨rfl,_,rfl,rfl,_⟩ := Soft.scalar_record shape raw
  refine ⟨Soft.size B,1,⟨pos,?_,.inr ⟨?_,rfl⟩⟩,?_,rfl,rfl,ev,by rw [hr];rfl⟩
  · rw [Block.turns_size]; omega
  · rw [Block.turns_size]; omega
  rw [Block.offerWordAt,if_pos rfl]
  exact pt

theorem visit (ok : Combine.Checked P (Soft.trace p f t B D).length)
    (W : Stage H t i 0 (Soft.laneWord t (316+1024*d)) (.write .weak v) w) :
    ∃ n, B.Word n d ∧ Combine.Point P i (Block.offerWordAt p f t B n d) := by
  obtain ⟨n,h,word,pt,_,same,_⟩ := where_written ok W.event
  have eq := congrArg List.head? same
  change some (some 1,Loc.byte "__dynamic_shmem__0" (some (t.2.1.val,none))
    (4*t.2.2.val+(316+1024*d))) =
    some (some 1,Loc.byte "__dynamic_shmem__0" (some (t.2.1.val,none))
    (4*t.2.2.val+(316+1024*h))) at eq
  simp only [Option.some.injEq,Prod.mk.injEq,Loc.byte.injEq,true_and] at eq
  obtain rfl : h=d := by omega
  exact ⟨n,word,pt⟩

theorem writer (F : Frame H) (C : Soft.Certified H) (lo : 316≤j) (hi : j<2368)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w (atByte x j)) :
    ∃ t : S.Thread, ∃ i d v, t.1.val=1 ∧ t.2.2.val<256 ∧ d≤1 ∧
      atByte x j ∈ Soft.laneWord t (316+1024*d) ∧
      Stage H t i 0 (Soft.laneWord t (316+1024*d)) (.write .weak v) w := by
  rcases output_owner F ⟨lo,.inl hi⟩ wr ni hit with
    ⟨t,i,k,fp,v,ht,cta,⟨_,hw⟩|⟨_,_⟩,ev⟩|⟨_,_⟩
  · have live : t.2.1.val < c.tickets c.batch := by
      by_contra! ended
      obtain ⟨_,_,_,_,_,hx,_,_,bad⟩ := (C.idle ht hw ended).weak_store ev
      exact bad (Soft.standby_free _ (List.mem_of_getElem? hx))
    obtain ⟨B,owner⟩ := Soft.live_block H live
    obtain ⟨_,P,ok⟩ := C.active ht hw B owner
    obtain ⟨n,d,word,_,_,rfl,stage⟩ := where_written ok ev
    rw [In,W15.shared_fp ev] at hit
    exact ⟨t,i,d,v,ht,hw,(Block.word_le (Soft.extent B H.contract).1 word).2,hit,stage⟩
  · omega
  omega

theorem unique (ht : t.1.val=1) (hw : t.2.2.val<256) (hd : d≤1)
    (first : atByte x j ∈ Soft.laneWord t (316+1024*d))
    (hs : s.1.val=1) (sw : s.2.2.val<256) (hh : h≤1)
    (second : atByte x j ∈ Soft.laneWord s (316+1024*h)) : t=s ∧ d=h := by
  obtain ⟨a,ha,eq⟩ := W15.shared_byte first
  obtain ⟨b,hb,eq'⟩ := W15.shared_byte second
  simp [atByte,Soft.number] at eq eq'
  exact ⟨AllReduce.thread_ext (ht.trans hs.symm) (by omega) (by omega),by omega⟩

private theorem same_lane
    (W : Stage H t i 0 fp (.write .weak v) w) (Y : Stage H t k 0 fp (.write .weak u) r)
    (lt : i<k) : H.X.Cause w r := by
  have po := CausalPo.ordinary (H.po W.event Y.event (.inl lt))
    (by rw [tcgen05,W.event]) (by rw [tcgen05,Y.event])
  exact H.ok.base_cause po.base (by rw [proxy,W.event]) (by rw [proxy,Y.event])
    (by rw [Exec.address,W.event,Exec.address,Y.event]; rfl)

theorem two_writes (F : Frame H) (C : Soft.Certified H) (lo : 316≤j) (hi : j<2368)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w (atByte x j))
    (wr' : H.X.Writes r) (ni' : ¬H.X.IsInit r) (hit' : H.X.In r (atByte x j)) :
    w=r ∨ H.X.Cause w r ∨ H.X.Cause r w := by
  obtain ⟨t,i,d,v,ht,hw,hd,first,W⟩ := writer F C lo hi wr ni hit
  obtain ⟨s,k,h,u,hs,sw,hh,second,Y⟩ := writer F C lo hi wr' ni' hit'
  obtain ⟨rfl,rfl⟩ := unique ht hw hd first hs sw hh second
  rcases lt_trichotomy i k with lt|rfl|gt
  · exact .inr (.inl (same_lane W Y lt))
  · exact .inl (W.same Y)
  exact .inr (.inr (same_lane Y W gt))

end Lachesis.FA4SplitContext.Tile.Input.Stats
#print axioms Lachesis.FA4SplitContext.Tile.Input.Stats.two_writes
