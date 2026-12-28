import Kernels.FA4SplitContext.PrepareInitialized

/-! # Every conflicting pair among the scheduler lanes

The scratch word has one writing lane. Both of its stores reach
every scalar read through the second barrier. The warp and CTA words
are atomic, and overlap on output words identifies the same event.
-/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w d : H.E}
  {l : Location} {i j k : Nat} {op : Op Empty .thread} {z : State}

private theorem scratch_access (F : Frame H) (ht : t.1.val=0)
    (who : H.X.thOf d = some t) (hl : l ∈ scratch)
    (hit : H.X.In d l) :
    ∃ i k op, H.X.ev d = .own t (t,i) k (.acc ⟨scratch,op⟩) := by
  obtain ⟨i,k,y,ev,role⟩ := observe F ht who
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
      (some 0,.byte "__dynamic_shmem__0" (some (0,none)) j) := inferInstance
  rw [In,fp_own ev] at hit
  have raw := lone.mem.mp hit
  cases role with
  | empty h _ => simp [h] at raw
  | arg => simp [Ev.fp,paramBytes] at raw
  | warp _ h => simp [h,History.meet] at raw
  | bar h => simp [h,History.bar] at raw
  | input | store =>
    exact (disjoint_word _ _ (List.mem_map.mpr ⟨j,hj,rfl⟩) raw).elim
  | localW | localA | localR => exact ⟨_,_,_,ev⟩

private theorem scratch_write (F : Frame H) (ht : t.1.val=0)
    (P : OpenPath H t z) (ev : H.X.ev w = .own t (t,i) k (.acc ⟨scratch,op⟩))
    (wr : H.X.Writes w) :
    tid t = 0 ∧ (H.runs t)[i]? = some ⟨[[.acc ⟨scratch,op⟩]],[]⟩ ∧
      H.X.tcgen05 w = false ∧ H.X.proxy w = .generic ∧
      ∃ x, Marks P i x ∧ x.pc < 88 := by
  obtain ⟨_,hr,h⟩ := located F ht P ev
  rcases h with ⟨lead,mark,rfl⟩|⟨lead,mark,n,v,rfl⟩|⟨_,v,rfl⟩
  · exact ⟨lead,hr,by simp [tcgen05,ev],by simp [proxy,ev],_,mark,by change 22 < 88; decide⟩
  · exact ⟨lead,hr,by simp [tcgen05,ev,increment],by simp [proxy,ev,increment],_,mark,
      by change 87 < 88; decide⟩
  simp [Writes,acc?,ev,Op.writes] at wr

private theorem scratch_pair (F : Frame H) (ht : t.1.val=0) (hu : u.1.val=0)
    (who : H.X.thOf d = some u)
    (ev : H.X.ev w = .own t (t,i) k (.acc ⟨scratch,op⟩))
    (wr : H.X.Writes w) (hl : l ∈ scratch) (hit : H.X.In d l) :
    w=d ∨ H.X.Cause w d ∨ H.X.Cause d w := by
  obtain ⟨_,⟨P⟩⟩ := openPath H ht
  obtain ⟨lead,hr,tc,pr,x,mark,early⟩ := scratch_write F ht P ev wr
  obtain ⟨j,n,o,ed⟩ := scratch_access F hu who hl hit
  by_cases wd : H.X.Writes d
  · obtain ⟨_,⟨Q⟩⟩ := openPath H hu
    obtain ⟨zero,_,tc',pr',_⟩ := scratch_write F hu Q ed wd
    obtain rfl := single H ht hu (lead.trans zero.symm)
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact .inr (.inl (H.ok.po_acc_cause (H.po ev ed (.inl lt)) ev ed pr pr'
        (by simp [address,Ev.fp,ev,ed])))
    · exact .inl (H.singleton hr ev ed)
    · exact .inr (.inr (H.ok.po_acc_cause (H.po ed ev (.inl gt)) ed ev pr' pr
        (by simp [address,Ev.fp,ev,ed])))
  obtain ⟨_,⟨Q⟩⟩ := openPath H hu
  obtain ⟨rfl,step,where_⟩ := located F hu Q ed
  rcases where_ with ⟨_,_,rfl⟩|⟨_,_,_,_,rfl⟩|⟨_,v,rfl⟩
  · exact (wd (by rw [Writes,acc?,ed]; rfl)).elim
  · exact (wd (by rw [Writes,acc?,ed]; rfl)).elim
  obtain ⟨b,q,_,_,tag,hb,no,path⟩ := ordered_arrival F hu ht ed step P
  have lt : i < q := (mark.pc tag (open_order ..)).mpr early
  have base := (CausalPo.ordinary (H.po ev hb (.inl lt)) tc no).base.trans path
  exact .inr (.inl (H.ok.base_cause base pr (by simp [proxy,ed])
    (by simp [address,Ev.fp,ev,ed])))

theorem global_pair (F : Frame H) (ht : t.1.val=0) (hu : u.1.val=0)
    (who : H.X.thOf w = some t) (other : H.X.thOf d = some u)
    (wr : H.X.Writes w) (mem : H.X.IsMemOp d)
    (hit : H.X.In w l) (atD : H.X.In d l) (sp : H.X.space l = .global) : w=d := by
  obtain ⟨_,cta,x,hx,j,hj,loc⟩ := confined F ht who wr hit sp
  rcases mem with rd|wd
  · have := reads F hu other rd atD hj loc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this hx
    rcases hx with rfl|rfl|rfl <;> simp at this
  obtain ⟨l,_,rfl⟩ := loc
  obtain ⟨_,cta',_⟩ := confined F hu other wd atD sp
  obtain ⟨_,⟨P⟩⟩ := path H ht
  obtain ⟨x,_,size,hl,_⟩ := at_cell F ht who wr hit P
  exact unique F size hl hl wr (by rintro ⟨_,_,h⟩; simp [thOf,h] at who)
    hit cta wd (by rintro ⟨_,_,h⟩; simp [thOf,h] at other) atD cta'

theorem no_conflict (F : Frame H) (ht : t.1.val=0) (hu : u.1.val=0)
    (who : H.X.thOf w = some t) (other : H.X.thOf d = some u)
    (wr : H.X.Writes w) (mem : H.X.IsMemOp d)
    (hit : H.X.In w l) (atD : H.X.In d l) :
    w=d ∨ H.X.AtomicWith w d ∨ H.X.Cause w d ∨ H.X.Cause d w := by
  obtain ⟨i,k,⟨fp,op⟩,ev,dest⟩ := writer F ht who wr
  have ni := not_init_own ev
  have ni' : ¬H.X.IsInit d := by rintro ⟨_,_,h⟩; simp [thOf,h] at other
  change Destination _ _ _ _ fp at dest
  have raw := hit
  rw [In,fp_own ev] at raw
  cases dest with
  | localWord =>
    exact (scratch_pair F ht hu other ev wr (by rwa [In,scratch_fp ev] at hit) atD).imp_right Or.inr
  | meet m =>
    have eq : l = (S.prog.env t).meet full m := by
      rw [History.meet] at raw ⊢; exact List.mem_singleton.mp raw
    subst l
    rw [History.meet,ht] at hit atD
    exact .inr (.inl ((counted H (instances H) _ _ _ _).atomic (.inr wr) mem ni ni' hit atD))
  | bar =>
    have eq : l = (S.prog.env t).bar 0 := by
      rw [History.bar] at raw ⊢; exact List.mem_singleton.mp raw
    subst l
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
        ((S.prog.env t).bar 0) := by rw [History.bar]; infer_instance
    exact .inr (.inl ((H.barWord t (barriers H) ht).atomic hit atD ni ni'))
  | counter lead =>
    left
    apply global_pair F ht hu who other wr mem hit atD
    have size : 0+4 ≤ c.bytes .counter := le_rfl
    simp only [Ev.fp,cells,if_true] at raw
    rw [H.heap_names (i:=0) (by simp [H.launches]) (fun _ => bytesAt.heap (H.bytes .counter size))] at raw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp raw
    rw [H.graph.space]; rfl
  | output live x which =>
    left
    apply global_pair F ht hu who other wr mem hit atD
    have size : 4*tid t+4 ≤ c.bytes x := by
      rcases which with rfl|rfl <;> change _ ≤ 4*c.batch <;> omega
    have ne : x ≠ .counter := by rcases which with rfl|rfl <;> simp
    simp only [Ev.fp,cells,if_neg ne] at raw
    rw [H.heap_names (i:=0) (by simp [H.launches]) (fun _ => bytesAt.heap (H.bytes x size))] at raw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp raw
    rw [H.graph.space]; rfl

end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.no_conflict
