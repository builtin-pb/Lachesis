import Kernels.FA4SplitContext.PrepareSlot
import Kernels.FA4SplitContext.PrepareBarPath
import Kernels.FA4SplitContext.PrepareOffsets

/-! # Both CTA phases precede each read of the total

A returned load therefore brings the *second* arrival of lane zero
into the admitted prefix. Every lane is in this one block. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j m n pc k : Nat} {z : State}
  {r : StepOut (Option Nat × Loc)} {v : Val} {x : Ev (Option Nat × Loc)}
  {P : OpenPath H t z}

theorem first_barrier (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) :
    barrier (S.prog.env t) 24 ∈ openTrace t c p := by
  simp [openTrace,throughIndex]

theorem second_barrier (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) :
    barrier (S.prog.env t) 88 ∈ openTrace t c p := by
  simp [openTrace,throughIndex,freeQ,freeK,loose,effects]

theorem from_leader (c : FA4SplitContext.Call) (p : Launched) (lead : tid t = 0) :
    write 22 scratch 0 ∈ openTrace t c p ∧ anyTotal scratch ∈ openTrace t c p := by
  simp [openTrace,throughIndex,zeros,freeQ,freeK,loose,modified,lead]

theorem barrier_at (H : History c S p f a) (ht : t.1.val = 0)
    (hr : (H.runs t)[i]? = some r)
    (shape : (barrier (S.prog.env t) pc).shape m r)
    (ok : (barrier (S.prog.env t) pc).reply r) : H.barAt t i := by
  obtain ⟨s,u,hs,hm,rfl⟩ := barrier_done shape ok
  refine ⟨s.pc,s.meets,u,?_⟩
  have wt : Lachesis.weight (S.prog.env t) = 1 := by
    unfold Lachesis.weight
    rw [(full_size H ht).2]
    split <;> rfl
  rw [hr,Dispatch.Bar.arrival,wt]
  rfl

theorem barrier_mark (F : Frame H) (ht : t.1.val = 0) (P : OpenPath H t z)
    {e : H.E} (ev : H.X.ev e = .own t (t,i) k x) (bar : H.barAt t i) :
    Marks P i (barrier (S.prog.env t) 24) ∨ Marks P i (barrier (S.prog.env t) 88) := by
  obtain ⟨_,_,_,hr⟩ := bar
  obtain ⟨y,_,mark,hy,shape⟩ := open_mark F ht P ev hr
  rcases (slot hy).arrival shape with rfl|rfl
  · exact .inl mark
  · exact .inr mark

theorem after_both (F : Frame H) (ht : t.1.val = 0)
    {e : H.E} (ev : H.X.ev e = .own t (t,i) k x)
    (read : (H.runs t)[i]? = some ⟨[[.acc ⟨scratch,.read .weak .ret v⟩]],[]⟩) :
    1 < H.barIndex t i := by
  obtain ⟨_,⟨P⟩⟩ := openPath H ht
  obtain ⟨y,_,mark,hy,shape⟩ := open_mark F ht P ev read
  obtain rfl := (slot hy).loaded shape
  obtain ⟨j,ji,mj,r,m,hr,hj,okj⟩ := mark.prior (open_order ..) (second_barrier ..)
    (by change 88 < 89; decide)
  obtain ⟨k,kj,mk,s,n,hs,hk,okk⟩ := mj.prior (open_order ..) (first_barrier ..)
    (by change 24 < 88; decide)
  have a := H.barIndex_lt t (barrier_at H ht hs hk okk) kj
  have b := H.barIndex_lt t (barrier_at H ht hr hj okj) ji
  omega

theorem second_mark (F : Frame H) (ht : t.1.val = 0) (P : OpenPath H t z)
    {e : H.E} (ev : H.X.ev e = .own t (t,i) k x)
    (bar : H.barAt t i) (ord : H.barIndex t i = 1) :
    Marks P i (barrier (S.prog.env t) 88) := by
  rcases barrier_mark F ht P ev bar with early | late
  · obtain ⟨j,lt,prev,_⟩ := H.barIndex_before t (i:=i) (j:=0) (by omega)
    obtain ⟨pc,m,u,hr⟩ := prev
    have sent : ownAt H.runs t j 0 0 = some (.meet ((S.prog.env t).meet full m) ⟨pc,0⟩ u.ins) := by
      rw [ownAt,hr]; rfl
    obtain ⟨d,hd⟩ := H.earlier ev (.inl lt) sent
    rcases barrier_mark F ht P hd ⟨pc,m,u,hr⟩ with h|h
    · have bad : 24 < 24 := (h.pc early (open_order ..)).mp lt
      omega
    · have bad : 88 < 24 := (h.pc early (open_order ..)).mp lt
      omega
  exact late

theorem same_cta (H : History c S p f a) (ht : t.1.val = 0) (hu : u.1.val = 0) :
    t.1 = u.1 ∧ t.2.1.val = u.2.1.val :=
  ⟨Fin.ext (ht.trans hu.symm), (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (limits H ht).1)).trans
    (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (limits H hu).1)).symm⟩

theorem single (H : History c S p f a) (ht : t.1.val = 0) (hu : u.1.val = 0)
    (eq : tid t = tid u) : t = u :=
  AllReduce.thread_ext (ht.trans hu.symm) (same_cta H ht hu).2 eq

theorem zero_in (H : History c S p f a) (ht : t.1.val = 0) :
    ∃ u : S.Thread, u.1.val = 0 ∧ tid u = 0 := by
  let i : Fin S.launches[t.1].ℓ.nthreads := ⟨0,by rw [threads H ht]; decide⟩
  exact ⟨⟨t.1,t.2.1,i⟩,ht,rfl⟩

theorem ordered_arrival (F : Frame H) (ht : t.1.val = 0) (hu : u.1.val = 0)
    {e : H.E} (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨scratch,.read .weak .ret v⟩))
    (read : (H.runs t)[i]? = some ⟨[[.acc ⟨scratch,.read .weak .ret v⟩]],[]⟩)
    (P : OpenPath H u z) :
    ∃ d j y, H.barAt u j ∧ Marks P j (barrier (S.prog.env u) 88) ∧
      H.X.ev d = .own u (u,j) 2 y ∧ H.X.tcgen05 d = false ∧ H.X.BasePath d e := by
  obtain ⟨hk,hc⟩ := same_cta H hu ht
  obtain ⟨d,arr,ord,path⟩ := H.prior_arrival (barriers H) ht ev hk hc (after_both F ht ev read)
  obtain ⟨j,_,bar,num,_,hd⟩ := H.bar_arrival t (barriers H) ht arr
  have tag := second_mark F hu P hd bar (num.symm.trans ord)
  exact ⟨d,j,_,bar,tag,hd,by simp [tcgen05,hd],path⟩

end Lachesis.FA4SplitContext.Prepare
