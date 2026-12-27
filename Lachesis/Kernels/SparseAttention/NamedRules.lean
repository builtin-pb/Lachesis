import Kernels.SparseAttention.Named

/-! # Rules for a named barrier in a complete or stalled execution

The word, its stage order, and the local reuse argument are the
named-barrier case of Kernels.GatedDelta.WordsBar. Here a record's turn counts
all earlier marks directly, with no assumption of thread completion. -/

namespace Lachesis.SparseAttention.Named
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Nat} {b : Bar}

private theorem at_word {e : H.E} (all : Covered H c b)
    (hl : H.X.In e (.bar c b.id)) (hi : ¬H.X.IsInit e) :
    (plan H c b).Arr () e ∨ (plan H c b).Wait () e := by
  obtain ⟨t,i,u,v,a,ev|ev⟩ := all e hl hi
  · exact .inl ⟨_,_,t,i,u,v,a,rfl,rfl,ev⟩
  · exact .inr ⟨_,t,i,u,v,a,rfl,ev⟩

private theorem word (all : Covered H c b) : ∃ z, (plan H c b).Word H.X () z := by
  obtain ⟨z,hz⟩ := H.initial (.bar c b.id)
  have fz (l : Loc) : H.X.In z l ↔ l = .bar c b.id := by simp [Exec.In,Exec.fp,hz]
  refine ⟨z,⟨_,(fz _).2 rfl⟩,by simp [Exec.Writes,hz],by simp [Exec.Reads,Exec.acc?,hz],
    ?_,?_,fun _ _ _ _ _ _ => .inl ⟨_,_,hz⟩,?_,?_,?_⟩
  · simp [Exec.wv,hz,plan,Mode.state,KLaunch.prog,KLaunch.init,Loc.init]
  · intro a _ ha
    rintro ⟨l,h1,h2⟩
    obtain rfl := (fz l).1 h2
    by_cases hi : H.X.IsInit a
    · obtain ⟨l',v',ha'⟩ := hi
      obtain rfl : Loc.bar c b.id = l' := by simpa [Exec.In,Exec.fp,ha'] using h1
      exact .inr (.inl (H.graph.init_unique ha' hz))
    rcases at_word all h1 hi with h|⟨_,_,_,_,_,_,_,ev⟩
    · exact .inr (.inr h)
    · simp [Exec.Writes,Exec.acc?,ev,passage,Op.writes] at ha
  · rintro a ⟨_,_,_,_,_,_,_,_,_,ev⟩ l
    rw [fz]; simp [Exec.In,Exec.fp,ev,arrival,Ev.fp]
  · rintro a ⟨_,_,_,_,_,_,_,ev⟩ l
    rw [fz]; simp [Exec.In,Exec.fp,ev,passage,Ev.fp]
  · rintro a ⟨_,_,_,_,_,_,_,_,_,ev⟩ y _ _ _ hf hi
    have hb := (hf _).2 ((fz _).2 rfl)
    refine .inr ⟨by simp [Exec.obj,Exec.acc?,ev,arrival,Op.obj,Upd.obj],?_,fun l => ?_⟩
    · rcases at_word all hb hi with ⟨_,_,_,_,_,_,_,_,_,he⟩|⟨_,_,_,_,_,_,_,he⟩
      · simp [Exec.obj,Exec.acc?,he,arrival,Op.obj,Upd.obj]
      · simp [Exec.obj,Exec.acc?,he,passage,Op.obj,Cond.obj]
    · rw [hf l,fz]; simp [Exec.In,Exec.fp,ev,arrival,Ev.fp]

theorem rules (all : Covered H c b) : (plan H c b).Rules H.X := by
  refine ⟨H.graph.finite_noninitial,fun _ _ => trivial,fun _ => trivial,fun _ => trivial,
    fun _ => show 0 < b.size by cases b <;> decide,fun _ _ => word all,?_,?_,?_,?_,?_,?_,
    fun _ h => by simp [plan,Mode.named] at h⟩
  · rintro ⟨⟩ _ _ _ ⟨_,_,_,_,site,_,rfl,_⟩
    exact site.member.lt
  · rintro ⟨⟩ m p a z ⟨t,i,u,v,A,ti,st,e⟩ ⟨s,j,x,y,B,tj,ss,f⟩
    obtain rfl := A.member.inj B.member (A.block.trans B.block.symm) (st.trans ss.symm)
    obtain rfl := A.unique B (ti.trans tj.symm)
    obtain ⟨_,hr,hm⟩ := A.found
    exact CLC.one_own e f hr ⟨_,hm.1⟩
  · rintro ⟨⟩ m p n q a ⟨t,i,u,v,A,ti,st,e⟩ ⟨s,j,x,y,B,tj,ss,f⟩
    have same := e.symm.trans f
    simp only [Event.own.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,⟨_,rfl⟩,_⟩ := same
    exact ⟨ti.symm.trans tj,st.symm.trans ss⟩
  · rintro ⟨⟩ _ _ _ ⟨_,_,_,_,_,_,_,e⟩
    exact ⟨.thread,_,none,_,by rw [Exec.acc?,e]; rfl,trivial⟩
  · rintro ⟨⟩ m q ⟨t,i,u,v,A,tm,ev⟩
    obtain ⟨r,hr,hm⟩ := A.found
    obtain ⟨a,ha⟩ := H.earlier ev (.inr ⟨rfl,show 2 < 3 by decide⟩)
      (n := 2) (j := 0) (z := arrival c b u) (by simp [ownAt,hr,hm.1])
    have value : H.X.rv a = u := by simp [Exec.rv,Exec.acc?,ha,arrival,Op.rv?]
    refine .inr ⟨rfl,_,_,a,tm.symm,⟨t,i,u,v,A,rfl,rfl,ha⟩,?_,?_⟩
    · exact H.ok.causalPo_cause
        (H.graph.access_order ha ev (.inr ⟨rfl,by decide⟩)
          (by simp [tcgen05,ha,ev,arrival,passage]) (by simp [allocator,tcgen05,ha,arrival]))
        (by simp [proxy,ha,arrival]) (by simp [proxy,ev,passage])
    · rw [value]; exact ⟨_,_,_,_,_,_,ev⟩
  · rintro ⟨⟩ m p a ⟨t,i,u,v,A,tm,_,ev⟩ _
    obtain ⟨j,lt,eq,r,x,y,hr,hm⟩ := previous tm
    obtain ⟨q,hq⟩ := H.earlier ev (.inl lt) (n := 3) (j := 0)
      (z := passage c b x y) (by simp [ownAt,hr,hm.2])
    refine ⟨q,⟨t,j,x,y,⟨A.block,A.member,r,hr,hm⟩,congrArg Nat.succ eq,hq⟩,?_⟩
    exact .single (.inl (.inl ⟨.inl (by simp [Exec.blocks,Exec.acc?,hq,passage,Op.blocks]),
      H.po hq ev (.inl lt),.inl (by simp [Exec.acq,Exec.acc?,hq,passage,Op.acq])⟩))

end Lachesis.SparseAttention.Named
#print axioms Lachesis.SparseAttention.Named.rules
