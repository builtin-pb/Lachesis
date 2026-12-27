import Kernels.SparseAttention.CancelOrder

/-! # The word at a response site is the word in the schedule -/

namespace Lachesis.SparseAttention.CLC
open Front Shield Exec

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {start : Thread k → Nat} {i j n m raw : Nat} {s e : H.E} {v : Val} {r : Rec}

namespace Clock
variable {C : Clock H start}

/-- At the thread's response, the write of precisely the matching
request reaches the reader. All other writes are ordered before
that one or after the read, with the crossing fence in the latter case. -/
theorem read_result (C : Clock H start)
    (he : H.X.ev e = .own t (t,i) 0 (loaded t.1 v)) :
    ∃ n raw, C.Hit t i n 5 ∧ (answers k H.runs t.1)[n]? = some raw ∧
      v = .num raw ∧ ∃ s w, Written H.X t.1 raw s w ∧ H.X.Cause w e := by
  obtain ⟨n,hr,ht⟩ := C.read_hit he
  obtain ⟨u,l,x,s,a,w,hu,hx,ha,path,_⟩ := waited_for (n := n) hr.toSite
    (by have := hr.last (by decide); omega) he (by simp [tcgen05,he,loaded])
  have answer := hx.answer
  obtain ⟨z,hz⟩ := hx.written
  have cta : u.1 = t.1 := Fin.ext hu
  rw [cta] at hz answer
  refine ⟨n,x,hr,answer.1,?_,s,z,hz,hz.before_read ha he path⟩
  refine hz.value H.ok (local_of_execution H.graph t.1) answer.2 ha he path ?_
  intro z' hw ov ni ne
  obtain ⟨l,hz',hl⟩ := ov
  have fp : H.X.fp e = smBytesAt t.1 230688 16 := by simp [Exec.fp,he,loaded,Ev.fp]
  rw [Exec.In,fp,smBytesAt,List.mem_map] at hl
  obtain ⟨p,hp,rfl⟩ := hl
  rw [List.mem_range] at hp
  obtain ⟨b,j,m,y,s',hb,hy,other⟩ := C.writer hw ni (p := 230688+p) (by omega) hz'
  refine ⟨s',y,other,?_⟩
  rcases lt_trichotomy m n with lt|rfl|lt
  · obtain ⟨t',_,x',s'',a',w',hc,hq,hp,hb',_⟩ := hx.prior_signal lt
    obtain ⟨rfl,_⟩ := hy.eq hq (hb.trans (hc.trans hu).symm)
    rw [hu] at hp
    exact .inl ⟨a',w',hp,hb'⟩
  · obtain ⟨rfl,rfl⟩ := hy.eq hx (hb.trans hu.symm)
    have hz'' : Written H.X u.1 y s' z' := by rw [hu]; exact other
    have hz : Written H.X u.1 y s' z := by rw [hu]; exact hz
    exact (ne (hx.once hz'' hz)).elim
  · obtain ⟨f,g,hf,ct,pre,post⟩ := hy.fenced lt hb ht hr he
    exact .inr ⟨f,b,g,hf,ct,pre,post⟩

theorem read_task (C : Clock H start)
    (he : H.X.ev e = .own t (t,i) 0 (loaded t.1 v))
    (hn : ((H.runs t).take i).countP (receipt t.1) = n)
    (bound : n < (tasks k H.runs t.1).length) :
    ∃ raw, (tasks k H.runs t.1)[n]? = some raw ∧ v = .num raw := by
  obtain ⟨n',x,hx,ha,hv,_⟩ := C.read_result he
  obtain rfl := hn.symm.trans hx.receipts
  refine ⟨x, (get_replies bound).trans ?_,hv⟩
  rw [List.getD_eq_getElem?_getD,ha]
  rfl

end Clock

theorem Started.good (A : Started H start) {x : Tree.Item}
    (hr : (H.runs t)[i]? = some r) (here : H.Here t i)
    (site : x.AtNode m (Tree.read [smBytesAt t.1 230688 16]
      (fun u p => ∀ j < 1, values 16 u p j = raw)) r)
    (hn : ((H.runs t).take i).countP (receipt t.1) = n)
    (task : (tasks k H.runs t.1)[n]? = some raw) : x.Good := by
  obtain ⟨_,ha,hx,hs⟩ := site
  have eq : r = toldRec t.1 (x.told.own 0) := hs
  obtain ⟨e,he⟩ := here i le_rfl (p := 0) (q := 0)
    (z := loaded t.1 (x.told.own 0)) (by rw [own_at hr,eq]; rfl)
  obtain ⟨raw',h',hv⟩ := A.clock.read_task he hn (List.getElem?_eq_some_iff.mp task).1
  rw [task] at h'
  cases h'
  constructor
  · rw [hx,eq]; rfl
  · rw [ha]
    exact reply_check x.pick hv ((H.setup.tasks_jobs H.issued.2.2 t.1).width (List.mem_of_getElem? task))

end Lachesis.SparseAttention.CLC
#print axioms Lachesis.SparseAttention.CLC.Started.good
