import Kernels.SparseAttention.Guide
import Kernels.SparseAttention.Entrance
import Kernels.SparseAttention.Parameters

/-! # Steps outside a warp meeting -/

namespace Lachesis.SparseAttention.History
open Front Warp CLC

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {m p i j c w n phase seat tx : Nat} {q : Tree} {r : Rec}
    {x : Tree.Item} {a : Action} {next : Told → Pick → Tree} {cs : List Call}

def Ready (H : History k d) (t : Thread k) (m p : Nat) (cs : List Call) (q : Tree) : Prop :=
  ∀ lo, H.Guide t lo m p cs q

structure Plain (c : Nat) (r : Rec) : Prop where
  alone : ∀ st ∈ r.own, ∀ l o ins, Ev.meet l o ins ∉ st
  same : receipt c r = false
  safe : r.fails = false

theorem Plain.no_meet (h : Plain c r) {l o ins} : ¬MeetR r l o ins := by
  rintro ⟨_,_,eq⟩
  obtain ⟨st,hs,he⟩ := Option.bind_eq_some_iff.mp eq
  exact h.alone _ (List.mem_of_getElem? hs) _ _ _ (List.mem_of_getElem? he)

theorem Ready.solo (no : a.meets = 0) (shape : ∀ x : Tree.Item,
    x.AtNode m a x.recd → Plain t.1 x.recd)
    (good : ∀ {lo j x}, H.AtStep t lo m p a j x → H.Here t j → a.check x.told x.pick)
    (more : ∀ u v, H.Ready t m p cs (next u v)) :
    H.Ready t m p cs (.ask a next) := by
  intro lo
  refine .step ?_ ?_ ?_
  · intro j x h
    exact ⟨fun he => (he no).elim,fun _ _ hx => ((shape x h.node).no_meet hx).elim⟩
  · intro j x h here _
    exact ⟨(shape x h.node).safe,by rw [h.node.2.1]; exact good h here⟩
  · intro j x h _ _
    rw [no,(shape x h.node).same]
    exact more _ _ _

theorem Ready.record {tick : Option MbOp} {f : Told → Rec}
    (plain : ∀ u, Plain t.1 (f u)) (more : H.Ready t m p cs q) :
    H.Ready t m p cs (Tree.record tick f q) := by
  refine solo rfl ?_ (fun _ _ => trivial) (fun _ _ => more)
  intro x hx
  have e : x.recd = f x.told := hx.2.2.2
  exact e.symm ▸ plain _

theorem Ready.done : H.Ready t m p [] .done := fun _ => .done

theorem Ready.exit : H.Ready t m p [] Tree.exit :=
  .record (fun _ => ⟨by simp,rfl,rfl⟩) .done

theorem Ready.wait (more : H.Ready t m p cs q) :
    H.Ready t m p cs (Tree.wait c w phase q) := by
  refine record (fun _ => ⟨by simp,rfl,rfl⟩) more

theorem Ready.arrive (more : H.Ready t m p cs q) :
    H.Ready t m p cs (Tree.arrive c w phase seat tx q) := by
  refine record (fun _ => ⟨by simp,rfl,rfl⟩) more

theorem Ready.fence {f : Fence} (more : H.Ready t m p cs q) :
    H.Ready t m p cs (Tree.fence f q) := by
  refine record (fun _ => ⟨by simp,rfl,rfl⟩) more

theorem Ready.param {o : Nat} (more : H.Ready t m p cs q) :
    H.Ready t m p cs (Tree.param k o w q) := by
  refine solo rfl ?_ ?_ (fun _ _ => more)
  · intro x hx
    have e : x.recd = ⟨[[.acc ⟨parFp o w,.read .weak .ret (x.told.own 0)⟩]],[]⟩ := hx.2.2.2
    rw [e]
    refine ⟨by simp,?_,rfl⟩
    simp only [receipt,beq_eq_false_iff_ne]
    intro h
    have eq := congrArg List.length h
    simp only [parFp,smBytesAt,List.length_map,List.length_range] at eq
    subst w
    have e := congrArg (·[0]?) h
    simp [parFp,smBytesAt,sm,List.range_succ_eq_map] at e
  · intro lo j x h here y hy
    have e : x.recd = ⟨[[.acc ⟨parFp o w,.read .weak .ret (x.told.own 0)⟩]],[]⟩ := h.node.2.2.2
    obtain rfl : y = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy)
    exact H.params here (h.hr.trans (congrArg some e)) _

theorem Ready.reply {raw : Nat} (A : CLC.Started H H.start)
    (task : (tasks k H.runs t.1)[p]? = some raw) (more : H.Ready t m (p+1) cs q) :
    H.Ready t m p cs (Tree.response t.1 p seat raw q) := by
  refine wait ?_
  intro lo
  refine .step ?_ ?_ ?_
  · intro j x h
    have e : x.recd = Shield.toldRec t.1 (x.told.own 0) := h.node.2.2.2
    refine ⟨fun h => (h rfl).elim,?_⟩
    rw [e]
    rintro _ _ ⟨_|_,_|_,eq⟩ <;> simp [Shield.toldRec] at eq
  · intro j x h here _
    exact A.good h.hr here h.node h.receipts task
  · intro j x h _ _
    have e : x.recd = Shield.toldRec t.1 (x.told.own 0) := h.node.2.2.2
    rw [e,receipt_load,if_pos rfl]
    exact more.arrive _

end Lachesis.SparseAttention.History
