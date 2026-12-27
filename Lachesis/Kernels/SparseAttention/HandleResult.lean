import Kernels.SparseAttention.HandleLaw
import Kernels.SparseAttention.HandleCross

/-! # A performed load in warp two cannot return a nonzero base -/

namespace Lachesis.SparseAttention.History
open Front Warp Exec

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i j p : Nat} {r : Rec} {a b e : H.E} {v y : Val}

theorem handle_zero (hw : wp t = 2) (lt : i < j)
    (hb : H.X.ev b = .own t (t,i) 1 (.acc ⟨[.meet t.1 (wp t) full 3],
      .read (.strong .acquire .cta) (.wait (.reached 32)) v⟩))
    (he : H.X.ev e = .own t (t,j) p (.acc ⟨handle t.1,.read .weak .ret y⟩)) :
    y = .num 0 := by
  obtain ⟨u,l,z,x,hz,base⟩ := warp_grant hw hb
  have last : H.X.CausalPo b e := ⟨H.po hb he (.inl lt),by simp [allocator,tcgen05,hb],
    .inl (by simp [tcgen05,hb,he])⟩
  have cause := H.ok.base_cause (base.trans last.base) (by simp [proxy,hz])
    (by simp [proxy,he]) (by simp [address,hz,he])
  have len : (handle t.1).length = 4 := by simp [handle]
  have val : H.X.rv e = y := by simp [Exec.rv,Exec.acc?,he,Op.rv?]
  rw [← val]
  refine GatedDelta.read_bytes H.ok.wf (by simp [Reads,Exec.acc?,he,Op.reads])
    (ls := handle t.1) (by simp [Exec.fp,he,Ev.fp]) (fun l hl => ?_)
    (by simp [handle]) (by rw [len]; decide) fun q l w hq rf => ?_
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hl
    rw [H.graph.space]; rfl
  have hl := List.mem_of_getElem? hq
  have wy := H.ok.wf.rf_wf _ _ _ rf
  have ni : ¬H.X.IsInit w := by
    intro hi
    have wz : H.X.Writes z := by simp [Writes,Exec.acc?,hz,Op.writes]
    have zl : H.X.In z l := by simpa [Exec.In,Exec.fp,hz,Ev.fp] using hl
    have neq : w ≠ z := by rintro rfl; exact not_init_own hz hi
    have ne : e ≠ z := by rintro rfl; rw [hz] at he; cases he
    have co := H.ok.wf.co_init w z hi wz ⟨l,wy.2.2.1,zl⟩ neq
    exact H.ok.cohCause e z (.inr (.inr ⟨w,l,rf,zl,ne,co⟩)) cause
  obtain ⟨n,fp,wr,zero⟩ := handle_writer wy.1 ni wy.2.2.1 hl
  refine ⟨n,q,wr,by rw [fp]; exact hq,?_⟩
  have bnd := (List.getElem?_eq_some_iff.mp hq).1
  rw [len] at bnd
  obtain ⟨x,hx⟩ := Nat.dvd_of_mod_eq_zero zero
  rw [hx]
  unfold bits
  rw [Nat.zero_div,Nat.zero_mod,
    show (2 : Nat)^32 = 2^(8*q) * (2^(24-8*q) * 2^8) by rw [← pow_add,← pow_add]; congr 1; omega,
    mul_assoc,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)),Nat.mul_right_comm]
  exact Nat.mul_mod_left _ _

theorem received (hw : wp t = 2) {x : Tree.Item}
    (hr : (H.runs t)[i]? = some x.recd)
    (hx : x.recd = Tree.meetRecord t 3 119 0 true true [] true x.told)
    (hg : x.Good) (lt : i < j) (here : H.Here t j)
    (hj : (H.runs t)[j]? = some ⟨[[.acc ⟨handle t.1,.read .weak .ret y⟩]],[]⟩) :
    y = .num 0 := by
  have h := hg.1
  rw [hx] at h
  obtain ⟨b,hb⟩ := here i lt.le (p := 1) (q := 0)
    (z := .acc ⟨[.meet t.1 (wp t) full 3],
      .read (.strong .acquire .cta) (.wait (.reached 32)) (x.told.own 1)⟩)
    (by rw [own_at hr,hx]; exact Tree.meetRecord_wait (Tree.meetRecord_ok h).1)
  obtain ⟨e,he⟩ := here j le_rfl (p := 0) (q := 0)
    (z := .acc ⟨handle t.1,.read .weak .ret y⟩) (by rw [own_at hj]; rfl)
  exact handle_zero hw lt hb he

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.received
