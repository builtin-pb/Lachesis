import Kernels.FA4SplitContext.CombineCopies
import Kernels.FA4SplitContext.CombineRows

/-! # The guarded log copy C218–230

The dividend here uses the producer's low three bits, not its warp.
The head and query index become the warp's after transposition.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow

variable {L Q T : Type} {e : Env Nat L} {Ok : State → StepOut L → Prop}
  {P : Plan L Q T} {K : State → Prop} {n m W : Nat} {b : Regs} {q : Q}

set_option maxHeartbeats 1600000 in
theorem log_copy (code : OfText e combine.line 567 W)
    {s u nq start pitch stride base sh : Nat} {src dst : List L}
    (hs : s < 9) (pos : 0 < nq) (nn : nq ≤ 1024) (hu : u < 16*nq)
    (split : b.lookup 156 = some s) (localRow : b.lookup 162 = some u)
    (queries : b.lookup 151 = some nq) (offset : b.lookup 149 = some start)
    (pitchR : b.lookup 9 = some pitch) (strideR : b.lookup 8 = some stride)
    (logs : b.lookup 10 = some base) (stage : b.lookup 161 = some sh)
    (fits : base + (stride*(u/nq)+(pitch*s+start)+u%nq)*4 < 2^64) (room : sh < 2^32)
    (read : e.bytes (.sp .global) 4 4 (base + (stride*(u/nq)+(pitch*s+start)+u%nq)*4) = some src)
    (write : e.bytes (.sp .shared) 4 4 sh = some dst)
    (next : ∀ v, ∃ tg q', P.does m q (copiedBytes src dst v) tg m q' ∧
      let j := pitch*s+start
      let k := stride*(u/nq)+j
      Go e Ok P K n 185 m ((175,base+(k+u%nq)*4)::(174,(k+u%nq)*4)::(173,k+u%nq)::
        (172,k)::(171,u/nq)::(170,j)::(169,s)::(168,u%nq)::(167,u%nq)::
        (166,u/nq*nq)::(165,u/nq)::b) q') :
    Go e Ok P K (n+13) 171 m b q := by
  refine Go.any (ns := [u,nq]) code rfl rfl ?_ rfl
    ⟨_,(gives_apply (div_ok (w := 32) (y := nq) (by omega))).2 rfl⟩ ?_
  · simp [vals,opd,localRow,queries]
  intro h div
  refine Go.any (ns := [h,nq]) code rfl rfl ?_ rfl ⟨_,(gives_apply rfl).2 rfl⟩ ?_
  · simp [vals,opd,List.lookup_cons,queries]
  intro t mul
  refine Go.any (ns := [u,t]) code rfl rfl ?_ rfl ⟨_,(gives_apply rfl).2 rfl⟩ ?_
  · simp [vals,opd,List.lookup_cons,localRow]
  intro i sub
  obtain ⟨rfl,rfl⟩ := row_div pos nn hu div mul sub
  have prod := Nat.div_mul_le_self u nq
  rw [gives_apply rfl,a_mul,Nat.mod_eq_of_lt (by omega)] at mul
  subst t
  have hi := Nat.mod_lt u pos
  have hh := Nat.div_le_self u nq
  refine Go.alu (ns := [u%nq]) code rfl rfl rfl rfl rfl (cvt_s (by omega)) ?_
  refine Go.alu (ns := [s]) (w := s) code rfl rfl ?_ rfl rfl ?_ ?_
  · simp [vals,opd,List.lookup_cons,split]
  · rw [a_cvt]; omega
  refine Go.alu (ns := [pitch,s,start]) (w := pitch*s+start) code rfl rfl ?_ rfl rfl ?_ ?_
  · simp [vals,opd,List.lookup_cons,pitchR,offset]
  · rw [a_mad,Nat.mod_eq_of_lt (by omega)]
  refine Go.alu (ns := [u/nq]) code rfl rfl rfl rfl rfl (cvt_s (by omega)) ?_
  refine Go.alu (ns := [stride,u/nq,pitch*s+start]) (w := stride*(u/nq)+(pitch*s+start))
    code rfl rfl ?_ rfl rfl ?_ ?_
  · simp [vals,opd,List.lookup_cons,strideR]
  · rw [a_mad,Nat.mod_eq_of_lt (by omega)]
  let k := stride*(u/nq)+(pitch*s+start)
  refine Go.alu (ns := [k,u%nq]) (w := k+u%nq) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_add,Nat.mod_eq_of_lt (by unfold k; omega)]
  refine Go.alu (ns := [k+u%nq,2]) (w := (k+u%nq)*4) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_shl (P := 4) (by decide),Nat.mod_eq_of_lt (by unfold k; omega)]
  refine Go.alu (ns := [base,(k+u%nq)*4]) (w := base+(k+u%nq)*4) code rfl rfl ?_ rfl rfl ?_ ?_
  · simp [vals,opd,List.lookup_cons,logs,k]
  · rw [a_add,Nat.mod_eq_of_lt fits]
  refine copy_step code rfl rfl (.inl rfl) ?_ ?_ read write ?_
  · exact address (x := base+(k+u%nq)*4) rfl (Int.add_zero _) fits
  · exact address (x := sh) (by simp [List.lookup_cons,stage]) (Int.add_zero _) room
  intro v
  obtain ⟨tg,q',act,go⟩ := next v
  exact ⟨tg,q',act,Go.jump code rfl rfl go⟩

end Lachesis.FA4SplitContext.Combine
