import Kernels.FA4SplitContext.CombineFps
import Kernels.FA4SplitContext.CombineDestination
import Kernels.FA4SplitContext.CombineMemory
import Kernels.FA4SplitContext.Tile

/-! # Global confinement before selecting any non-parameter reply

This applies also after an invalid computation. The two store addresses
are protected by the checks in the kernel even if a load, ballot or
division used for scheduling were to give a spurious result.
-/

namespace Lachesis.FA4SplitContext.History
open Front Flow Exec Combine Combine.Control

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 2)
  {w : H.E} {q : S.Thread × Nat} {k : Nat} {y : Ev (Option Nat × Loc)}
  {l : Option Nat × Loc}

include H ht

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem combine_target {b : Access (Option Nat × Loc) Empty .thread}
    (event : H.X.ev w = .own t q k (.acc b))
    (writes : H.X.Writes w) (atW : H.X.In w l) (space : H.X.space l = .global) :
    ∃ x ∈ [Buffer.out,.lse], ∃ off, off + 4 ≤ c.bytes x ∧ b.fp = source c p.ℓ x off 4 := by
  obtain ⟨r,s,z,_,_,_,_,_,step,ln,i,j,_,_,hit,s₀,at₀,pre⟩ :=
    CScan.global H ht event writes atW space
  have init := Control.start at₀.pc at₀.kn
  have size : (S.prog.env t).code.length = 569 := by
    rw [(CScan.code H ht).1,List.length_append,combine.body]
    simp
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
  have mem : Ev.acc b ∈ r.own.flatten :=
    List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  rcases Control.position H ht ln with pc|pc
  · have T : Control.Text (S.prog.env t) 322 0 := ⟨CScan.text H ht,size,.inl rfl⟩
    obtain ⟨row,h,hr,hh,reg⟩ := Control.lse T H.contract.queries_le
      (fun _ hr _ hh => (H.combine_lse ht hr hh).2) _ _ at₀.pc at₀.kn init pre pc
    obtain ⟨bytes,fit⟩ := H.combine_lse ht hr hh
    have line : (S.prog.env t).code[s.pc]? =
        some (none,.st .weak (.sp .global) 4 (.disp 310 64 0) [.reg 288]) := by
      rw [pc]; exact T.code.code rfl
    have fps := next_fp line reg fit
      (ls:=[source c p.ℓ .lse (4*c.logIndex row h 0) 4])
      (by rw [List.length_singleton,Env.elems_one,bytes]; rfl) step mem
    refine ⟨.lse,by simp,_,?_,List.mem_singleton.mp fps⟩
    have le := Nat.mul_le_mul_right c.queries (show h+1 ≤ 16 from hh)
    rw [Nat.succ_mul] at le
    change _ ≤ 64*c.queries
    rw [Call.logIndex,Nat.mul_zero,Nat.zero_add]
    omega
  · have T : Control.Text (S.prog.env t) 564 0 := ⟨CScan.text H ht,size,.inr rfl⟩
    obtain ⟨row,h,u,hr,hh,reg⟩ := destination_ok T H.contract.queries_le
      (fun _ hr _ hh u => (H.combine_output ht u hr hh).1) _ _ at₀.pc at₀.kn init pre pc
    obtain ⟨fit,bytes⟩ := H.combine_output ht u hr hh
    have line : (S.prog.env t).code[s.pc]? =
        some (none,.st .weak (.sp .global) 4 (.disp 498 64 0) [.reg 314,.reg 315]) := by
      rw [pc]; exact T.code.code rfl
    have fps := next_fp line reg fit bytes step mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,outputBytes] at fps
    rcases fps with fps|fps <;> refine ⟨.out,by simp,_,?_,fps⟩
    all_goals
      change _ ≤ 4096*c.queries
      unfold Call.vector
      rw [Nat.zero_mul,Nat.zero_add]
      omega

theorem combine_global (event : H.X.ev w = .own t q k y)
    (writes : H.X.Writes w) (atW : H.X.In w l) (space : H.X.space l = .global) :
    ∃ x ∈ [Buffer.out,.lse], ∃ j < c.bytes x, AtByte f.ℓ (c.base x + j) l := by
  cases y with
  | acc b =>
    obtain ⟨x,hx,off,bound,eq⟩ := H.combine_target ht event writes atW space
    have fp := fp_own event
    change H.X.fp w = b.fp.map _ at fp
    rw [eq] at fp
    obtain ⟨j,hj,hit⟩ := (H.combine_bytes bound).2 _ fp atW
    rw [Nat.add_assoc] at hit
    exact ⟨x,hx,off+j,by omega,hit⟩
  | _ => simp [Writes,acc?,event] at writes

theorem combine_confined (th : H.X.thOf w = some t)
    (writes : H.X.Writes w) (atW : H.X.In w l) (space : H.X.space l = .global) :
    H.X.IsThread w ∧ (H.X.ctaOf w).1 = 2 ∧
      ∃ x ∈ [Buffer.out,.lse], ∃ j < c.bytes x, AtByte f.ℓ (c.base x + j) l := by
  cases ev : H.X.ev w with
  | init => simp [thOf,ev] at th
  | unit i b =>
    cases issue : H.X.ev i with
    | own u q k y =>
      simp [thOf,ev,issue] at th
      subst u
      exact (CScan.unit_not_global H ht ev issue writes atW space).elim
    | _ => simp [thOf,ev,issue] at th
  | own u q k y =>
    simp [thOf,ev] at th
    subst u
    refine ⟨⟨_,_,_,_,ev⟩,?_,H.combine_global ht ev writes atW space⟩
    obtain ⟨_,_,_,_,_,cta,_⟩ := H.graph
    simp only [ctaOf,thOf,ev,cta]
    exact ht

end Lachesis.FA4SplitContext.History

#print axioms Lachesis.FA4SplitContext.History.combine_confined
