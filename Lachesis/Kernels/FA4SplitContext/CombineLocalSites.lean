import Kernels.FA4SplitContext.CombineLocal

/-! # Each possible store after C295, including an unset-source step -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow
open Dispatch (Record Location)
variable {S : Launches} {t : S.Thread} {s z : State} {r : Record} {op : Instr Reg}
  {c : Call} {a b d : Launched} {u : Nat} {y : Told} {p : Pick}
  (H : History c S a b d) (ht : t.1.val = 2)

private def sites := [299,304,364,401,436,471,519]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1500000 in
private theorem all_sites : (List.range' 244 (567-244)).all
    (fun pc => sites.contains pc || quiet (combine.line pc).2) = true := by decide +kernel

private theorem val_at {pc reg v : Nat} {off : Int} (h : Holds t.2.2.val u pc s)
    (mem : reg ∈ live pc) (eq : (value t.2.2.val u reg : Int) + off = v) (fit : v < 2^32) :
    s.val (S.prog.env t) (.disp reg 32 off) = some v := by
  rw [TState.val,h reg mem]
  change some (ofInt 32 ((value t.2.2.val u reg : Int)+off)) = some v
  rw [ofInt_add eq fit]

private theorem store_at {ptr src n fp}
    (h : Instr.step (S.prog.env t) s y p (.st .weak (.sp .shared) 4 ptr [src]) = some (r,z))
    (addr : s.val (S.prog.env t) ptr = some n)
    (mem : (S.prog.env t).bytes (.sp .shared) 4 4 n = some fp)
    (site : s.pc = 299 ∧ fp = localBytes t (4*slot (producer t.2.2.val)) 4 ∨
      s.pc = 304 ∧ fp = indexBytes t) : Writes t s.pc r := by
  simp only [Instr.step,addr,Option.bind_eq_bind,Option.bind_some,List.length_singleton,
    Env.elems_one,mem,Option.map_some,List.mapM_cons,List.mapM_nil,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,rfl,_⟩ := h
  refine ⟨?_,by simp⟩
  intro q hq _ x j hj
  simp at hq
  obtain ⟨a,_,pair,rfl⟩ := hq
  cases List.mem_singleton.mp (List.of_mem_zip pair).1
  exact site

include H ht

private theorem ring_at {ptr src}
    (h : Instr.step (S.prog.env t) s y p (.cpAsync ptr src 16 (.imm 16)) = some (r,z)) (n : Nat)
    (addr : s.val (S.prog.env t) ptr = some (1024 + ring n t.2.2.val)) : Writes t s.pc r := by
  obtain ⟨lane,dyn⟩ := H.combine_thread ht
  have rb := ring_bounds lane n
  have mem : (S.prog.env t).bytes (.sp .shared) 16 16 (1024+ring n t.2.2.val) =
      some (stage t n) := H.shared_bytes t (by decide) rb.2.2 (by decide) (by rw [dyn]; exact rb.2.1)
  have exact_ : (stage t n).take 16 = stage t n := List.take_of_length_le (Env.bytes_get mem).1.le
  have imm : s.val (S.prog.env t) (.imm 16) = some 16 := rfl
  simp only [Instr.step,imm,addr,mem,exact_,Option.bind_eq_bind,Option.bind_some,
    show 16%2^32 = 16 by decide,guard,le_refl,↓reduceIte,show 16 ≠ 0 by decide,lt_self_iff_false,
    List.append_nil,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,rfl,_⟩ := h
  refine ⟨by simp,?_⟩
  intro q hq wr
  simp at hq
  rcases hq with rfl|rfl
  · cases wr
  exact ⟨n,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1900000 in
private theorem site {pc : Nat} (eq : s.pc = pc) (cursor : u < 4)
    (hold : Holds t.2.2.val u pc s)
    (h : Instr.step (S.prog.env t) s y p (combine.line pc).2 = some (r,z))
    (mem : pc ∈ sites) : Writes t s.pc r := by
  have lane := (H.combine_thread ht).1
  have bound := slot_lt (t:=producer t.2.2.val) (by unfold producer; omega)
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact store_at h (val_at hold (by decide) (Int.add_zero _) (by simp only [value]; omega))
      (H.log_word ht) (.inl ⟨eq,rfl⟩)
  · exact store_at h (val_at hold (by decide) (by rfl) (by omega))
      (H.combine_index ht) (.inr ⟨eq,rfl⟩)
  · exact ring_at H ht h 3 (val_at hold (by decide)
      (by simp only [value,ring]; omega) (by unfold ring; omega))
  · exact ring_at H ht h 0 (val_at hold (by decide)
      (by simp only [value,ring]; omega) (by unfold ring; omega))
  · exact ring_at H ht h 1 (val_at hold (by decide)
      (by simp only [value,ring]; omega) (by unfold ring; omega))
  · exact ring_at H ht h 2 (val_at hold (by decide)
      (by simp only [value,ring]; omega) (by unfold ring; omega))
  · exact ring_at H ht h u (val_at hold (by decide)
      (by simp only [value,ring]; omega) (by unfold ring; omega))

private theorem valid (held : StateOk t.2.2.val s) (later : 244 ≤ s.pc)
    (hv : Valid (S.prog.env t) s r z) : Writes t s.pc r := by
  unfold Valid at hv
  split at hv
  next g i hl =>
    rcases post_of_step hv with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
    · obtain ⟨lim,u,hu,hold⟩ := held
      have room : s.pc < 567 := by
        rcases lim with ⟨_,hi⟩|end_
        · exact hi
        have eq : (S.prog.env t).code.length = 569 := by
          rw [(CScan.code H ht).1,List.length_append,combine.body]; simp
        have := (List.getElem?_eq_some_iff.mp hl).1
        omega
      have li := (CScan.text H ht).code (Nat.blt_eq.mpr room)
      rw [show i = (combine.line s.pc).2 from congrArg Prod.snd (Option.some.inj (hl.symm.trans li))] at h
      have allowed := List.all_eq_true.mp all_sites s.pc
        (List.mem_range'_1.mpr ⟨later,by omega⟩)
      rcases Bool.or_eq_true_iff.mp allowed with yes|no
      · exact site H ht rfl hu hold h (List.contains_iff_mem.mp yes)
      exact away H no h
    exact ⟨by simp,by simp⟩
  next => contradiction

theorem writes (held : StateOk t.2.2.val s) (later : 244 ≤ s.pc)
    (n : Next (S.prog.env t) s r z) : Writes t s.pc r := by
  rcases n with h|h
  · exact valid H ht held later h
  cases h with
  | error => exact ⟨by simp [StepOut.fail],by simp [StepOut.fail]⟩
  | @unset _ _ _ _ regs _ _ _ fill valid_ _ =>
    have filled : StateOk t.2.2.val {s with regs} := by
      obtain ⟨lim,u,hu,hold⟩ := held
      exact ⟨lim,u,hu,fun d hd => fill _ _ (hold d hd)⟩
    exact (valid H ht filled later valid_).failed

end Lachesis.FA4SplitContext.Combine.Shared

#print axioms Lachesis.FA4SplitContext.Combine.Shared.writes
