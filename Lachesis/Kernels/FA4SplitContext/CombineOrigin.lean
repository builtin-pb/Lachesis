import Kernels.FA4SplitContext.CScanEntry
import Kernels.FA4SplitContext.PrepareOrigin

/-! # Combine's rendezvous words, even beyond the first incorrect reply

The two widths of cp.async use ordinary address translation. Neither
end of either copy can name a meeting location. The rest of the
instruction classification is shared with the scheduler.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front
open Dispatch (Location Record)
open Dispatch.Meet (Origin)

variable {c : Call} {S : Launches} {A B C : Launched} {t : S.Thread}
  {s z : TState Reg} {r : Record}

private def supported : Guard Reg × Instr Reg → Bool
  | (none,.bar (.imm 0) (.imm 0) .sync) => true
  | (_,.cpAsync _ _ 4 (.imm 4)) | (_,.cpAsync _ _ 16 (.imm 16)) => true
  | (_,.groupCommit false) => true
  | (_,.approx ..) => true
  | (_,i) => Dispatch.Bar.ordinary i

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1200000 in
private theorem body :
    (combine.program.body ++ ([(none,.asyncWait .start),(none,.bra 0)] : List (Guard Reg × Instr Reg))).all supported = true := by
  decide +kernel

set_option maxRecDepth 9000 in
theorem kind (H : History c S A B C) (ht : t.1.val = 2) {n : Nat} {g i}
    (hl : (S.prog.env t).code[n]? = some (g,i)) :
    (g,i) = (none,.bar (.imm 0) (.imm 0) .sync) ∨
      (∃ a b k, i = .cpAsync a b k (.imm k) ∧ (k = 4 ∨ k = 16)) ∨
      i = .groupCommit false ∨ (∃ g ftz d xs, i = .approx g ftz d xs) ∨ Dispatch.Bar.ordinary i = true := by
  rw [(CScan.code H ht).1] at hl
  have hi := List.all_eq_true.mp body (g,i) (List.mem_of_getElem? hl)
  unfold supported at hi
  split at hi
  · rename_i eq
    exact .inl eq
  · rename_i eq
    exact .inr (.inl ⟨_,_,4,(Prod.mk.inj eq).2,.inl rfl⟩)
  · rename_i eq
    exact .inr (.inl ⟨_,_,16,(Prod.mk.inj eq).2,.inr rfl⟩)
  · rename_i eq
    exact .inr (.inr (.inl (Prod.mk.inj eq).2))
  · rename_i eq
    exact .inr (.inr (.inr (.inl ⟨_,_,_,_,(Prod.mk.inj eq).2⟩)))
  · right; right; right; right; grind only

def Located (t : S.Thread) (r : Record) : Prop :=
  ∀ st ∈ r.unit, ∀ a ∈ st, ∀ l ∈ a.fp, ∃ w al n, (S.prog.env t).locate w al n = some l

private theorem vacant (h : r.unit = []) : Located (S:=S) t r := by
  simp [Located,h]

private theorem bytes {sp al n addr fp} (h : (S.prog.env t).bytes sp al n addr = some fp)
    {l} (hl : l ∈ fp) : ∃ w b x, (S.prog.env t).locate w b x = some l := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hl
  exact ⟨_,_,_,(Env.bytes_get h).2 i l hi⟩

private theorem cp {a b k y p} (size : k = 4 ∨ k = 16)
    (h : Instr.step (S.prog.env t) s y p (.cpAsync a b k (.imm k)) = some (r,z)) :
    Located (S:=S) t r ∧ Origin (S:=S) t r := by
  have hi : k < 2^32 := by omega
  have hn : k ≠ 0 := by omega
  have imm : s.val (S.prog.env t) (.imm k) = some k := rfl
  simp only [Instr.step,imm,Option.bind_eq_bind,Option.bind_some,Nat.mod_eq_of_lt hi,guard,
    le_refl,↓reduceIte,hn,lt_self_iff_false,List.append_nil,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,ld,_,_,_,rd,rfl,_⟩ := h
  refine ⟨?_,Prepare.unsupported (by simp)⟩
  intro st hst x hx l hl
  cases List.mem_singleton.mp hst
  rcases List.mem_cons.mp hx with rfl|hx
  · exact bytes rd hl
  cases List.mem_singleton.mp hx
  exact bytes ld (List.mem_of_mem_take hl)

variable (H : History c S A B C) (ht : t.1.val = 2)
include H ht

private theorem valid (hv : Valid (S.prog.env t) s r z) :
    Located (S:=S) t r ∧ Origin (S:=S) t r := by
  unfold Valid at hv
  split at hv
  next g i hl =>
    rcases post_of_step hv with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
    · rcases kind H ht hl with bar|⟨a,b,k,rfl,sz⟩|rfl|⟨fn,ftz,d,xs,rfl⟩|other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj bar
        rw [Dispatch.Bar.step (S.prog.env t)] at h
        split at h
        · cases h
          refine ⟨vacant rfl,?_⟩
          unfold Dispatch.Bar.arrival
          apply Prepare.origin_sync
          intro st hs e he
          simp [barEvs] at hs
          rcases hs with rfl|rfl <;> cases List.mem_singleton.mp he <;> simp [Ev.fp,History.bar]
        · cases h
          exact ⟨vacant rfl,Prepare.unsupported (by simp)⟩
      · exact cp sz h
      · cases h
        exact ⟨vacant rfl,Prepare.unsupported (by simp)⟩
      · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨_,_,_,_,_,_,rfl,_⟩ := h
        exact ⟨vacant rfl,Prepare.unsupported (by simp)⟩
      rcases Dispatch.Bar.source other h with loc|⟨_,_,_,v⟩
      · exact ⟨vacant loc.1,Prepare.placed loc⟩
      obtain ⟨empty,origin⟩ := Prepare.warp (by simp) v
      exact ⟨vacant empty,origin⟩
    · exact ⟨vacant rfl,Prepare.unsupported (by simp)⟩
  next => contradiction

theorem record {i : Nat} (hr : (H.runs t)[i]? = some r) :
    Located (S:=S) t r ∧ Origin (S:=S) t r := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := issues_at hz hr
  rcases step with v|f
  · exact valid H ht v
  cases f with
  | error => exact ⟨vacant rfl,Origin.failed (Prepare.unsupported (by simp))⟩
  | unset _ _ _ v _ =>
    obtain ⟨hs,orig⟩ := valid H ht v
    exact ⟨hs,Origin.failed orig⟩

end Lachesis.FA4SplitContext.Combine
