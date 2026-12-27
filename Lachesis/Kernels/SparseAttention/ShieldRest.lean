import Kernels.SparseAttention.ShieldClear
import Kernels.SparseAttention.ShieldRecords

/-! # Ordinary records and eligibility for the response loop -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}
  {n p : Nat}

private theorem away (h : Setup k d) (hk : Round t n s)
    (hn : Next (env k d t) s r z)
    (hc : clearAt s.pc (line s.pc).2 = true)
    (no : ∀ a mb cm, (line s.pc).2 ≠ .tryCancel a mb cm) : Clear r ∧ r.NoCancel := by
  have valid {s' : State} {r : Rec} {z : State} (he : s'.pc = s.pc)
      (hf : ∀ a v, s.regs a = some v → s'.regs a = some v)
      (hv : Valid (env k d t) s' r z) : Clear r ∧ r.NoCancel := by
    obtain ⟨g,i,hl,_⟩ := Warp.stepFacts hv
    have ht := (line_at h hl).2
    rw [he] at ht
    unfold Valid at hv
    rw [hl] at hv
    rcases post_of_step hv with ⟨_,told,pick,hs⟩|⟨_,rfl,rfl⟩
    · rw [ht] at hc no
      refine ⟨clear_step h (addressed h hk.known hk.zone hf) hc hs,?_⟩
      by_cases he : i = .exit
      · subst i
        cases hs
        simp [StepOut.NoCancel]
      have hb := Instr.step_common no he hs
      exact fun st hst x hx => by simpa using hb st hst _ hx
    · exact ⟨.nil,by simp [StepOut.NoCancel]⟩
  rcases hn with hn | hn
  · exact valid rfl (fun _ _ h => h) hn
  cases hn with
  | error => exact ⟨Clear.nil.fail,by simp [StepOut.NoCancel,StepOut.fail]⟩
  | @unset _ _ r b full _ _ _ fill does _ =>
    obtain ⟨ha,hb⟩ := valid (s' := {s with regs := full}) (z := b) rfl fill does
    refine ⟨ha.fail,fun st hst raw => ?_⟩
    rcases List.mem_append.mp (show st ∈ r.own ++ [[.fail]] from hst) with hst|hst
    · exact hb st hst raw
    · obtain rfl := List.mem_singleton.mp hst
      simp

theorem Round.other (h : Setup k d) (hs : Round t n s) (hn : Next (env k d t) s r z)
    (hp : s.pc ∉ special) : Letter t n (part s.pc) r (tally s.pc n) (after s.pc) := by
  have hc := lines_clear hs.pc (next_goes h hn).1 hp
  simp only [ordinary,Bool.and_eq_true,Bool.not_eq_true',nbeq] at hc
  obtain ⟨⟨⟨ht,hf⟩,ha⟩,hc⟩ := hc
  obtain ⟨hc,hb⟩ := away h hs hn hc (by intro a b c he; rw [he] at ht; cases ht)
  rw [tally,hf,ha]
  exact .other hc hb

private theorem roles : (special.all fun p => (List.range 384).all fun x =>
    !(zone p).has x || ((Nat.blt x 256 || (inRange x 256 288 && inRange p 2435 2827) ||
      inRange x 288 297 || inRange x 320 384) && (Nat.beq x 296 == inRange p 2966 2998))) = true := by
  decide +kernel

theorem Round.eligible (h : Setup k d) (hs : Round t n s) (hp : s.pc ∈ special) :
    Reader t ∧ (t.2.val = 296 ↔ 2966 ≤ s.pc ∧ s.pc < 2998) := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp roles _ hp) _
    (List.mem_range.mpr (h.thread t))
  rw [hs.zone,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at hh
  have he := hh.2
  rw [Bool.eq_iff_iff,nbeq,inRange,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at he
  refine ⟨?_,he⟩
  have hr := hh.1
  simp only [inRange,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hr
  unfold Reader wp ln
  rcases hr with ((hr | hr) | hr) | hr
  · exact .inl (by omega)
  · exact .inr (.inl ⟨by omega,hs.vote.2.2.2.2.2.2 hr.2.1 hr.2.2⟩)
  · exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr (by omega)))

end Lachesis.SparseAttention.Shield
