import Kernels.MegaMoeEightGpus.UseF
import Kernels.MegaMoeEightGpus.PlainV
import Kernels.MegaMoeEightGpus.PlainO
import Kernels.MegaMoeEightGpus.Between
import Kernels.MegaMoeEightGpus.FineT
import Kernels.MegaMoeEightGpus.OutAddr

/-! # What a kernel's uses of memory are, whatever its threads were told (`Uses`) -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The lines that store at the results or in the output are stores, not updates. -/
def stI : Instr Nat → Bool | .st .. => true | _ => false
theorem result_st : (siteL.all fun x => Nat.ble x.2.2.2 1965103872 || stI (line x.1).2 && (line x.1).1.isNone) = true ∧ (outLs.all fun p => stI (line p).2 && (line p).1.isNone) = true := by decide +kernel

namespace World
/-- What a store's line records there: writes of numbers. -/
theorem st_write {e : W.E} {m o : Nat} {t : Thread k} {i j : Nat} {a : Access Loc Empty .thread} (L : Lands W e m o t i j a) (h : (stI (line (W.pc t i)).2 && (line (W.pc t i)).1.isNone) = true) : (∃ n, W.H.wv e = .num n) ∧ ¬W.H.Reads e := by
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g, i0, hl⟩ : ∃ g i0, line (W.st t i).pc = (g, i0) := ⟨_, _, rfl⟩
  rw [show line (W.pc t i) = (g, i0) from hl] at h1 h2
  obtain rfl : g = none := h2
  cases i0 <;> first | (cases h1; done) | skip
  obtain ⟨rc, hr, hv, st, h3, h4⟩ := L.has
  obtain ⟨told, pick, hv⟩ := (W.nx hr).step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨v, -, ls, -, ys, -, rfl, -⟩ := hv
  simp only [List.mem_singleton] at h3; subst h3
  obtain ⟨⟨l, n⟩, -, h6⟩ := List.mem_map.1 h4
  injection h6 with h6; subst h6
  have ev := L.ev
  exact ⟨⟨_, by simp only [Exec.wv, Exec.acc?, ev, Op.mapR, Option.map_some]; rfl⟩, by simp [Exec.Reads, Exec.acc?, ev, Op.mapR, Op.reads]⟩

theorem tails : Tails W := fun hi hp => tail_src hi hp
/-- **A kernel's uses of memory**: from the lines alone, but that nobody reads the output, which needs its threads told right. -/
theorem uses : Uses W where
  stores := World.stores
  plain h1 h2 h3 := use_plain h1 h2 h3
  apart h1 h2 h3 h4 h5 h6 := use_apart h1 h2 h3 h4 h5 h6
  words {e q o} hM hmo hq ho hl := by
    refine use_data hM hmo hl fun hw ⟨i0, b, ev⟩ => ?_
    rcases put_site hM hw hq hl with ⟨_, _, _, _, L, -⟩ | ⟨-, -, h⟩
    · have := L.ev; rw [ev] at this; cases this
    · have ho : o < 155357952 := ho
      omega
  stored {e q o} hM hw hq ho hl := by
    rcases put_site hM hw hq hl with ⟨t, i, j, a, L, x, hx, h1, -, h2, h3⟩ | ⟨-, -, h⟩
    · have h4 := List.all_eq_true.1 result_st.1 x hx
      rw [Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h4
      exact (st_write L (by rw [← h1]; exact h4.resolve_left (by omega))).1
    · omega
  unread S N {e b} hM hl hr := by
    obtain ⟨t, i, j, a, L, h⟩ := out_only tails (told_all S N) hM (.inl hr) hl
    exact (st_write L (List.all_eq_true.1 result_st.2 _ h)).2 hr
  own hx hf {e p} hM hmo hl := (use_own hx hf hM hmo hl).imp_left fun h => by
    rcases h with ⟨c, -, o, ho, h⟩ | h | h
    exacts [.inl ⟨c, o, ho, h⟩, .inr (.inl h), .inr (.inr h)]
  nowhere hF {e} hM hmo h := use_nowhere hF hM hmo h
  update hM h := use_update hM h
end World
end Lachesis.MegaMoeEightGpus
