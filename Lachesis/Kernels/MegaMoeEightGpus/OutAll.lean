import Kernels.MegaMoeEightGpus.TailM
import Kernels.MegaMoeEightGpus.OutWords
import Kernels.MegaMoeEightGpus.PlainU
import Kernels.MegaMoeEightGpus.Turn

/-! # What a run that ends leaves (`Output`)

The parts of `Results.Output` put together, from what each launch shows of its own rows (`row_of`, `close_of`), of its own output (`out_there`, `out_last`) and of whom it writes to. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec World

namespace World
variable {k : Job} {C : Calls} {W : World k C}
theorem space_own (W : World k C) (p : Front.Loc) : W.H.space (k.own p) = k.g.d.V.spaceOf p := by
  obtain ⟨_, -, -, -, -, -, -, h, -⟩ := W.X.he
  rw [h]
  change ((some k.κ.val).bind (k.S.launches[·]?)).elim Space.global (·.d.V.spaceOf p) = _
  rw [Option.bind_some, List.getElem?_eq_getElem k.κ.isLt]; rfl

/-- **Of global memory a kernel touches only what lies in the allocations.** -/
theorem global_heap {e : W.E} (h : W.Mine e) (hm : W.H.IsMemOp e) {l : Loc} (hl : W.H.In e l) (hg : W.H.space l = .global) : ∃ m o, l = (none, .heap m o) := by
  obtain ⟨l0, hK, rfl⟩ := h.kind hm hl
  by_cases hp : ∃ j b, l0.2 = .heap j b
  · obtain ⟨o0, p⟩ := l0
    obtain ⟨j, b, rfl⟩ := hp
    obtain rfl : o0 = some k.κ.val := hK.mark
    exact ⟨_, _, byteOf_heap _ _ _⟩
  · have hb : k.byte l0 = l0 := byteOf_own fun j b e => hp ⟨j, b, e⟩
    rw [hb] at hg
    rcases hK with (⟨c, -, o, -, rfl⟩ | ⟨c, -, x, -, y, -, rfl⟩ | ⟨c, -, rfl | rfl⟩) | ⟨q, hq, y, rfl⟩ | ⟨i, y, h1, rfl⟩ | ⟨p, rfl, hw⟩
    · rw [(home_sm W _ _).2] at hg; cases hg
    · rw [space_own] at hg; cases hg
    · rw [space_own] at hg; cases hg
    · rw [space_own] at hg; cases hg
    · rw [space_own] at hg
      have hs := par_space q hq
      unfold Vars.spaceOf at hg
      rw [ite_eq_left] at hg
      · cases hg
      · rw [W.set.dec.vars]; exact List.any_eq_true.2 ⟨q, List.mem_append_left _ hq, by simp [hs]⟩
    · exact (hp ⟨_, _, rfl⟩).elim
    · rw [space_own] at hg
      cases p <;> first | (cases hg; done) | (cases hw; done)
theorem store_number {e : W.E} {t : Thread k} {i n q : Nat} (S : Stores W e t i n q) : ¬W.H.IsInit e ∧ ∃ y, W.H.wv e = .num y := by
  constructor
  · rintro ⟨_, _, h⟩; rw [S.ev] at h; cases h
  · simp only [Exec.wv, Exec.acc?, S.ev]; exact ⟨_, rfl⟩
end World

namespace Run
variable {S : Launches} {C : Calls} {X : Run S C}

/-- **In global memory only the buffers and the outputs are written.** -/
theorem only_written (R : X.Each Rooms) {e : X.E} {l : Loc} (hw : X.H.Writes e) (hi : ¬X.H.IsInit e) (hl : X.H.In e l) (hg : X.H.space l = .global) :
    (∃ r < 8, ∃ b < At.size, l = byte r b) ∨ ∃ j n, C.rows[j]? = some n ∧ ∃ r < 8, ∃ b < 2 * 7168 * n, l = byte (tensor j r .output) b := by
  obtain ⟨n, hn⟩ := of_some hi
  obtain ⟨κ, hκ, j, r, rfl | rfl⟩ := of_cases hn
  · obtain ⟨-, -, -, -, -, g⟩ := writer_use r.isLt hn (.inr hw)
    obtain ⟨-, o, rfl, -, h2⟩ := (g l hl).resolve_right fun h => h.1 hw
    exact .inl ⟨r, r.isLt, o, by unfold At.sharedInner at h2; unfold At.size; omega, rfl⟩
  · have h := X.ksetup hκ r.isLt
    have me := (mine_iff (h := h)).2 (hκ ▸ hn)
    obtain ⟨e1, e2⟩ := job_kernel hκ r.isLt
    obtain ⟨m, o, rfl⟩ := global_heap me (.inr hw) hl hg
    rcases kernel_byte h (hκ ▸ hn) (.inr hw) hl with h8 | ⟨x, hx, ho, -⟩
    · exact .inl ⟨m, h8, o, (R κ h ⟨e, me⟩ |>.abroad me (.inr hw) h8 hl).1, rfl⟩
    · right
      have ex : x = .output := by
        by_contra hx'
        have ht : (none, .heap m o) = tenOf ⟨S, κ⟩ x o := by unfold tenOf; rw [hx, ← h.number]
        rw [ht] at hl
        exact (R κ h ⟨e, me⟩ |>.matrices x hx' o me hl).2 hw
      subst ex
      have hr := h.rows
      rw [e1] at hr
      refine ⟨j, _, hr, r, r.isLt, o, by simpa [Arr.size] using ho, ?_⟩
      rw [hx, hκ]; rfl

/-- **Every byte of a buffer is a number at the end.** -/
theorem number_last (hx : S.prog.Executes X.all X.H) (fine : ¬X.H.Failed) (T : X.Each Sums) (N : MegaMoeEightGpus.Counted X) (U : X.Each Uses) (R : X.Each Rooms) {r b : Nat} (hr : r < 8) (hb : b < At.size) : ∃ e y, Last X.H e (byte r b) ∧ X.H.wv e = .num y := by
  obtain ⟨z, h1, h2, h3⟩ := X.some_last (none, .heap r b)
  have L : Last X.H z (byte r b) := ⟨h1, h2, fun e' h' hco => h3 e' (X.ha.wf.co_wf _ _ hco).2.1 h' hco⟩
  by_cases hi : X.H.IsInit z
  · obtain ⟨_, hC, -⟩ := X.hosted
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hC.buffers r hr).1 b hb)
    obtain ⟨l', a, ev⟩ := hi
    have : l' = (none, .heap r b) := by simpa [Exec.In, Exec.fp, ev, eq_comm] using h2
    subst this
    refine ⟨z, v.val, L, ?_⟩
    simp only [Exec.wv, ev]
    rw [X.init_ev ev]
    show (match S.init r b with | some n => Val.num n.val | none => .leftover) = _
    rw [hv]
  · obtain ⟨y, hy⟩ := numbers T N U R (fun hi hm hl hg => (own_safe hx fine U R hi hm hl hg).feed) hi h1 h2
    exact ⟨z, y, L, hy⟩

/-- **A run whose kernels have all finished has computed the layer.** -/
theorem output (E : X.Ended_) (D : AllDone X) : Output S C X.H := by
  obtain ⟨_, hC, -⟩ := X.hosted
  have ker : ∀ {j n}, C.rows[j]? = some n → ∀ {r}, r < 8 → ∃ (κ : Fin S.launches.length) (h : Setup ⟨S, κ⟩ C), (⟨S, κ⟩ : Job).j = j ∧ (⟨S, κ⟩ : Job).r = r ∧ (⟨S, κ⟩ : Job).rows = n := fun {j n} hj {r} hr => by
    have hlt := (List.getElem?_eq_some_iff.1 hj).1
    have lt : kernel j r < S.launches.length := by rw [hC.calls.2]; unfold kernel; omega
    have h := X.ksetup (κ := ⟨_, lt⟩) rfl hr
    obtain ⟨e1, e2⟩ := job_kernel (S := S) (κ := ⟨_, lt⟩) (j := j) rfl hr
    refine ⟨⟨_, lt⟩, h, e1, e2, ?_⟩
    have h1 := h.rows
    rw [e1, hj] at h1; exact (Option.some.inj h1).symm
  obtain ⟨κ0, _, h0, -⟩ := last_kernel E (r := 0) (by decide)
  have F0 := D κ0 h0
  refine ⟨fun j n hj r hr i hi => ?_, fun j n hj r hr b hb => ?_, fun r hr => ?_, fun e l hw hi hl hg => only_written E.rooms hw hi hl hg⟩
  · obtain ⟨κ, h, rfl, rfl, rfl⟩ := ker hj hr
    have R := row_of D (D κ h) hi
    exact ⟨R, fun q hq => close_of R hq⟩
  · obtain ⟨κ, h, rfl, rfl, rfl⟩ := ker hj hr
    have F := D κ h
    obtain ⟨e, t, i, m, q, b', hs, hb', rfl, -⟩ := out_there F (x := b) (by omega)
    obtain ⟨hi, y, hy⟩ := store_number hs
    exact ⟨e, y, (out_last F.told hs hb').1, hi, hy⟩
  · obtain ⟨h1, h2⟩ := words_end E hr
    exact ⟨h1, h2, fun b hb => number_last F0.runs F0.sound (fun κ h _ => (D κ h).totals.toSums) F0.counted E.uses E.rooms hr hb⟩
end Run
end Lachesis.MegaMoeEightGpus
