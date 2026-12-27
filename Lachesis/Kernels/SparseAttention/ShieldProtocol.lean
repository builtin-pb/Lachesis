import Kernels.SparseAttention.ShieldRest

/-! # Protocol of arbitrary issued prefixes after the prologue

The last record may be only partially performed, with its gather
shuffle or election not yet known. No hypothesis on those results is
needed until a subsequent step uses them. -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}
  {n m : Nat} {rs : List Rec}

set_option maxHeartbeats 1800000 in
theorem Round.record (h : Setup k d) (hs : Round t n s) (hn : Next (env k d t) s r z) :
    Letter t n (part s.pc) r (tally s.pc n) (after s.pc) := by
  by_cases hp : s.pc ∈ special
  swap
  · exact hs.other h hn hp
  obtain ⟨ht,hw⟩ := hs.eligible h hp
  simp only [special,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · rw [e]
    obtain ⟨_,_,rfl⟩ := hs.wait h hn e (w := 229624) (phase := n+1)
      rfl rfl rfl rfl (by decide) (response_phase n)
    exact .wait ht (by split <;> first | rfl | omega)
  · rw [e]
    obtain ⟨_,rfl⟩ := hs.told h hn e rfl rfl
    exact .told ht
  · rw [e]
    obtain ⟨_,rfl⟩ := hs.arrive h hn e (w := 229632) (tx := 0) rfl rfl rfl (by decide) (by decide)
    exact .note ht
  · rw [e]
    obtain ⟨_,_,rfl⟩ := hs.wait h hn e (w := 229624) (phase := n+1)
      rfl rfl rfl rfl (by decide) (response_phase n)
    exact .wait ht (by split <;> first | rfl | omega)
  · rw [e]
    obtain ⟨_,rfl⟩ := hs.told h hn e rfl rfl
    exact .told ht
  · rw [e]
    obtain ⟨_,rfl⟩ := hs.arrive h hn e (w := 229632) (tx := 0) rfl rfl rfl (by decide) (by decide)
    exact .note ht
  · rw [e]
    obtain ⟨_,_,rfl⟩ := hs.wait h hn e (w := 229624) (phase := n+1)
      rfl rfl rfl rfl (by decide) (response_phase n)
    exact .wait ht (by split <;> first | rfl | omega)
  · rw [e]
    obtain ⟨_,rfl⟩ := hs.told h hn e rfl rfl
    exact .told ht
  · rw [e]
    obtain ⟨_,rfl⟩ := hs.arrive h hn e (w := 229632) (tx := 0) rfl rfl rfl (by decide) (by decide)
    exact .note ht
  · rw [e]
    obtain ⟨_,_,rfl⟩ := hs.wait h hn e (w := 229624) (phase := n+1)
      rfl rfl rfl rfl (by decide) (response_phase n)
    exact .wait ht (by split <;> first | rfl | omega)
  · rw [e]
    obtain ⟨_,rfl⟩ := hs.told h hn e rfl rfl
    exact .told ht
  · rw [e]
    obtain ⟨_,rfl⟩ := hs.arrive h hn e (w := 229632) (tx := 0) rfl rfl rfl (by decide) (by decide)
    exact .note ht
  · rw [e]
    have odd : Phase.odd .parity (1-n%2) = (n%2 == 0) := by
      rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h] <;> rfl
    obtain ⟨_,_,rfl⟩ := hs.wait h hn e (w := 229632) (phase := n) rfl rfl rfl rfl (by decide) odd
    exact .ready (hw.mpr (by omega))
  · rw [e]
    rw [proxy h hn e]
    exact .fence (hw.mpr (by omega))
  · rw [e]
    obtain ⟨_,_,rfl⟩ := hs.ask h hn e rfl rfl rfl
    exact .ask (hw.mpr (by omega))
  · rw [e]
    obtain ⟨_,rfl⟩ := hs.arrive h hn e (w := 229624) (tx := 16) rfl rfl rfl (by decide) (by decide)
    exact .pledge (hw.mpr (by omega))
  · rw [e]
    obtain ⟨_,_,rfl⟩ := hs.wait h hn e (w := 229624) (phase := n+1)
      rfl rfl rfl rfl (by decide) (response_phase n)
    exact .wait ht (by split <;> first | rfl | omega)
  · rw [e]
    obtain ⟨_,rfl⟩ := hs.told h hn e rfl rfl
    exact .told ht
  · rw [e]
    obtain ⟨_,rfl⟩ := hs.arrive h hn e (w := 229632) (tx := 0) rfl rfl rfl (by decide) (by decide)
    exact .note ht
  · rw [e]
    obtain ⟨_,_,rfl⟩ := hs.wait h hn e (w := 229624) (phase := n+1)
      rfl rfl rfl rfl (by decide) (response_phase n)
    exact .wait ht (by split <;> first | rfl | omega)
  · rw [e]
    obtain ⟨_,rfl⟩ := hs.told h hn e rfl rfl
    exact .told ht
  · rw [e]
    obtain ⟨_,rfl⟩ := hs.arrive h hn e (w := 229632) (tx := 0) rfl rfl rfl (by decide) (by decide)
    exact .note ht

private theorem collect (h : Setup k d) (hs : Round t n s)
    (hr : RunBy (Out (env k d t) t) s rs z) {tail : List Rec}
    (hl : tail = [] ∨ ∃ r y, tail = [r] ∧ Next (env k d t) z r y) :
    Letters t n (part s.pc) (rs ++ tail) := by
  induction rs generalizing n s with
  | nil =>
    cases hr
    rcases hl with rfl | ⟨_,_,rfl,hn⟩
    · exact .nil
    · exact .cons (hs.record h hn) .nil
  | cons r rs ih =>
    obtain ⟨s',hn,hr⟩ := hr
    refine .cons (hs.record h hn.1.1) ?_
    by_cases hend : s'.pc = 3212
    · cases rs with
      | nil =>
        cases hr
        rcases hl with rfl | ⟨_,_,rfl,h'⟩
        · exact .nil
        · have := (next_goes h h').1; omega
      | cons =>
        obtain ⟨_,h',_⟩ := hr
        have := (next_goes h h'.1.1).1
        omega
    obtain ⟨g,b,he⟩ := along (next_goes h hn.1.1).2.2 hend
    obtain ⟨hs',he⟩ := hs.next h hn he
    rw [he]
    exact ih hs' hr

theorem letters (h : Setup k d) (hs : At (fun _ => True) s 126 m (common t))
    (hr : RunBy (Out (env k d t) t) s rs z) : Letters t 0 0 rs := by
  have hl := collect h (Round.start h hs) hr (tail := []) (.inl rfl)
  rw [hs.pc,List.append_nil] at hl
  exact hl

theorem letters_last (h : Setup k d) (hs : At (fun _ => True) s 126 m (common t))
    (hr : RunBy (Out (env k d t) t) s rs z) {y : State} (step : Next (env k d t) z r y) :
    Letters t 0 0 (rs ++ [r]) := by
  have hl := collect h (Round.start h hs) hr (tail := [r]) (.inr ⟨_,_,rfl,step⟩)
  rw [hs.pc] at hl
  exact hl

end Lachesis.SparseAttention.Shield
#print axioms Lachesis.SparseAttention.Shield.letters_last
