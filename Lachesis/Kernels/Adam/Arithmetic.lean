import Kernels.Adam.Ownership

/-!
# Integer arithmetic of a chunk

Only the low word of the element count and chunk size is loaded. The
first signed test and the unsigned minimum compute the same positive
bound. A counter below that bound leaves room for four indices and the
next increment, even in the final, partially active iteration.
-/

namespace Lachesis.Adam

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {c i : Nat}

theorem start32_eval (hc : Setup ℓ d) : start32.eval (values ℓ t c) = first ℓ t.1 := by
  have := hc.bounds t.1
  exact Nat.mod_eq_of_lt (show first ℓ t.1 < 2^32 by omega)

theorem start64_eval (hc : Setup ℓ d) : start64.eval (values ℓ t c) = first ℓ t.1 := by
  have := hc.bounds t.1
  rw [start64, Term.eval, start32_eval hc, cvt_s (by omega)]

theorem limit_eval (hc : Setup ℓ d) (sg : Bool) :
    (limit sg).eval (values ℓ t c) = count ℓ t.1 := by
  have hb := hc.bounds t.1
  have hs := hc.chunkSize
  have hsub : AluOp.apply (.sub 32) [numel ℓ (slot ℓ t.1), first ℓ t.1] =
      numel ℓ (slot ℓ t.1) - first ℓ t.1 := by
    rw [AluOp.apply, ← Int.natCast_sub hb.1.le, ofInt_natCast, Nat.mod_eq_of_lt (by omega)]
  change AluOp.apply (.min 32 sg)
    [AluOp.apply (.sub 32) [numel ℓ (slot ℓ t.1), start32.eval (values ℓ t c)], ℓ.arg 0] = _
  rw [start32_eval hc, hsub, min32 sg (by omega) (by omega)]
  rfl

theorem enter_ok (hc : Setup ℓ d) : Rules.Correct (values ℓ t 0) enter := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  have := hc.bounds t.1
  have := hc.chunkSize
  simp only [Term.eval, limit_eval hc, setp_s32 (by omega : count ℓ t.1 < 2^31) (by decide +kernel : 1 < 2^31),
    Cmp.test, decide_eq_true_eq]
  split <;> omega

theorem next_eval (hc : Setup ℓ d) (h : c < count ℓ t.1) :
    nextCounter.eval (values ℓ t c) = c + 2048 := by
  have := hc.bounds t.1
  have := hc.chunkSize
  exact Nat.mod_eq_of_lt (show c + 2048 < 2^32 by omega)

theorem index_eval (hc : Setup ℓ d) (h : c < count ℓ t.1) (hi : i < 4) :
    (index i).eval (values ℓ t c) = c + t.2.val + 512*i := by
  have := hc.bounds t.1
  have := hc.chunkSize
  have := hc.tid t.2
  induction i with
  | zero =>
    change (c + t.2.val) % 2^32 = _
    omega
  | succ i ih =>
    rw [index, Term.eval, ih (by omega), Term.eval, AluOp.apply]
    omega

/-- Number of active indices for this thread on this visit. -/
def active (limit c tid : Nat) := min 4 ((limit + 511 - (c + tid)) / 512)

theorem active_iff {n x : Nat} (hi : i < 4) : i < active n c x ↔ c + x + 512*i < n := by
  unfold active
  omega

theorem index_cmp_eval (hc : Setup ℓ d) (h : c < count ℓ t.1) (hi : i < 4) (op : Cmp) :
    (Term.binary (.setp op 32 true) (index i) (limit false)).eval (values ℓ t c) =
      if op.test (c + t.2.val + 512*i : Nat) (count ℓ t.1) then 1 else 0 := by
  have := hc.chunkSize
  have := hc.tid t.2
  have := (hc.bounds t.1).2.2.2.1
  have hn : count ℓ t.1 < 2^31 := by omega
  simp only [Term.eval, index_eval hc h hi, limit_eval hc,
    setp_s32 (by omega : c + t.2.val + 512*i < 2^31) hn]

theorem tests_ok (hc : Setup ℓ d) (h : c < count ℓ t.1) :
    Rules.Correct (values ℓ t c)
      (tests (active (count ℓ t.1) c t.2) (decide (c + 2048 < count ℓ t.1))) := by
  have := hc.bounds t.1
  have := hc.chunkSize
  have hn : count ℓ t.1 < 2^31 := by omega
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hm
  · simp only [Term.eval, next_eval hc h, limit_eval hc, setp_s32 (by omega : c + 2048 < 2^31) hn,
      Cmp.test, decide_eq_true_eq, Int.ofNat_lt, Bool.toNat, Bool.cond_eq_ite]
  rcases List.mem_cons.mp hm with rfl | hm
  · have he := active_iff (c := c) (x := t.2) (n := count ℓ t.1) (by decide : 0 < 4)
    rw [index_cmp_eval hc h (by decide : 0 < 4) .lt]
    simp only [Term.eval, Cmp.test, decide_eq_true_eq, Int.ofNat_lt, he, Bool.toNat, Bool.cond_eq_ite]
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have hi := List.mem_range.mp hi
    have he := active_iff (c := c) (x := t.2) (n := count ℓ t.1) hi
    have hge : count ℓ t.1 ≤ c + t.2.val + 512*i ↔ active (count ℓ t.1) c t.2 ≤ i := by omega
    rw [index_cmp_eval hc h hi .ge]
    simp only [Term.eval, Cmp.test, decide_eq_true_eq, Int.ofNat_le, hge, Bool.toNat, Bool.cond_eq_ite]

end Lachesis.Adam
