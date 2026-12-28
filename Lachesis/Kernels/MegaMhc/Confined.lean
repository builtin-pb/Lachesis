import Kernels.MegaMhc.Drained
import Kernels.MegaMhc.Stored
import Kernels.MegaMhc.Ranks

/-! # Where the launches write

In any run, a prefix too, a launch writes global memory at its active counters and in its six buffers alone (`Run.confined`); and it leaves its counters at zero once its threads have left (`Run.left_ready`). -/

namespace Lachesis.MegaMhc
open Front Exec

variable {S : Launches}

theorem word_space {k : Job} {t : Thread k} {l : Front.Loc} (h : Word t l) (V : Front.Vars) : V.spaceOf l ≠ .global := by
  cases l <;> first | exact h.elim | exact nofun

/-- **Every write to global memory is a launch's own**, at an active counter or in a buffer that it fills. -/
theorem Run.confined (X : Run S) : Confined X.H S := by
  intro e l we ie le sp
  obtain ⟨u, hu, hT⟩ := X.whose ie (.inr we)
  obtain ⟨l', reads, hb, hr, T⟩ := hT l le
  obtain rfl := hr we
  have hs : X.H.space = S.prog.space := by obtain ⟨name, -, -, -, -, -, -, hs, -⟩ := id X.he; exact hs
  have hg : S.launches[u.1.val]? = some S.launches[u.1] := List.getElem?_eq_getElem u.1.isLt
  have st : Store X.H u.1.val e l := ⟨we, le, u, hu, X.launch u⟩
  cases T with
  | shared h =>
    rw [byte_sm (k := ⟨S, u.1⟩)] at hb; subst hb
    rw [(X.sm_place u.1 _ _).1] at sp; cases sp
  | param h => cases h
  | word h =>
    exfalso
    rw [Launches.byte_own (by rintro _ _ rfl; exact h.elim)] at hb; subst hb
    rw [hs] at sp
    refine word_space h S.launches[u.1].d.V ?_
    change ((some u.1.val).bind (S.launches[·]?)).elim .global (fun g => g.d.V.spaceOf _) = _ at sp
    rw [Option.bind_some, hg] at sp; exact sp
  | @buffer b o h =>
    rw [byte_gl (k := ⟨S, u.1⟩) _ _ (X.setup u.1).mem] at hb; subst hb
    refine ⟨u.1.val, _, hg, st, ?_⟩
    obtain ⟨u2, j, x, it, p, wr, -, U, H⟩ := X.ways.heap ie (.inr we) le
    obtain rfl := U.writes.2 we
    rcases H.written with rfl | hb
    · left
      obtain ⟨m, v, -, hv, rfl, -⟩ := H.counts U.who
      obtain ⟨κ, q, F⟩ := X.ways.count_write ie we (mem_cntw.2 ⟨v, hv, rfl⟩) le
      have B := F.bound.2.1
      obtain ⟨u3, _, _, _, _, rfl, -, -, -, F, -⟩ := F
      obtain rfl : u3 = u := Option.some.inj (F.thread.symm.trans hu)
      rw [rowsAt_eq] at B
      exact ⟨_, ⟨h, by omega, by rw [show (128 * m + v) / 128 = m by omega]; exact B.1⟩, rfl⟩
    · right
      exact ⟨b, by rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp, o, h, rfl⟩

/-- **The counters are zero again** once a launch's threads have left. -/
theorem Run.left_ready (X : Run S) {j : Nat} {g : Launched} (hg : S.launches[j]? = some g) (h : ∀ u : Threads S, u.1.val = j → X.Left u) : Ready X.H j (rows g.ℓ) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hg
  have := X.ways.ready (κ := ⟨j, hj⟩) fun u hu => h u (congrArg Fin.val hu)
  unfold rowsAt at this
  rw [dite_eq_left hj] at this
  exact this
end Lachesis.MegaMhc
