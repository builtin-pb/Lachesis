import Kernels.MegaMoeEightGpus.DataDef
import Kernels.MegaMoeEightGpus.BetweenKnown
import Kernels.MegaMoeEightGpus.BetweenData

/-! # What a read of the launch finds in global memory

Of a private byte that the launch writes, its own write, if that comes before; of the rank's own tokens, what the writer has copied; of a matrix, the host's number. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec World

variable {k : Job} {C : Calls} {W : World k C}

/-- What an initial write leaves is the initial number. -/
theorem init_leaves {w : W.E} {m o : Nat} {l : Loc} (hl : l = (none, .heap m o)) (hi : W.H.IsInit w) (hin : W.H.In w l) (h : (k.S.init m o).isSome) : LeavesAt W.X w l (given k.S m o) := by
  subst hl
  obtain ⟨l', u, he⟩ := hi
  have hf : W.H.fp w = [l'] := by simp only [Exec.fp, he]
  obtain rfl : l' = (none, .heap m o) := by simpa [Exec.In, hf, eq_comm] using hin
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h
  have hv : W.H.wv w = .num n.val := by
    simp only [Exec.wv, he]
    rw [W.he.initial_value he]
    show (match k.S.init m o with | some n => Val.num n.val | none => .leftover) = _
    rw [hn]
  refine ⟨by simp [Exec.Writes, he], hin, fun i hi => ?_⟩
  rw [hf] at hi
  have : i = 0 := by have := (List.getElem?_eq_some_iff.1 hi).1; simp at this; exact this
  subst this
  rw [hv]
  have := n.isLt
  simp [Val.part, bits, given, hn, Nat.mod_eq_of_lt this]

/-- The matrices have numbers from the start. -/
theorem tensor_init (h : Setup k C) {x : Arr} (hx : x ≠ .output) {o : Nat} (lt : o < x.size k.rows) : (k.S.init (tensor k.j k.r x) o).isSome := by
  obtain ⟨ds, -, had, -⟩ := h.all
  obtain ⟨A, hA⟩ : ∃ A, k.ℓ.allocs[8 + x.nth]? = some A := by
    have ht := congrArg (·[8 + x.nth]?) h.host.tensors
    rw [sizes_at] at ht
    simp only [List.getElem?_map, Option.map_eq_some_iff] at ht
    obtain ⟨A, hA, -⟩ := ht; exact ⟨A, hA⟩
  obtain ⟨A', hA', h1, h2, h3⟩ := h.host.written x hx
  obtain ⟨a', ha'⟩ := List.mem_iff_getElem?.1 hA'
  have hb : x.addr k.g = A.base := by unfold Arr.addr base; rw [show k.g.ℓ.allocs[8 + x.nth]? = some A from hA]; rfl
  have hp : 0 < x.size k.rows := by omega
  have hs : A.size = x.size k.rows := by
    have ht := congrArg (·[8 + x.nth]?) h.host.tensors
    rw [sizes_at, List.getElem?_map, show k.g.ℓ.allocs[8 + x.nth]? = some A from hA] at ht
    exact Option.some.inj ht
  change A'.base ≤ x.addr k.g at h1
  change x.addr k.g + _ ≤ _ at h2
  rw [hb] at h1 h2
  obtain rfl : a' = 8 + x.nth := by
    by_contra hne
    rcases h.admits.apart a' _ A' A ha' hA hne with h | h <;> omega
  obtain rfl := Option.some.inj (ha'.symm.trans hA)
  have h3 := h3 o lt
  change (A'.init (x.addr k.g - A'.base + o)).isSome at h3
  rw [hb, Nat.sub_self, Nat.zero_add, (had.2.1 _ (List.getElem_mem k.κ.isLt)).2.2.2.1 _ _ hA] at h3
  have h4 : k.g.memory (8 + x.nth) = MegaMoeEightGpus.own (kernel k.j k.r) x.nth := by
    have := h.host.memories (8 + x.nth) (by cases x <;> decide)
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left] at this; exact this
  have h3 : (k.S.init (k.g.memory (8 + x.nth)) o).isSome := h3
  rw [h4] at h3; exact h3

namespace World
/-- **Of a private byte that the launch writes so**, a read behind its writes finds that. -/
theorem wrote_read (U : W.X.Each Uses) {o v : Nat} (ho : ¬MegaMoeEightGpus.Shared o) (h : W.Wrote (buf k o) v) {r w : W.E} (hr : W.Mine r) (hrf : W.H.rf w (buf k o) r) (nw : ¬W.H.Writes r) (hb : ∀ a, W.Mine a → W.H.Writes a → W.H.In a (buf k o) → W.H.Cause a r) : LeavesAt W.X w (buf k o) v := by
  obtain ⟨⟨a, ma, wa, la⟩, all⟩ := h
  obtain ⟨g1, -, g3, g4⟩ := W.ha.wf.rf_wf w _ r hrf
  by_cases hm : W.Mine w
  · exact all w hm g1 g3
  exfalso
  have gp : k.r < 8 := W.set.gpu
  have hk := W.set.number
  have oa : ∀ {a}, W.Mine a → W.X.Of (kernel k.j k.r) a := fun h => hk ▸ (Run.mine_iff (h := W.set)).1 h
  have nra : a ≠ r := by rintro rfl; exact nw wa
  have low : ¬W.H.co w a := W.ha.no_read_overwritten hrf wa la (fun e => hm (e ▸ ma)) nra (hb a ma wa la)
  have plain : ∀ {e : W.E} {n : Nat}, W.X.Of (kernel n k.r) e → W.H.IsMemOp e → W.H.In e (buf k o) → W.H.Plain e := fun {e n} h1 h2 h3 => by
    obtain ⟨κ', hκ'⟩ := h1.fin
    have mw := (Run.mine_iff (h := W.X.ksetup hκ' gp)).2 (hκ' ▸ h1)
    exact ((U κ' _ ⟨e, mw⟩).plain mw h2 h3).1
  rcases Run.mine_only U gp ho w g1 g3 with i | ⟨i, hi⟩
  · exact low (W.ha.wf.co_init w a i wa ⟨_, g3, la⟩ fun e => hm (e ▸ ma))
  · rcases Nat.lt_trichotomy i k.j with h | rfl | h
    · exact low (co_of (Run.cause hi (oa ma) (Run.earlier gp h) (no_start la) (plain (oa ma) (.inr wa) la) wa.proxy_ne) g1 wa g3 la fun e => hm (e ▸ ma))
    · exact hm ((Run.mine_iff (h := W.set)).2 (hk ▸ hi))
    · exact W.ha.not_cause_rf hrf (Run.cause (oa hr) hi (Run.earlier gp h) (no_start g3) (plain hi (.inr g1) g3) g1.proxy_ne)

/-- **What `Lies` at a byte is found there**, by a read behind the launch's own writes of it. -/
theorem lies_read (F : Finished W) {o v : Nat} (ho : ¬MegaMoeEightGpus.Shared o ∨ At.token ≤ o ∧ o < At.sharedInner) (h : W.Lies (buf k o) v) {r w : W.E} (hr : W.Mine r) (hrf : W.H.rf w (buf k o) r) (nw : ¬W.H.Writes r) (hb : ¬MegaMoeEightGpus.Shared o → ∀ a, W.Mine a → W.H.Writes a → W.H.In a (buf k o) → W.H.Cause a r) :
    LeavesAt W.X w (buf k o) v := by
  rcases h with h | ⟨i, hi, e, rfl⟩
  · by_cases hs : MegaMoeEightGpus.Shared o
    · exfalso
      obtain ⟨⟨a, ma, wa, la⟩, -⟩ := h
      have h1 := ho.resolve_left fun h => h hs
      have := ((F.uses k.κ W.set ⟨a, ma⟩).stores (e := a) ma wa W.set.gpu la).2
      exact this h1
    · exact wrote_read F.uses hs h hr hrf nw (hb hs)
  · have hoi : o = At.token + i := by injection e with _ e; injection e
    subst hoi
    obtain ⟨-, rr, -, g4⟩ := W.ha.wf.rf_wf w _ r hrf
    obtain ⟨s, v', -, h1, h2, h3⟩ := W.copied F.uses F.lone F.fenced F.rooms hr rr W.set.gpu i g4 hi
    obtain rfl := h3 w hrf
    have : given k.S (MegaMoeEightGpus.source k.j k.r) i = v' := by unfold given; rw [show (k.S.init (MegaMoeEightGpus.source k.j k.r) i).map Fin.val = some v' from h1]; rfl
    rw [this]; exact h2

/-- **The matrices stay as they are**: whoever reads them finds the host's numbers. -/
theorem matrix_read (F : Finished W) {A : Arr} (hA : A ≠ .output) {o : Nat} {r w : W.E} (hrf : W.H.rf w (tenOf k A o) r) (ho : o < A.size k.rows) : LeavesAt W.X w (tenOf k A o) (given k.S (tensor k.j k.r A) o) := by
  obtain ⟨g1, -, g3, -⟩ := W.ha.wf.rf_wf w _ r hrf
  have hnth : A.nth < 9 := by cases A <;> decide
  have hi : W.H.IsInit w := by
    by_contra hi
    obtain ⟨n, hn⟩ := Run.of_some hi
    obtain ⟨κ', hκ', i, q, rfl | rfl⟩ := Run.of_cases hn
    · obtain ⟨h1, h2, -⟩ := Run.writer_region q.isLt hn g1 g3
      have := q.isLt; unfold MegaMoeEightGpus.own kernel at h1; omega
    · have hs := W.X.ksetup hκ' q.isLt
      rcases Run.kernel_byte hs (hκ' ▸ hn) (.inr g1) g3 with h | ⟨x, h, -⟩
      · unfold MegaMoeEightGpus.own at h; omega
      · have hx : x.nth < 9 := by cases x <;> decide
        have hκ : κ' = k.κ := Fin.ext (by have := W.set.number; unfold MegaMoeEightGpus.own at h; omega)
        subst hκ
        have mw : W.Mine w := (Run.mine_iff (h := W.set)).2 (hκ' ▸ hn)
        exact (F.rooms.matrices A hA o mw g3).2 g1
  exact init_leaves rfl hi g3 (tensor_init W.set hA ho)

/-! ## From a write to a read, and through a copy -/

/-- **A read has of a byte what the write that it reads from left there.** -/
theorem get_part {w r : W.E} {l : Loc} {p v : Nat} (hrf : W.H.rf w l r) (hl : LeavesAt W.X w l v) (h8 : (W.H.space l).bits = 8) (hn : ∃ n, W.H.rv r = .num n) (hp : (W.H.fp r)[p]? = some l) : (W.H.rv r).part 8 p = some v := by
  obtain ⟨n, hn⟩ := hn
  obtain ⟨-, hr, h3, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 h3
  rcases W.ha.wf.rv_wf r hr with ⟨ho, -⟩ | ⟨-, parts⟩
  · rw [hn] at ho; cases ho
  · have := (parts w l hrf).2 p u v hp hu (by rw [h8]; exact hl.2.2 u hu)
    rwa [h8] at this
/-- A read of bytes each of which has a number is a number. -/
theorem read_num {r : W.E} (hr : W.H.Reads r) (h : ∀ w l, W.H.rf w l r → ∃ v, LeavesAt W.X w l v) : ∃ n, W.H.rv r = .num n := by
  refine (W.ha.wf.rv_wf r hr).number fun w l hrf => ?_
  obtain ⟨v, hv⟩ := h w l hrf
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hv.2.1
  have := hv.2.2 i hi
  cases hw : W.H.wv w <;> rw [hw] at this <;> first | rfl | cases this
/-- **What a copy leaves is what it read**, position by position. -/
theorem copy_part {w r i0 : W.E} {fp : List Loc} (hw : W.H.ev w = .unit i0 ⟨fp, .copy r⟩) : W.H.wv w = W.H.rv r := by simp only [Exec.wv, hw, Exec.acc?]
end World
end Lachesis.MegaMoeEightGpus
