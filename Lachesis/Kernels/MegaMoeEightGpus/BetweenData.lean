import Kernels.MegaMoeEightGpus.BetweenBytes

/-!
# All that is in global memory are numbers

Each access of a global byte is one of data (`kernel_good`, `writer_use`), what is there from the start is a number wherever something reads (`filled`), and so each write leaves one (`numbers`), by induction in time. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

/-- **What of a rank's buffer the launch has for itself** is in order, byte by byte. -/
theorem Rooms.private_ {k : Job} {C : Calls} {W : World k C} (R : Rooms W) {e : W.E} {o : Nat} (he : W.Mine e) (hm : W.H.IsMemOp e) (hl : W.H.In e (buf k o)) (hs : ¬Shared o) : Neat W (buf k o) := by
  have hs' : ¬(1965103872 ≤ o ∧ o < At.size) := fun h => hs (by unfold Shared; exact .inr (.inr (.inr (.inr (.inr (.inr h))))))
  have lt := (R.abroad he hm (show k.r < 8 from W.set.gpu) hl).1
  rcases R.rest he hm hl with h | h | h | h | h | h | h | h | h | h | h
  · exact (hs h).elim
  · exact R.grid o (Nat.zero_le _) h
  · exact R.taken o h.1 h.2
  · exact R.counts o h.1 h.2
  · exact R.filled o h.1 h.2
  · exact R.idle o h.1 h.2
  · exact R.halves o h.1 h.2
  · exact R.stored o h.1 h.2
  · exact R.slices o h.1 h.2
  · exact R.owners o h.1 h.2
  · by_cases h1 : o < 391748352; · exact R.sharedMiddle o h h1
    by_cases h2 : o < 1272552192; · exact R.pool o (by omega) h2
    by_cases h3 : o < 1492753152; · exact R.poolScales o (by omega) h3
    by_cases h4 : o < 1493244672; · exact R.poolWeights o (by omega) h4
    by_cases h5 : o < 1870732032; · exact R.middle o (by omega) h5
    by_cases h6 : o < 1965103872; · exact R.middleScales o (by omega) h6
    exact (hs' ⟨by omega, lt⟩).elim

/-- **What ranks share**: the words by which they wait, the counts and the lists of rows, the tokens, the results. -/
theorem shared_cases {C : Calls} {S : Launches} (X : Run S C) (d : Fin 8) {o : Nat} (h : Shared o) : (∃ ω, (none, .heap d.val o) ∈ Run.words ω) ∨ (∃ w, (none, .heap d.val o) ∈ (X.letters (Run.counts C)).fp w) ∨ (∃ w, (none, .heap d.val o) ∈ (X.letters (Run.slots C)).fp w) ∨
    At.token ≤ o ∧ o < At.sharedInner ∨ 1965103872 ≤ o ∧ o < At.size := by
  rcases h with h | h | h | h | h | h | h
  · refine .inl ⟨.signal d ⟨(o - 20) / 4, by omega⟩, mem_word.2 ⟨(o - 20) % 4, by omega, ?_⟩⟩
    rw [show At.signal ((o - 20) / 4) + (o - 20) % 4 = o by unfold At.signal; omega]
  · refine .inl ⟨.ready d ⟨(o - 128) / 8, by omega⟩, mem_word.2 ⟨(o - 128) % 8, by omega, ?_⟩⟩
    rw [show At.back ((o - 128) / 8) + (o - 128) % 8 = o by unfold At.back; omega]
  · refine .inr (.inl ⟨(d, ⟨(o - 17152) / 64, by omega⟩, ⟨(o - 17152) / 8 % 8, by omega⟩), mem_word.2 ⟨(o - 17152) % 8, by show _ < 8; omega, ?_⟩⟩)
    show _ = ((none, .heap d.val (At.count ((o - 17152) / 64) ((o - 17152) / 8 % 8) + (o - 17152) % 8)) : Loc)
    rw [show At.count ((o - 17152) / 64) ((o - 17152) / 8 % 8) + (o - 17152) % 8 = o by unfold At.count; omega]
  · refine .inl ⟨.total d ⟨(o - 33536) / 8, by omega⟩, mem_word.2 ⟨(o - 33536) % 8, by omega, ?_⟩⟩
    rw [show At.sum ((o - 33536) / 8) + (o - 33536) % 8 = o by unfold At.sum; omega]
  · refine .inr (.inr (.inl ⟨(d, ⟨(o - 21140224) / 4 / 138240, by omega⟩, ⟨(o - 21140224) / 4 % 138240 / 17280, by omega⟩, ⟨(o - 21140224) / 4 % 17280, by omega⟩), mem_word.2 ⟨(o - 21140224) % 4, by show _ < 4; omega, ?_⟩⟩))
    show _ = ((none, .heap d.val (At.slot ((o - 21140224) / 4 / 138240) ((o - 21140224) / 4 % 138240 / 17280) ((o - 21140224) / 4 % 17280) + (o - 21140224) % 4)) : Loc)
    rw [show At.slot ((o - 21140224) / 4 / 138240) ((o - 21140224) / 4 % 138240 / 17280) ((o - 21140224) / 4 % 17280) + (o - 21140224) % 4 = o by unfold At.slot; omega]
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

namespace Run
variable {S : Launches} {C : Calls} {X : Run S C} {κ : Fin S.launches.length} {i j n q r m o : Nat} {a b e p x y : X.E} {l : Loc}

/-- **A kernel's access of a global byte is one of data.** -/
theorem kernel_good (h : Setup ⟨S, κ⟩ C) (U : Uses (X.at (k := ⟨S, κ⟩) h)) (R : Rooms (X.at (k := ⟨S, κ⟩) h)) (he : X.Of κ.val e) (hm : X.H.IsMemOp e) (hl : X.H.In e (none, .heap m o)) : Numeric X e := by
  have me := (mine_iff (h := h)).2 he
  have data {l : Loc} (N : Neat (X.at (k := ⟨S, κ⟩) h) l) (hl : X.H.In e l) : Numeric X e := N.data me hm hl
  rcases kernel_byte h he hm hl with h8 | ⟨x, rfl, -⟩
  · have hr := h.gpu
    obtain ⟨lt, hs⟩ := R.abroad me hm h8 hl
    by_cases sh : Shared o
    · rcases shared_cases X ⟨m, h8⟩ sh with ⟨ω, hw⟩ | ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine U.words me hm h8 ?_ hl
        cases ω with
        | total d q => obtain ⟨b, hb, e⟩ := mem_word.1 hw; cases e; have := q.isLt; unfold At.sum At.words; omega
        | ready d s => obtain ⟨b, hb, e⟩ := mem_word.1 hw; cases e; have := s.isLt; unfold At.back At.words; omega
        | signal d p => obtain ⟨b, hb, e⟩ := mem_word.1 hw; cases e; have := p.isLt; unfold At.signal At.words; omega
      · obtain ⟨b, hb, e⟩ := mem_word.1 hw
        obtain ⟨-, h1⟩ := (counts_fit X).low w
        cases e; exact U.words me hm h8 (by omega) hl
      · obtain ⟨b, hb, e⟩ := mem_word.1 hw
        obtain ⟨-, h1⟩ := (slots_fit X).low w
        cases e; exact U.words me hm h8 (by omega) hl
      · obtain ⟨⟨h3, h4⟩, -⟩ := R.tokens me hm h8 h1 h2 hl
        exact ⟨h3.1, h3.2.2, fun w => (h4 w).elim⟩
      · exact data (R.results m h8 o h1 h2) hl
    · obtain rfl := hs.resolve_right sh
      exact data (R.private_ me hm hl sh) hl
  · have hl : X.H.In e (tenOf ⟨S, κ⟩ x o) := by unfold tenOf; rw [← h.number]; exact hl
    by_cases hx : x = .output
    · subst hx; exact data (R.output o) hl
    · obtain ⟨h3, h4⟩ := R.matrices x hx o me hl
      exact ⟨h3.1, h3.2.2, fun w => (h4 w).elim⟩

/-- **What is read of global memory held a number from the start on.** -/
theorem filled (T : X.Each Sums) (N : MegaMoeEightGpus.Counted X) (U : X.Each Uses) (R : X.Each Rooms) (hi : ¬X.H.IsInit e) (hr : X.H.Reads e) (hl : X.H.In e (none, .heap m o)) : ∃ n, S.prog.init (none, .heap m o) = .num n := by
  suffices h : (S.init m o).isSome by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
    exact ⟨u.val, by show (match S.init m o with | some n => Val.num n.val | none => .leftover) = _; rw [hu]⟩
  obtain ⟨n, hn⟩ := of_some hi
  obtain ⟨ds, hc, had, -⟩ := X.hosted
  obtain ⟨κ, hκ, j, r, rfl | rfl⟩ := of_cases hn
  · have lt : j < C.rows.length := by have := (X.launches κ).1; rwa [hκ, (writer_call r.isLt).1] at this
    obtain ⟨-, -, -, -, h1, h2⟩ := writer_use r.isLt hn (.inl hr)
    rcases h2 _ hl with ⟨w, -⟩ | ⟨-, ⟨o', e, ho⟩ | ⟨-, e, -⟩⟩
    · exact ((h1 w).1 hr).elim
    · cases e; exact hc.sources j lt r r.isLt _ ho
    · cases e
  · have h := X.ksetup hκ r.isLt
    have me := (mine_iff (h := h)).2 (hκ ▸ hn)
    have b : Begun (X.at (k := ⟨S, κ⟩) h) := ⟨e, me⟩
    rcases kernel_byte h (hκ ▸ hn) (.inl hr) hl with h8 | ⟨x, rfl, lt, A, hA, hs⟩
    · exact (hc.buffers m h8).1 o ((R κ h b).abroad me (.inl hr) h8 hl).1
    · have hl : X.H.In e (tenOf ⟨S, κ⟩ x o) := by unfold tenOf; rw [← h.number]; exact hl
      by_cases hx : x = .output
      · subst hx; exact ((U κ h b).unread (T κ h b) N me hl hr).elim
      · obtain ⟨A', hA', h1, h2, h3⟩ := h.host.written x hx
        obtain ⟨a', ha'⟩ := List.mem_iff_getElem?.1 hA'
        have hb : x.addr S.launches[κ] = A.base := by unfold Arr.addr base; rw [show S.launches[κ].ℓ.allocs[8 + x.nth]? = some A from hA]; rfl
        change A'.base ≤ x.addr S.launches[κ] at h1
        change x.addr S.launches[κ] + _ ≤ _ at h2
        rw [hb] at h1 h2
        obtain rfl : a' = 8 + x.nth := by
          by_contra hne
          rcases h.admits.apart a' _ A' A ha' hA hne with h | h <;> omega
        obtain rfl := Option.some.inj (ha'.symm.trans hA)
        have h3 := h3 o lt
        change (A'.init (x.addr S.launches[κ] - A'.base + o)).isSome at h3
        rw [hb, Nat.sub_self, Nat.zero_add, (had.2.1 _ (List.getElem_mem κ.isLt)).2.2.2.1 _ _ hA] at h3
        have h4 : S.launches[κ].memory (8 + x.nth) = MegaMoeEightGpus.own κ.val x.nth := by
          have := h.host.memories (8 + x.nth) (by cases x <;> decide)
          rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ← h.number] at this; exact this
        have h3 : (S.init (S.launches[κ].memory (8 + x.nth)) o).isSome := h3
        rw [h4] at h3; exact h3

/-- Where every candidate for a read's source is known to be a number, too late or overwritten, its source is a number. -/
theorem fed_source (hf : X.H.FedAt l) (ho : X.H.obj e = false) (hr : X.H.rf x l e) : ∃ n, X.H.wv x = .num n := by
  obtain ⟨hw, hr', hwl, hrl⟩ := X.ha.wf.rf_wf x l e hr
  rcases hf hr' hr'.not_init ho hrl hw hwl with hnum | hc | ⟨y, hx, hxl, hwx, hne, hc⟩
  · exact hnum
  · exact absurd hc (X.ha.not_cause_rf hr)
  · exact (X.ha.no_read_overwritten hr hx hxl (by rintro rfl; exact X.ha.wf.co_irrefl _ hwx) hne hc hwx).elim

/-- **Each write to global memory leaves a number**, by induction in time: what a `red` reads was written before. -/
theorem numbers (T : X.Each Sums) (N : MegaMoeEightGpus.Counted X) (U : X.Each Uses) (R : X.Each Rooms) (own : ∀ {e l}, ¬X.H.IsInit e → X.H.IsMemOp e → X.H.In e l → (∀ m o, l ≠ (none, .heap m o)) → X.H.FedAt l) (hi : ¬X.H.IsInit e) (hw : X.H.Writes e) (hl : X.H.In e (none, .heap m o)) : ∃ n, X.H.wv e = .num n := by
  have : IsStrictOrder X.E X.H.Before := { irrefl := X.ha.noThinAir, trans := fun _ _ _ h h' => h.trans h' }
  have wf := X.fin.wellFoundedOn (r := X.H.Before)
  have good {e : X.E} {m o} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e (none, .heap m o)) : Numeric X e := by
    obtain ⟨n, hn⟩ := of_some hi
    obtain ⟨κ, hκ, j, r, rfl | rfl⟩ := of_cases hn
    · exact (writer_use r.isLt hn hm).1
    · have h := X.ksetup hκ r.isLt
      have b : Begun (X.at (k := ⟨S, κ⟩) h) := ⟨e, mine_iff.2 (hκ ▸ hn)⟩
      exact kernel_good h (U κ h b) (R κ h b) (hκ ▸ hn) hm hl
  refine wf.induction (P := fun e => X.H.Writes e → ∀ m o, X.H.In e (none, .heap m o) → ∃ n, X.H.wv e = .num n) hi (fun e hi ih hw m o hl => ?_) hw m o hl
  have g := good hi (.inr hw) hl
  refine g.2.2 hw fun hr => (X.ha.wf.rv_wf e hr).number fun w l hf => ?_
  suffices ∃ n, X.H.wv w = .num n by obtain ⟨n, hh⟩ := this; rw [hh]; rfl
  obtain ⟨h1, -, h2, h3⟩ := X.ha.wf.rf_wf w l e hf
  by_cases hg : ∀ m o, l ≠ (none, .heap m o)
  · exact fed_source (own hi (.inr hw) h3 hg) g.1 hf
  · push Not at hg
    obtain ⟨m', o', rfl⟩ := hg
    by_cases iw : X.H.IsInit w
    · obtain ⟨l', v, ev⟩ := iw
      have : l' = (none, .heap m' o') := by simpa [Exec.In, Exec.fp, ev, eq_comm] using h2
      subst this
      obtain ⟨n, hn⟩ := filled T N U R hi hr h3
      exact ⟨n, by simp only [Exec.wv, ev]; rw [X.init_ev ev, hn]⟩
    · exact ih w iw (.single (.inr (.inr ⟨_, hf⟩))) h1 _ _ h2

end Run
end Lachesis.MegaMoeEightGpus
