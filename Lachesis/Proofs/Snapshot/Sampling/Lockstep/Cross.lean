import Proofs.Snapshot.Sampling.Lockstep.Absorb

/-! # The invariant is kept at a barrier -/
namespace Lachesis.Lockstep.View
open Front Project Exec Phased

variable {ℓ : KLaunch} {d : KDecoded} {v : View ℓ d} (plain : Plain d) (whole : ℓ.nthreads % 32 = 0) {c : Fin ℓ.nctas}
  {C : Cfg ℓ.nthreads} {cnt base : Fin ℓ.nthreads → Nat} {n p : Nat} {u : Fin ℓ.nthreads} {r : StepOut Loc} {l : Loc}

theorem byteAt_idem (x : Val) (j : Nat) : byteAt (byteAt x j) 0 = byteAt x j := by
  cases x <;> simp [byteAt, Val.part, bits]

theorem bar_next {t : Nat} {s z : TState Reg} (hv : Valid (ℓ.env d c t) s r z) (hc : BarAt d s.pc) (h : r.isBar = true) :
    z = { s with meets := s.meets + 1 }.adv := by
  rcases barSync_step (env := ℓ.env d c t) hc rfl hv with ⟨_, _, _, _, _, -, -, h⟩ | ⟨ins, -, rfl, -⟩
  · exact h
  · simp [badRec, StepOut.isBar] at h

include plain whole in
/-- **When one thread passes a barrier, every thread of the CTA stands at it**, its arrival in view. -/
theorem Along.gather (A : v.Along c C cnt base n) (can : Can d c p C) (hb : BarAt d p) (go : ∃ u, cnt u < v.front (c, u))
    (w : Fin ℓ.nthreads) : cnt w ≤ v.front (c, w) ∧ ∃ r, (v.rs (c, w))[cnt w]? = some r ∧ r.isBar = true := by
  obtain ⟨u, live⟩ := go
  have all := can.bar hb
  have he := A.entered live.le
  obtain ⟨r, hr, hv, -, hf, -⟩ := A.fit plain whole can (all u) live
  have isbar : r.isBar = true := bar_line hv (by rw [all u]; exact hb) hf
  have turnu := A.flat he u _ (A.le u) le_rfl (by omega)
  obtain ⟨ins, u0, w0, x, y, rfl, -⟩ := Shape.of_bar (v.shape plain hr) isbar
  obtain ⟨a, -, ea⟩ := v.event (k := 2) (j := 0) hr rfl live
  obtain ⟨b, -, eb⟩ := v.event (k := 3) (j := 0) hr rfl live
  have hx : v.G.rv a = x := by simp [Exec.rv, Exec.acc?, ea, Op.mapR]
  have word := (v.rounds plain).word (c, u)
  have cta : v.G.cta (c, u) = c := v.cta _
  have ha : v.G.Arrives (.bar (v.G.cta (c, u)) 0) 0 (count ℓ) (heavy ℓ d (c, u)) (c, u) a := ⟨_, _, _, by rw [cta]; exact ea⟩
  have phase := word.phase v.admitted ha
  rw [hx, v.turn_own ea, turnu] at phase
  have hwait : v.G.WaitsOn (.bar (v.G.cta (c, u)) 0) n (c, u) b := ⟨_, _, _, by rw [cta, ← phase]; exact eb⟩
  obtain ⟨a', ha', hn⟩ := word.arrived v.admitted hwait (c, w) (by rw [v.cta, v.cta])
  obtain ⟨-, i, r', ea', -, hr', hb'⟩ := v.arrival plain rfl ha'
  rw [v.turn_own ea'] at hn
  -- the arrival's record is the lane's next
  have near : i ≤ v.front (c, w) := v.reached ea' (by simp [Exec.obj, Exec.acc?, ea', Op.obj, Op.mapR, Upd.obj])
    (by simp [Exec.Reads, Exec.acc?, ea', Op.reads, Op.mapR])
  have eq : i = cnt w := by
    have least := (A.round he w).2.2.2 i hn
    rcases Nat.lt_trichotomy i (cnt w) with lt | h | gt
    · have := A.flat he w (i + 1) (by omega) lt (by omega)
      rw [rnd_succ hr', hn] at this; simp [hb'] at this
    · exact h
    · have lw : cnt w < v.front (c, w) := by omega
      obtain ⟨rw_, hrw, hvw, -, hfw, -⟩ := A.fit plain whole can (all w) lw
      have bw : rw_.isBar = true := bar_line hvw (by rw [all w]; exact hb) hfw
      have := rnd_lt hrw bw gt
      rw [A.flat he w _ (A.le w) le_rfl (by omega), hn] at this
      omega
  subst eq
  exact ⟨near, r', hr', hb'⟩

include plain whole in
/-- **A tick at the barrier keeps the invariant**: the phase's writes become the memory. -/
theorem Along.cross (A : v.Along c C cnt base n) (can : Can d c p C) (hb : BarAt d p) (go : ∃ u, cnt u < v.front (c, u)) :
    ∃ C' r, Tick d c p C C' r ∧ v.Along c C' (next C p cnt) (next C p cnt) (n + 1) := by
  classical
  have all := can.bar hb
  have gather := A.gather plain whole can hb go
  have he : ∃ u, base u ≤ v.front (c, u) := A.entered (gather go.choose).1
  obtain ⟨r, z, S⟩ := A.steps plain whole can
  have G := A.go can S
  have succ (w) : next C p cnt w = cnt w + 1 := by simp [next, all w]
  have turn (w) : rnd (v.rs (c, w)) (cnt w) = n := A.flat he w _ (A.le w) le_rfl (by have := (gather w).1; omega)
  have turn' (w) : rnd (v.rs (c, w)) (cnt w + 1) = n + 1 := by
    obtain ⟨-, r', hr, hb'⟩ := gather w
    rw [rnd_succ hr, turn]; simp [hb']
  have state (w) : v.st (c, w) (cnt w + 1) = z w := by
    obtain ⟨hw, r', hr, hb'⟩ := gather w
    rw [bar_next (A.took (can.ready (all w)) hw hr) (by rw [all w]; exact hb) hb']
    obtain ⟨hv, -, hf⟩ := S.moved w (all w)
    exact (bar_next hv (by rw [all w]; exact hb) (bar_line hv (by rw [all w]; exact hb) hf)).symm
  -- the phase's accesses
  have phase {w i fp k} (h : v.Has c w i fp k) (hn : rnd (v.rs (c, w)) i = n) : base w ≤ i ∧ i < cnt w := by
    refine ⟨(A.round he w).2.2.2 i hn, ?_⟩
    obtain ⟨-, r', hr, hb'⟩ := gather w
    rcases Nat.lt_trichotomy i (cnt w) with h' | rfl | h'
    · exact h'
    · obtain ⟨r1, h1, h2⟩ := h
      rw [hr] at h1; cases h1
      obtain ⟨ins, u0, w0, x, y, rfl, -⟩ := Shape.of_bar (v.shape plain hr) hb'
      cases k <;> simp [Acc, barRec] at h2
    · have := rnd_lt hr hb' h'; rw [turn, hn] at this; omega
  have front (w) : cnt w ≤ v.front (c, w) := (gather w).1
  have peace : Peace v c n := fun {a b u w i j fp k fp' k'} ha hb' hi hj =>
    A.peace u w i j fp k fp' k' (phase ha.acc hi).2 ((phase ha.acc hi).2.trans_le (front u)) (phase hb'.acc hj).2
      ((phase hb'.acc hj).2.trans_le (front w)) (hi.trans hj.symm) ha.acc hb'.acc
  have logged {w fp k} (h : C.log w fp k) : ∃ a i, v.Access a (c, w) i fp k ∧ rnd (v.rs (c, w)) i = n := by
    obtain ⟨i, h1, h2, r', hr, ha⟩ := (A.log w fp k).2 h (front w)
    obtain ⟨a, ha⟩ := v.access plain hr ha (h2.trans_le (front w))
    exact ⟨a, i, ha, A.flat he w i h1 h2.le (by have := front w; omega)⟩
  have log_of {a w i fp k} (h : v.Access a (c, w) i fp k) (hn : rnd (v.rs (c, w)) i = n) : C.log w fp k :=
    (A.log w fp k).1 i (phase h.acc hn).1 (phase h.acc hn).2 ((phase h.acc hn).2.trans_le (front w)) h.acc
  have alone {a w i fp k} (h : v.Access a (c, w) i fp k) (hn : rnd (v.rs (c, w)) i = n) (t' j) (hc : t'.1 ≠ c) :
      ∀ l ∈ fp, ¬v.Wrote t' j l := fun l hl wr => by
    have ip := phase h.acc hn
    obtain ⟨r0, hr0, ha0⟩ := h.acc
    exact (A.good w i ip.2 (ip.2.trans_le (front w))).apart hr0 ha0 l hl t' hc (v.may plain wr)
  -- memory after the barrier: each byte's last write
  choose m hm using v.last_exists c (n + 1)
  let hit (l : Loc) : Prop := ∃ w fp k, C.log w fp k ∧ l ∈ fp ∧ k ≠ .read
  let mem' : Loc → Val := fun l => if hit l then m l else C.mem l
  -- where the phase wrote, the last write is of the phase
  have fresh {l} (h : hit l) : ∃ a w i fp k j, v.Access a (c, w) i fp k ∧ rnd (v.rs (c, w)) i = n ∧ k ≠ .read ∧
      fp[j]? = some l ∧ m l = byteAt (v.G.wv a) j ∧ ∀ a', v.Past c (n + 1) a' l → ¬v.G.co a a' := by
    obtain ⟨w, fp, k, hl, hin, hk⟩ := h
    obtain ⟨a0, i0, h0, hn0⟩ := logged hl
    obtain ⟨a, j, past, hj, hx, top⟩ := hm l
    have p0 : v.Past c (n + 1) a0 l := ⟨h0.writes.mpr hk, h0.mem.mpr hin, .inr ⟨_, _, _, _, h0, rfl, by omega⟩⟩
    rcases past.last with old | ⟨w', i', fp', k', ha, hn'⟩
    · exact (top _ p0 (old.under plain h0 rfl hn0 hk hin)).elim
    exact ⟨a, w', i', fp', k', j, ha, hn', ha.writes.mp past.1, by rw [← ha.fp_eq]; exact hj, hx, top⟩
  have absorb : Absorb C.log C.mem mem' := by
    refine ⟨fun l h => ite_eq_right fun ⟨w, fp, k, h1, h2, h3⟩ => h3 (h w fp k h1 h2), fun w fp x hl nd j l hj => ?_,
      fun fp ⟨w, x, k, hl⟩ nd ne n0 h0 => ?_⟩
    · have h : hit l := ⟨w, fp, _, hl, List.mem_of_getElem? hj, by simp⟩
      obtain ⟨a, w', i', fp', k', j', ha, hn', hk, hj', hx, -⟩ := fresh h
      obtain ⟨a0, i0, h0, hn0⟩ := logged hl
      obtain ⟨rfl, rfl⟩ : fp' = fp ∧ k' = .write x := by
        rcases Compat.meet (peace h0 ha hn0 hn') (List.mem_of_getElem? hj) (List.mem_of_getElem? hj') with q | ⟨q, -⟩ | ⟨e, ⟨y, q, q'⟩ | ⟨⟨_, _, q⟩, -⟩⟩
        · cases q
        · exact absurd q hk
        · cases q; exact ⟨e, q'⟩
        · cases q
      have : j' = j := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hj').1 nd).mp (hj'.trans hj.symm)
      subst this
      simp [mem', h, hx, ha.value, byteAt, Val.part]
    · obtain ⟨a0, i0, h0', hn0⟩ := logged hl
      have each {l} (hin : l ∈ fp) : ∃ a w i x k j, v.Access a (c, w) i fp (.atom x k) ∧ rnd (v.rs (c, w)) i = n ∧
          fp[j]? = some l ∧ m l = byteAt (v.G.wv a) j ∧ ∀ a', v.Past c (n + 1) a' l → ¬v.G.co a a' := by
        obtain ⟨a, w', i', fp', k', j', ha, hn', hk, hj', hx, top⟩ := fresh ⟨w, fp, _, hl, hin, by simp⟩
        obtain ⟨rfl, x', k'', rfl⟩ := atom_of peace h0' ha rfl rfl hn0 hn' hk hin (List.mem_of_getElem? hj')
        exact ⟨a, w', i', x', k'', j', ha, hn', hj', hx, top⟩
      have past {a w i x k l} (h : v.Access a (c, w) i fp (.atom x k)) (hn : rnd (v.rs (c, w)) i = n) (hin : l ∈ fp) :
          v.Past c (n + 1) a l := ⟨h.writes.mpr (by simp), h.mem.mpr hin, .inr ⟨_, _, _, _, h, rfl, by omega⟩⟩
      obtain ⟨l1, hl1⟩ := List.exists_mem_of_ne_nil fp ne
      obtain ⟨a, w1, i1, x1, k1, j1, ha, hn1, -, -, top⟩ := each hl1
      have one {l} (hin : l ∈ fp) {j} (hj : fp[j]? = some l) : m l = byteAt (v.G.wv a) j := by
        obtain ⟨a', w', i', x', k', j', ha', hn', hj', hx, top'⟩ := each hin
        obtain rfl : a' = a := by
          by_contra ne'
          rcases v.admitted.wf.co_total a' a (ha'.writes.mpr (by simp)) (ha.writes.mpr (by simp))
            ⟨l, ha'.mem.mpr hin, ha.mem.mpr hin⟩ ne' with q | q
          · exact top' _ (past ha hn1 hin) q
          · exact top _ (past ha' hn' hl1) q
        rw [hx, (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hj').1 nd).mp (hj'.trans hj.symm)]
      obtain ⟨x, F⟩ := updates plain peace (A.mem he) ne h0 (alone h0' hn0) ⟨_, _, ha, rfl, hn1⟩
      refine ⟨x, ⟨F.lt, fun j l hj => ?_⟩, fun P start keep => F.fold P ?_ (start.imp_right ?_)⟩
      · have hin := List.mem_of_getElem? hj
        have h : hit l := ⟨w, fp, _, hl, hin, by simp⟩
        simp [mem', h, one hin hj, F.num, byteAt, Val.part]
      · rintro b y q ⟨⟨c', w'⟩, i, h, hc, hn⟩
        obtain rfl : c' = c := hc
        exact keep w' y q (log_of h hn)
      · rintro ⟨w', y, q, hl', est⟩
        obtain ⟨b, i', hb', hn'⟩ := logged hl'
        refine ⟨b, y, q, ⟨_, _, hb', rfl, hn'⟩, est, ?_⟩
        by_contra! no
        rcases v.admitted.wf.co_total b a (hb'.writes.mpr (by simp)) (ha.writes.mpr (by simp))
          ⟨l1, hb'.mem.mpr hl1, ha.mem.mpr hl1⟩ no.1 with q | q
        · exact no.2 q
        · exact top _ (past hb' hn' hl1) q
  refine ⟨⟨z, mem', fun _ _ _ => False, fun u fp k => C.seen u fp k ∨ (C.st u).pc = p ∧ Acc (r u) fp k, z⟩, r,
    ⟨S.moved, S.still, fun _ _ _ => .rfl, fun _ _ _ => by simp [hb], by simp [hb], by simp [hb]; exact absorb⟩, ?_⟩
  refine { G with
    le := fun u => le_rfl
    log := fun u fp k => ⟨fun i h1 h2 => by omega, fun h => h.elim⟩
    round := fun _ w => ?_
    flat := fun _ w i h1 h2 _ => ?_
    mem := fun _ l => ?_
    full := fun u i fp x k h1 h2 => by omega
    older := fun u i fp x k e lt h => ?_ }
  · rw [succ]
    obtain ⟨-, r', hr, hb'⟩ := gather w
    refine ⟨(List.getElem?_eq_some_iff.mp hr).1, state w, turn' w, fun j hj => ?_⟩
    by_contra! lt
    have := rnd_mono (v.rs (c, w)) (show j ≤ cnt w by omega)
    rw [turn, hj] at this; omega
  · rw [succ] at h1 h2
    obtain rfl : i = cnt w + 1 := by omega
    exact turn' w
  · by_cases h : hit l
    · have : mem' l = m l := ite_eq_left h
      obtain ⟨_, _, -, -, hx, -⟩ := hm l
      have idem : byteAt (m l) 0 = m l := by
        rw [hx, byteAt_idem]
      change v.Last c (n + 1) l (byteAt (mem' l) 0)
      rw [this, idem]; exact hm l
    · have : mem' l = C.mem l := ite_eq_right h
      change v.Last c (n + 1) l (byteAt (mem' l) 0)
      rw [this]
      obtain ⟨w, j, past, hj, hx, top⟩ := A.mem he l
      refine ⟨w, j, past.up (by omega), hj, hx, fun w' hp => ?_⟩
      rcases hp.last with old | ⟨u, i, fp, k, ha, hn'⟩
      · exact top w' old
      exact (h ⟨u, fp, k, log_of ha hn', ha.mem.mp hp.2.1, ha.writes.mp hp.1⟩).elim
  · rw [succ] at lt
    by_cases old : i < base u
    · exact A.older u i fp x k e old h
    have hi : i ≤ cnt u := by omega
    have hn := A.flat he u i (by omega) hi (by have := front u; omega)
    have ip := phase h.acc hn
    obtain ⟨n0, h0⟩ := A.full u i fp x k ip.1 ip.2 (ip.2.trans_le (front u)) h.acc
    intro w l hrf
    have ne : fp ≠ [] := List.ne_nil_of_mem (h.mem.mp (v.admitted.wf.rf_wf w l e hrf).2.2.2)
    obtain ⟨_, F⟩ := updates plain peace (A.mem he) ne h0 (alone h hn) ⟨_, _, h, rfl, hn⟩
    exact F.fed w l hrf

end Lachesis.Lockstep.View
