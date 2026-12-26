import Kernels.MegaMoeEightGpus.PoolH
import Kernels.MegaMoeEightGpus.EpiH

/-! # The ring's rows, their scales, weights and origins are in order

Every byte there is written once in a call, for a place that one row has (`put_one`); its writer is done with it when the row's lane adds the row to its tile's count (`put_heard`); and whoever reads a byte of that place has heard the add (`take_heard`). Bytes for which there is no row are written by nobody. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

variable {k : Job} {C : Calls} {W : World k C}

/-- Bytes in a row in a rank's buffer are of its memory, by its address. -/
theorem run_heap (h : Setup k C) {q o n : Nat} (hq : q < 8) (hn : 0 < n) : (∀ l ∈ bufRun k q o n, Hp k l) ∧ (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).host.address (bufRun k q o n) = some (C.buffer k.r q) :=
  ⟨fun l hl => by obtain ⟨b, -, hb⟩ := List.mem_map.1 hl; exact ⟨_, _, hb.symm⟩, bytes_name h hq hn⟩

namespace World
/-- What is written for a place is a number, at the buffer's address; and the copy's write is the bulk's. -/
theorem put_data (front : SafeSm W 0 114688) (TN : ToldAll W) {e : W.E} {t : Thread k} {i : Nat} (h : W.Put e t i) (hw : W.H.Writes e) : Plainly W e ∧ W.H.address e = some (C.buffer k.r k.r) ∧ (W.pc t i = 757 → W.H.IsBulk e) := by
  rcases h with ⟨h1, e0, y, b, h2, h3⟩ | ⟨h1, x, h2, -⟩
  · obtain ⟨-, rfl, -, ls, r, w, u0, c1, c2, c3, -, c4⟩ := out_events TN h1 h2
    have hp := past_of h2
    obtain rfl : e = w := (c4 h3).resolve_left fun h => by
      subst h; simp [Exec.Writes, Exec.acc?, c1, Op.writes] at hw
    obtain ⟨fp, ⟨hfp, had⟩, c2⟩ : ∃ fp, ((∀ l ∈ fp, Hp k l) ∧ (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).host.address fp = some (C.buffer k.r k.r)) ∧ W.H.ev e = .unit e0 ⟨fp, .copy r⟩ := ⟨_, run_heap W.set W.set.gpu (Nat.succ_pos 7167), c2⟩
    have D : Dev W e t i ⟨fp, .copy r⟩ := ⟨⟨e0, c2, _, h2, .inr rfl⟩, .inr ⟨r, rfl⟩, hfp⟩
    have hrd : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, c1, Op.reads]
    have hwp := pull_warp (ev_len h2) hp (by omega)
    obtain ⟨n, hn⟩ := (W.ha.wf.rv_wf r hrd).number fun w l hrf => by
      obtain ⟨hw', -, hl1, hl2⟩ := W.ha.wf.rf_wf _ _ _ hrf
      obtain ⟨l0, hl0, hl3⟩ : ∃ l0 ∈ ls, l = k.byte l0 := by
        have : l ∈ ls.map k.byte := by rw [← World.fp_unit c1]; exact hl2
        obtain ⟨l0, h1, h2⟩ := List.mem_map.1 this; exact ⟨l0, h1, h2.symm⟩
      obtain ⟨o, rfl, o1, o2⟩ := c3 l0 hl0
      have hl3 : l = sm k t.1 o := by
        rw [hl3]
        have := map_lone (k := k) (fp := [sm k t.1 o]) fun l hl => by rw [List.mem_singleton.1 hl]; infer_instance
        simpa using this
      subst hl3
      obtain ⟨n, hn⟩ : ∃ n, W.H.wv w = .num n := by
        rcases (front t.1 o (Nat.zero_le _) (by unfold rowAt at o2; omega)).feed hrd (fun ⟨_, _, h⟩ => by rw [c1] at h; cases h) (by simp [Exec.obj, Exec.acc?, c1, Op.obj]) hl2 hw' hl1 with h | hc | ⟨x, hx, hxl, hwx, hne, hc⟩
        · exact h
        · exact absurd hc (W.ha.not_cause_rf hrf)
        · exact (W.ha.no_read_overwritten hrf hx hxl (by rintro rfl; exact W.ha.wf.co_irrefl _ hwx) hne hc hwx).elim
      rw [hn]; rfl
    refine ⟨⟨D.obj, D.data.2.2, fun _ _ => ⟨n, by simp only [Exec.wv, c2, Exec.acc?]; exact hn⟩⟩, ?_, fun _ => ⟨e0, by simp [Exec.issueOf, c2], by simp only [Exec.asyncOp, h2]; rfl⟩⟩
    unfold Exec.address; rw [c2]; exact had
  · refine ⟨⟨by simp [Exec.obj, Exec.acc?, h2, Op.obj, Op.mapR], fun op hop _ => ?_, fun _ _ => ⟨x, by simp [Exec.wv, Exec.acc?, h2, Op.mapR]⟩⟩, ?_, fun h => ?_⟩
    · simp only [Exec.acc?, h2, Option.mem_def, Option.some.injEq] at hop
      subst hop; simp [Op.defined, Op.mapR]
    · unfold Exec.address; rw [h2]; exact bytes_name W.set W.set.gpu (by decide)
    · rw [h] at h1; exact absurd h1 (by decide)

/-- **What is written in the ring comes before whoever reads it.** -/
theorem pooled_first (front : SafeSm W 0 114688) (S : Sums W) (TN : ToldAll W) (O : Opened W) {a b : W.E} {o : Nat} (hR : Pooled o) (ma : W.Mine a) (mb : W.Mine b) (hw : W.H.Writes a) (hm : W.H.IsMemOp b) (hb : ¬W.H.Writes b) (hl : W.H.In a (buf k o)) (hl' : W.H.In b (buf k o)) : W.H.Cause a b := by
  have hne : a ≠ b := fun h => hb (h ▸ hw)
  obtain ⟨t, i, hi, hp, h, hs⟩ := put_for S TN ma hw hl hR
  obtain ⟨-, had, hbk⟩ := put_data front TN h hw
  obtain ⟨u, iu, x, d1, d2, d3⟩ := take_heard S TN O mb hm hb hl' hR hi hp hs
  rcases put_heard S TN hi hp h d1 with ⟨p1, p2⟩ | ⟨p0, f, p1, p2, p3⟩
  · rcases d3 with ⟨⟨v, r, j, A, d0⟩, -, d3⟩ | ⟨v, iv, b0, i0, g, m, D, g1, g2, g3, g4, g5⟩
    · refine W.ha.base_cause (p2.trans d3) p1 (proxy_own d0 (by simp)) (had.trans ?_)
      unfold Exec.address; rw [d0]; exact (bytes_name W.set W.set.gpu (by decide)).symm
    · exact D.behind hne (Exec.BasePath.reach p2) (.inl p1) g4 g3 g1 g5 (had.trans g2.symm)
  · rcases d3 with ⟨-, d3, -⟩ | ⟨v, iv, b0, i0, g, m, D, g1, g2, g3, g4, g5⟩
    · exfalso
      obtain ⟨-, -, h3, h4⟩ := hs
      have hlt := place_lt S hi hp (by rw [p0]; unfold Turning; decide)
      rw [p0] at h3 h4; simp only [putAt, putLen, reduceIte] at h3 h4; omega
    · exact D.behind hne ⟨f, .single (.inl p1), .refl⟩ (.inr (.inr (.inr ⟨hbk p0, p1, .inr p2⟩))) (p3.trans g4) g3 g1 g5 (had.trans g2.symm)

/-- **A byte of the ring, of its scales or weights, or of the origins, is in order.** -/
theorem neat_pooled (front : SafeSm W 0 114688) (S : Sums W) (TN : ToldAll W) (O : Opened W) {o : Nat} (hR : Pooled o) : Neat W (buf k o) where
  data {e} me hm hl := by
    by_cases hw : W.H.Writes e
    · obtain ⟨t, i, -, -, h, -⟩ := put_for S TN me hw hl hR
      exact (put_data front TN h hw).1
    · rcases take_by S TN me hm hw hl hR with ⟨v, iv, c, n, x, u, g1, -⟩ | ⟨v, iv, c, w, n, s, x, u, g1, -⟩ | ⟨v, iv, i0, b, c, g1, g2, D, -⟩
      · have := Data.read g1; exact ⟨this.1, this.2.2, fun h => absurd h hw⟩
      · have := Data.read g1; exact ⟨this.1, this.2.2, fun h => absurd h hw⟩
      · exact ⟨D.obj, D.data.2.2, fun h => absurd h hw⟩
  order {a b} ma mb hne hw hm hl hl' hsu := by
    by_cases hb : W.H.Writes b
    · exfalso
      obtain ⟨t, i, hi, hp, h, hs⟩ := put_for S TN ma hw hl hR
      obtain ⟨t', i', hi', hp', h', hs'⟩ := put_for S TN mb hb hl' hR
      obtain ⟨rfl, rfl⟩ := put_one S hi hi' hp hp' hs hs'
      exact (put_same TN h h').elim hne hsu
    · exact .inr (.inl (pooled_first front S TN O hR ma mb hw hm hb hl hl'))
/-- **Whose row is at each place of the ring.** -/
theorem neat_owners (front : SafeSm W 0 114688) (S : Sums W) (TN : ToldAll W) (O : Opened W) : NeatBuf W 155357952 165449472 := fun _ h1 h2 => neat_pooled front S TN O (.inl ⟨h1, h2⟩)
/-- **The ring's rows.** -/
theorem neat_pool (front : SafeSm W 0 114688) (S : Sums W) (TN : ToldAll W) (O : Opened W) : NeatBuf W 391748352 1272552192 := fun _ h1 h2 => neat_pooled front S TN O (.inr ⟨h1, h2.trans (by decide)⟩)
/-- **Their scales.** -/
theorem neat_poolScales (front : SafeSm W 0 114688) (S : Sums W) (TN : ToldAll W) (O : Opened W) : NeatBuf W 1272552192 1492753152 := fun _ h1 h2 => neat_pooled front S TN O (.inr ⟨le_trans (by decide) h1, h2.trans (by decide)⟩)
/-- **Their weights.** -/
theorem neat_poolWeights (front : SafeSm W 0 114688) (S : Sums W) (TN : ToldAll W) (O : Opened W) : NeatBuf W 1492753152 1493244672 := fun _ h1 h2 => neat_pooled front S TN O (.inr ⟨le_trans (by decide) h1, h2⟩)
end World
end Lachesis.MegaMoeEightGpus
