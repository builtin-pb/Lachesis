import Kernels.MegaMoeEightGpus.DataStep
import Kernels.MegaMoeEightGpus.DataWeight
import Kernels.MegaMoeEightGpus.DataToken
import Kernels.MegaMoeEightGpus.EpiY
import Kernels.MegaMoeEightGpus.PoolM
import Kernels.MegaMoeEightGpus.FineT

/-! # The numbers that the matrix unit takes from the stages -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World

/-- **What lies in the buffer is what a loader's copy finds there.** -/
theorem lies_taken (F : Finished W) (TN : ToldAll W) {o v : Nat} (hv : W.Lies (buf k o) v) (hR : Pooled o ∨ Epi.Midway o ∨ At.token ≤ o ∧ o < At.sharedInner) {q w i0 : W.E} {t : Thread k} {i : Nat} {ls : List Loc} {x : Val} (ev : W.H.ev q = .unit i0 ⟨ls, .read .weak (.feed .src) x⟩)
    (ev0 : W.H.ev i0 = .own t (t, i) 0 (.issue .bulkMb)) (hpc : W.pc t i = 1413 ∨ W.pc t i = 1417) (hrf : W.H.rf w (buf k o) q) : LeavesAt W.X w (buf k o) v := by
  have S := F.totals.toSums
  have mq : W.Mine q := ⟨t, by simp [Exec.thOf, ev, ev0]⟩
  have nw : ¬W.H.Writes q := by simp [Exec.Writes, Exec.acc?, ev, Op.writes]
  have hrd : W.H.Reads q := by simp [Exec.Reads, Exec.acc?, ev, Op.reads]
  have hlq := (W.ha.wf.rf_wf _ _ _ hrf).2.2.2
  have hns : ∀ {o}, Pooled o ∨ Epi.Midway o → ¬MegaMoeEightGpus.Shared o := fun h => by unfold Pooled Epi.Midway at h; unfold MegaMoeEightGpus.Shared At.token At.sharedInner; omega
  refine lies_read F (hR.elim (fun h => .inl (hns (.inl h))) fun h => h.elim (fun h => .inl (hns (.inr h))) .inr) hv mq hrf nw fun hs a ma wa la => ?_
  rcases hR with hR | hR | hR
  · exact World.pooled_first F.rooms.front S TN F.opened hR ma mq wa (.inl hrd) nw la hlq
  · obtain ⟨u, j, n, kd, b0, s, y, cp, P⟩ := Epi.mid_put TN (Epi.mid_use TN (fetches_all W) tails ma (.inr wa) la hR) wa
    exact P.heard F.rooms.front F.uses S TN F.opened la ev ev0 hpc ⟨_, rfl⟩ hlq
  · exact absurd (by unfold MegaMoeEightGpus.Shared; omega) hs

/-- An address of the rank's buffer, and of a tensor. -/
theorem buf_loc (h : Setup k C) {o : Nat} {l : Front.Loc} (ho : o < At.size) (hl : k.ℓ.allocLoc 1 (C.buffer k.r k.r + o) = some l) : k.byte (k.own l) = buf k o := by
  obtain ⟨a, A, h1, h2, h3, rfl⟩ := allocLoc_byte hl
  obtain ⟨h4, h5⟩ := (Addr.of hl).same h h.gpu rfl ho
  rw [Job.byte_heap, h4, h5]; rfl
theorem ten_loc (h : Setup k C) {x : Arr} {o : Nat} {l : Front.Loc} (ho : o < x.size k.rows) (hl : k.ℓ.allocLoc 1 (x.addr k.g + o) = some l) : k.byte (k.own l) = tenOf k x o := by
  obtain ⟨a, A, h1, h2, h3, rfl⟩ := allocLoc_byte hl
  obtain ⟨B, b1, b2, b3⟩ := tensor_alloc h x
  obtain ⟨h4, h5⟩ := (Addr.of hl).alloc h b1 (by omega) (by omega)
  rw [Job.byte_heap, h4, tensor_mem h, show _ - A.base = o by omega]; rfl

/-- **Through a copy into a stage**: what each byte of the device's memory that may stand at the place has, the unit finds. -/
theorem stage_has (F : Finished W) {r w i0 : W.E} {c o p v : Nat} (hrf : W.H.rf w (sm k c o) r) (ho : W.H.obj r = false) (hp : (W.H.fp r)[p]? = some (sm k c o))
    (key : ∀ u, (W.H.fp w)[u]? = some (sm k c o) → ∃ a, W.Carries w i0 u a ∧ ∀ {l : Front.Loc} {q w2 : W.E} {ls : List Loc} {x : Val}, k.ℓ.allocLoc 1 a = some l → W.H.ev q = .unit i0 ⟨ls, .read .weak (.feed .src) x⟩ → W.H.rf w2 (k.byte (k.own l)) q → LeavesAt W.X w2 (k.byte (k.own l)) v) :
    (W.H.rv r).part 8 p = some v := by
  obtain ⟨hww, hrd, hlw, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  refine get_part hrf ⟨hww, hlw, fun u hu => ?_⟩ (by rw [(home_sm W c o).2]; rfl) (F.num hrd ho) hp
  obtain ⟨a, ⟨q, fp, ls, x, l, h1, h2, h3, h4⟩, h⟩ := key u hu
  have hq : W.H.Reads q := by simp [Exec.Reads, Exec.acc?, h2, Op.reads]
  have hfq : (W.H.fp q)[u]? = some (k.byte (k.own l)) := by rw [World.fp_unit h2, List.getElem?_map, h3]; rfl
  obtain ⟨w2, hw2⟩ := W.ha.wf.rf_total q _ hq (List.mem_of_getElem? hfq)
  rw [copy_part h1]
  have hsp : (W.H.space (k.byte (k.own l))).bits = 8 := by
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h4
    rw [Job.byte_heap, space_none W]; rfl
  have := get_part hw2 (h h4 h2 hw2) hsp (F.num hq (by simp [Exec.obj, Exec.acc?, h2, Op.obj])) hfq
  exact this
end World

section
variable {r : W.E} {c n q : Nat} {own second : Bool} {b s e h : Nat}

/-- **The matrix**: row `R` of the block's 128. -/
theorem weight_byte (F : Finished W) (S : W.Step r c n q own second b s e h) {R z : Nat} (hR : R < 128) (hz : z < 128) (hz' : own = false → z % 16 < 8) :
    W.Finds r (sm k c (120832 + 16384 * ((begins W (ld c) n + q) % 6) + swung R z)) (matByte k own second e (128 * (2 * s + c % 2) + R) (if own then 128 * q + z else 64 * q + (8 * (z / 16) + z % 16))) := by
  intro p hp
  have TN : ToldAll W := World.told_all F.totals.toSums F.counted
  have hT := swung_lt (R := R) hz
  obtain ⟨w, t, i, i0, a, hrf, ho, Z, -, e1, hq⟩ := step_fill F TN S (j := 5) (by decide) (by change 120832 + 16384 * _ ≤ _; omega) (by change _ < 120832 + 16384 * _ + 16384; omega) hp
  obtain ⟨_, t', i', _, y, x, h0, hr, hw, hst, hc, T0, he, hh⟩ := S.read
  refine World.stage_has (i0 := i0) F hrf ho hp fun u hu => ?_
  obtain ⟨x, h1, h2, rfl⟩ := weight_from F.totals.toSums TN Z (by rw [e1]) hq hc.symm T0 he hR hz hz' hu
  refine ⟨_, h1, fun hl _ hw2 => ?_⟩
  rw [ten_loc W.set h2 hl] at hw2 ⊢
  have := matrix_read F (by cases own <;> cases second <;> decide) hw2 h2
  unfold matByte
  cases own <;> exact this
/-- **And its scales**, each of the four of a word. -/
theorem weight_scale (F : Finished W) (S : W.Step r c n q own second b s e h) {R z : Nat} (hR : R < 128) (hz : z < 4) :
    W.Finds r (sm k c (225280 + 512 * ((begins W (ld c) n + q) % 6) + 4 * turn R + z)) (scaleAt k.S (tensor k.j k.r (matScaleOf own second)) (highOf second) (wideOf second) (if own then 0 else e) (128 * (2 * s + c % 2) + R) (4 * q + z)) := by
  intro p hp
  have TN : ToldAll W := World.told_all F.totals.toSums F.counted
  have hT := turn_low hR
  obtain ⟨w, t, i, i0, a, hrf, ho, Z, -, e1, hq⟩ := step_fill F TN S (j := 6) (by decide) (by change 225280 + 512 * _ ≤ _; omega) (by change _ < 225280 + 512 * _ + 512; omega) hp
  obtain ⟨_, t', i', _, y, x, h0, hr, hw, hst, hc, T0, he, hh⟩ := S.read
  refine World.stage_has (i0 := i0) F hrf ho hp fun u hu => ?_
  obtain ⟨x, h1, h2, hx⟩ := wscale_from F.totals.toSums TN Z (by rw [e1]) hq hc.symm T0 he hR hz hu
  refine ⟨_, h1, fun hl _ hw2 => ?_⟩
  rw [ten_loc W.set h2 hl] at hw2 ⊢
  have := matrix_read F (by cases own <;> cases second <;> decide) hw2 h2
  unfold scaleAt
  rwa [show (4 * q + z) / 4 = q by omega, show (4 * q + z) % 4 = z by omega, ← hx]

/-- Where the rows and scales of a field lie, for a tile that it has. -/
theorem off_in {own second : Bool} {o : Nat} (h : (fieldOf own).off second ≤ o ∧ o < (fieldOf own).off second + wideOf second * linesOf own ∨ (fieldOf own).scaleOff second ≤ o ∧ o < (fieldOf own).scaleOff second + 4 * ((fieldOf own).column * (wideOf second / 128))) : o < At.size ∧ (Pooled o ∨ Epi.Midway o ∨ At.token ≤ o ∧ o < At.sharedInner) := by
  unfold Pooled Epi.Midway
  cases own <;> cases second <;> simp only [Field.off, Field.scaleOff, fieldOf, ring, home, wideOf, linesOf, At.row, At.rowScale, At.inner, At.innerScale, At.token, At.sharedScale, At.sharedInner, At.sharedInnerScale, At.size, Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;> omega

/-- **The rows**: row `m` of the block's half of the tile. -/
theorem token_byte (F : Finished W) (S : W.Step r c n q own second b s e h) {m z v : Nat} (hm : m < (h + 15) / 16 * 8) (hz : z < 128)
    (hv : W.Lies (buf k ((fieldOf own).off second + wideOf second * (192 * b + c % 2 * ((h + 15) / 16 * 8) + m) + (128 * q + z))) v) : W.Finds r (sm k c (47104 + 12288 * ((begins W (ld c) n + q) % 6) + swung m z)) v := by
  intro p hp
  have TN : ToldAll W := World.told_all F.totals.toSums F.counted
  have hT := swung_lt (R := m) hz
  obtain ⟨_, t', i', _, y, x, h0, hr, hw, hst, hc, T0, he, hh⟩ := S.read
  obtain ⟨⟨-, h192⟩, hb⟩ := tile_in F.totals.toSums T0 hh
  obtain ⟨w, t, i, i0, a, hrf, ho, Z, -, e1, hq⟩ := step_fill F TN S (j := 3) (by decide) (by change 47104 + 12288 * _ ≤ _; omega) (by change _ < 47104 + 12288 * _ + 12288; omega) hp
  refine World.stage_has (i0 := i0) F hrf ho hp fun u hu => ?_
  have h1 := token_from F.totals.toSums TN Z (by rw [e1]) hq hc.symm T0 hh hm hz hu
  have hhalf : c % 2 * ((h + 15) / 16 * 8) + m < 192 := by rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with h | h <;> rw [h] <;> omega
  have hqw := S.step
  have h7 := Nat.mul_le_mul_left (wideOf second) (show 192 * b + c % 2 * ((h + 15) / 16 * 8) + m + 1 ≤ linesOf own by omega)
  rw [Nat.mul_add, Nat.mul_one] at h7
  obtain ⟨g1, g2⟩ := off_in (own := own) (second := second) (o := (fieldOf own).off second + wideOf second * (192 * b + c % 2 * ((h + 15) / 16 * 8) + m) + (128 * q + z)) (.inl ⟨by omega, by omega⟩)
  refine ⟨_, h1, fun hl ev hw2 => ?_⟩
  rw [buf_loc W.set g1 hl] at hw2 ⊢
  exact lies_taken F TN hv g2 ev Z.issue (.inl ((put34 _ Z.line).1 rfl)) hw2
/-- **And their scales**, of all the tile's rows in either block. -/
theorem token_scale (F : Finished W) (S : W.Step r c n q own second b s e h) {m z v : Nat} (hm : m < 192) (hz : z < 4)
    (hv : W.Lies (buf k ((fieldOf own).scaleAt ((fieldOf own).scaleOff second) (192 * b + m) (4 * q + z))) v) : W.Finds r (sm k c (219136 + 1024 * ((begins W (ld c) n + q) % 6) + 4 * turn m + z)) v := by
  intro p hp
  have TN : ToldAll W := World.told_all F.totals.toSums F.counted
  have hT := turn_low' hm
  obtain ⟨_, t', i', _, y, x, h0, hr, hw, hst, hc, T0, he, hh⟩ := S.read
  obtain ⟨⟨-, h192⟩, hb⟩ := tile_in F.totals.toSums T0 hh
  obtain ⟨w, t, i, i0, a, hrf, ho, Z, -, e1, hq⟩ := step_fill F TN S (j := 4) (by decide) (by change 219136 + 1024 * _ ≤ _; omega) (by change _ < 219136 + 1024 * _ + 1024; omega) hp
  refine World.stage_has (i0 := i0) F hrf ho hp fun u hu => ?_
  have h1 := tscale_from F.totals.toSums TN Z (by rw [e1]) hq hc.symm T0 hm hz hu
  have hqw := S.step
  obtain ⟨g1, g2⟩ := off_in (own := own) (second := second) (o := (fieldOf own).scaleAt ((fieldOf own).scaleOff second) (192 * b + m) (4 * q + z)) (.inr (by
    unfold Field.scaleAt
    rw [show (192 * b + m) / 192 = b by omega, show (192 * b + m) % 192 = m by omega, show (4 * q + z) / 4 = q by omega, show (4 * q + z) % 4 = z by omega]
    have h7 := Nat.mul_le_mul_left (fieldOf own).column (show q + 1 ≤ wideOf second / 128 from hqw)
    rw [Nat.mul_add, Nat.mul_one] at h7
    have hcol : 256 * b + 256 ≤ (fieldOf own).column := by
      cases own <;> simp only [linesOf, Bool.false_eq_true, ite_true, ite_false] at hb
      · show 256 * b + 256 ≤ 983040; omega
      · show 256 * b + 256 ≤ 138240; omega
    omega))
  refine ⟨_, h1, fun hl ev hw2 => ?_⟩
  rw [buf_loc W.set g1 hl] at hw2 ⊢
  exact lies_taken F TN hv g2 ev Z.issue (.inr ((put34 _ Z.line).2 rfl)) hw2
end
end Lachesis.MegaMoeEightGpus
