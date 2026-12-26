import Kernels.FA4Causal.Words

/-! # The outputs in global memory

Each block of the grid is worked on by one block of threads, in one tile: the scheduler names none twice, and none that runs. So a byte of the output is stored by the 32 lanes of one warp, by one entry, all with the same value; a word of the log-sum-exp by one lane. The inputs are only read.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- A tile after the first was given by a request of the block, its cluster cancelled. -/
theorem given_by (h : Setup k d q) (hs : (k.prog d).Scheduled runs) {t : Thread k} (ht : runs t ≠ []) {m : Nat} (hm : m + 1 < (world runs t.1).T) :
    ∃ (u : Thread k) (i : Nat), u.1 = t.1 ∧ (k.prog d).Cancels runs u i ((world runs t.1).block k t.1 (m + 1)) := by
  obtain ⟨c', -, e⟩ := (world_lawful h hs t ht).yes m hm
  have hl : m < (answers runs t.1).length := by
    have h1 : (world runs t.1).T = ((answers runs t.1).takeWhile (Yes k)).length + 1 := rfl
    have := (List.takeWhile_sublist (l := answers runs t.1) (Yes k)).length_le; omega
  have hr : (world runs t.1).resp m ∈ answers runs t.1 := by
    change (answers runs t.1).getD m 0 ∈ _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]; exact List.getElem_mem hl
  have hb : (world runs t.1).block k t.1 (m + 1) = c' := by change ((clcAnswer k.clusters ((world runs t.1).resp m)).bind id).getD 0 = c'; rw [e]; rfl
  rw [hb]
  generalize (world runs t.1).resp m = x at e hr
  unfold answers at hr
  split at hr
  · rename_i hc
    obtain ⟨r, hr, e'⟩ := List.mem_filterMap.1 hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    have e' := asked e'
    exact ⟨(⟨t.1, hc.1⟩, ⟨_, hc.2⟩), i, rfl, x, 0, by simp only [ownAt, hi, Option.bind_some, e']; rfl, e⟩
  · cases hr

/-- No two tiles of a block are the same. -/
theorem tile_once (h : Setup k d q) (hs : (k.prog d).Scheduled runs) {t : Thread k} (ht : runs t ≠ []) {m n : Nat} (hmn : m < n) (hn : n + 1 < (world runs t.1).T) : (world runs t.1).block k t.1 (m + 1) ≠ (world runs t.1).block k t.1 (n + 1) := by
  have hL := world_lawful h hs t ht
  obtain ⟨a, -, ea⟩ := hL.yes m (by omega)
  obtain ⟨b, -, eb⟩ := hL.yes n hn
  have h1 : (world runs t.1).block k t.1 (m + 1) = a := by change ((clcAnswer k.clusters ((world runs t.1).resp m)).bind id).getD 0 = a; rw [ea]; rfl
  have h2 : (world runs t.1).block k t.1 (n + 1) = b := by change ((clcAnswer k.clusters ((world runs t.1).resp n)).bind id).getD 0 = b; rw [eb]; rfl
  rw [h1, h2]; rintro rfl
  have hl : n < (answers runs t.1).length := by
    have h1 : (world runs t.1).T = ((answers runs t.1).takeWhile (Yes k)).length + 1 := rfl
    have := (List.takeWhile_sublist (l := answers runs t.1) (Yes k)).length_le; omega
  have hp : (answers runs t.1).Pairwise fun x y => ∀ c', clcAnswer k.clusters x = some (some c') → clcAnswer k.clusters y ≠ some (some c') := by
    unfold answers
    split
    · rename_i hc
      rw [asks, List.pairwise_filterMap, List.pairwise_iff_getElem]
      intro i j hi hj hij x hx y hy c' ex ey
      have := (hs.2.2 (⟨t.1, hc.1⟩, ⟨_, hc.2⟩) i c' ⟨x, 0, by simp [ownAt, List.getElem?_eq_getElem hi, asked hx], ex⟩).1 (⟨t.1, hc.1⟩, ⟨_, hc.2⟩) j ⟨y, 0, by simp [ownAt, List.getElem?_eq_getElem hj, asked hy], ey⟩
      omega
    · exact .nil
  have hg (j : Nat) (hj : j < (answers runs t.1).length) : (world runs t.1).resp j = (answers runs t.1)[j] := by
    change (answers runs t.1).getD j 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hg m (by omega)] at ea; rw [hg n hl] at eb
  exact List.pairwise_iff_getElem.1 hp m n (by omega) hl hmn _ ea eb

/-- **A block of the grid is one tile's.** -/
theorem block_one (h : Setup k d q) (hs : (k.prog d).Scheduled runs) {t u : Thread k} (ht : runs t ≠ []) (hu : runs u ≠ []) {m n : Nat} (hm : m < (world runs t.1).T) (hn : n < (world runs u.1).T) (e : (world runs t.1).block k t.1 m = (world runs u.1).block k u.1 n) : t.1 = u.1 ∧ m = n := by
  have own {t u : Thread k} (ht : runs t ≠ []) (hu : runs u ≠ []) {n : Nat} (hn : n + 1 < (world runs u.1).T) (e : (world runs t.1).block k t.1 0 = (world runs u.1).block k u.1 (n + 1)) : False := by
    obtain ⟨v, i, -, hv⟩ := given_by h hs hu hn
    rw [← e] at hv
    exact ht ((hs.2.2 _ _ _ hv).2 t (h.clu _))
  rcases m with _ | m <;> rcases n with _ | n
  · exact ⟨Fin.ext e, rfl⟩
  · exact (own ht hu hn e).elim
  · exact (own hu ht hm e.symm).elim
  · obtain ⟨v, i, hv, h1⟩ := given_by h hs ht hm
    obtain ⟨w, j, hw, h2⟩ := given_by h hs hu hn
    rw [e] at h1
    obtain ⟨rfl, rfl⟩ := (hs.2.2 _ _ _ h1).1 _ _ h2
    have htu : t.1 = u.1 := hv.symm.trans hw
    refine ⟨htu, ?_⟩
    rw [htu] at e hm
    rcases Nat.lt_trichotomy m n with hl | rfl | hl
    · exact (tile_once h hs hu hl hn e).elim
    · rfl
    · exact (tile_once h hs hu hl hm e.symm).elim

/-! ## Who writes a byte -/

theorem nest_inj {a a' b b' B : Nat} (hb : b < B) (hb' : b' < B) (h : a * B + b = a' * B + b') : a = a' ∧ b = b' := by
  have h1 : (a * B + b) / B = a := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]
  have h2 : (a' * B + b') / B = a' := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb', Nat.add_zero]
  have : a = a' := by rw [← h1, ← h2, h]
  subst this; exact ⟨rfl, by omega⟩

/-- An event that stores a tile's piece in the output, at byte `l`. -/
inductive Tiled (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (l : Loc) (e : E) : Prop
  | mk {t x i b' i0 g t0 u v L r0 e0 y0} (hw : wp t = 13) (ht : t0 < (wld runs t).T) (hu : u < 2) (hv : v < 2) (hp : x.place = (t0 + 1, 0, 4 * u + 1 + v)) (hL : L = (wld runs t).block k t.1 t0)
      (hx : x.act = .store (outAt_ u + 16384 * v) (64 * v) (q.row0 L + 128 * u) (q.tileH L) (q.tileB L)) (K : Work k q runs P ts F' H t x i 1 .bulkGroup ⟨g, .copy 0⟩ b' i0 e)
      (hr : r0 < 128 ∧ e0 < 64) (hl : l ∈ g ∧ Dst k q (q.tileH L) (q.tileB L) (q.row0 L + 128 * u + r0) (64 * v + e0) y0 l) : Tiled k q runs P ts F' H l e
/-- One that stores a word of the log-sum-exp. -/
inductive Logged (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (l : Loc) (e : E) : Prop
  | mk {t x i g t0 u L j'} {v : Nat} (hw : 8 ≤ wp t ∧ wp t < 12) (ht : t0 < (wld runs t).T) (hu : u < 2) (hp : x.place = (t0 + 1, (wld runs t).n k q t.1 t0, 100 + u)) (hL : L = (wld runs t).block k t.1 t0) (hr : q.row0 L + rowOf (wp t) (ln t) + 128 * u < q.queries)
      (hx : x.act = .stl (q.tileH L) (q.tileB L) (q.row0 L + rowOf (wp t) (ln t) + 128 * u)) (D : Do k q runs P ts F' H t x i 0 (.acc ⟨g, .write .weak v⟩) e)
      (hj : j' < 4) (hl : l ∈ g ∧ k.allocLoc 1 (q.lse + 4 * ((q.tileB L * q.heads + q.tileH L) * q.queries + (q.row0 L + rowOf (wp t) (ln t) + 128 * u)) + j') = some l) : Logged k q runs P ts F' H l e

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' m n p p' c : Nat} {x x' : Item} {r r' : Rec} {e e' i0 e0 a b w : E} {y y' : Ev Loc} {l : Loc}
include W

theorem ran (D : Do k q runs P ts F' H t x i j y e) : runs t ≠ [] := by
  obtain ⟨⟨r, hs⟩, -⟩ := D
  intro h; have := hs.rec_; rw [h] at this; cases this

/-- **What is done to global memory**: an input is read, or an output written. -/
theorem heap_at (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hl : H.In e l) {n o : Nat} (hh : l = .heap n o) :
    (InByte k q l ∧ H.Data e ∧ ¬H.Writes e) ∨ H.Data e ∧ ¬H.Reads e ∧ (Tiled k q runs P ts F' H l e ∨ Logged k q runs P ts F' H l e) := by
  have nb {c' o' n' : Nat} (h : l ∈ by_ c' o' n') : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [hh, sm_eq] at h; cases h
  cases hev : H.ev e with
  | init l v => exact (hi ⟨_, _, hev⟩).elim
  | own t rr j y =>
    obtain ⟨b, rfl⟩ : ∃ b, y = .acc b := by cases y <;> simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hm ⊢
    have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
    rcases W.evo hev with ⟨x, i, rfl, D, hA⟩ | ⟨-, -, h⟩ | h | h
    · have hD := W.data D.seen.choose_spec.came
      generalize hx : x.act = a at hA hD
      cases hA with
      | stl hg =>
        obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hl'
        have hj4 : j' < 4 := by have h1 := (List.getElem?_eq_some_iff.1 hj').1; have h2 := hg.1; change j' < List.length _ at h1; exact h2 ▸ h1
        have ha := hg.2 j' l hj'
        have hD := hD rfl
        generalize hpl : x.place = pl at hD
        cases hD with
        | @lse t0 u hw0 ht hu hr => exact .inr ⟨.write hev, by simp [Exec.Reads, acc?, hev, Op.reads], .inr (.mk hw0 ht hu hpl rfl hr hx D hj4 ⟨hl', ha⟩)⟩
      | meetA | meetW | barA | barW | wg | room | relinq | free => rw [hh] at hl'; simp at hl'
      | grant | freeCells => obtain ⟨_, _, h⟩ := mem_cells hl'; rw [hh] at h; cases h
      | _ => exact (nb hl').elim
    · obtain ⟨v, -, j', -, h⟩ := h _ hl'; rw [hh] at h; cases h
    · rw [h] at hl'; cases hl'
    · obtain ⟨_, _, _, h⟩ := h l hl'; rw [hh] at h; cases h
  | unit i0 b' =>
    have hl' : l ∈ b'.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, x, i, j, op, b, hK⟩ | ⟨h, -⟩
    swap; · obtain ⟨_, _, _, h⟩ := h l hl'; rw [hh] at h; cases h
    have hlb : l ∈ b.fp := hK.fp ▸ hl'
    have hD := W.data hK.issue.seen.choose_spec.came
    have hA := hK.acc
    generalize hx : x.act = a at hA hD
    cases hA with
    | @loadR _ _ inp _ _ h b0 _ _ _ _ hm' =>
      left
      have hD := hD rfl
      have hrec := hK.issue.seen.choose_spec.rec_
      obtain ⟨r, e1, y1, h6, h7, h8, h9, h10⟩ := hm'.source l hlb
      have hbd : h < q.heads ∧ b0 < q.batches := by
        generalize x.place = pl at hD
        cases hD with
        | loadQ _ _ ht => have hL := W.blk hrec ht; exact ⟨tileH_lt (L := (wld runs t).block k t.1 _) W.set, tileB_lt W.set hL⟩
        | loadK _ _ ht => have hL := W.blk hrec ht; exact ⟨tileH_lt (L := (wld runs t).block k t.1 _) W.set, tileB_lt W.set hL⟩
      have hop := hK.read _ _ _ rfl
      obtain ⟨fp', op'⟩ := b'; simp only at hop; subst hop
      exact ⟨⟨inp, r.toNat, h, b0, 2 * e1 + y1, by omega, hbd.1, hbd.2, by omega, by rw [← h10]; congr 1; omega⟩, .unit_read hev, by simp [Exec.Writes, acc?, hev, Op.writes]⟩
    | storeW hm' =>
      right
      obtain ⟨r0, e0, y0, h1, h2, h3, h4⟩ := (hm'.place l).1 hlb
      have hD := hD rfl
      obtain ⟨e', b1', b1, hop, -⟩ := hK.copy _ rfl
      have hbk : op = .bulkGroup := (W.take_op (x := x) hx hK.issue).1
      subst hbk
      obtain ⟨fp', op'⟩ := b'; simp only at hop; subst hop
      refine ⟨.copy hev, by simp [Exec.Reads, acc?, hev, Op.reads], .inl ?_⟩
      generalize hpl : x.place = pl at hD
      cases hD with
      | @store t0 u v hw0 ht hu hv => exact .mk hw0 ht hu hv hpl rfl hx hK ⟨h1, h2⟩ ⟨hlb, h4⟩
    | storeR hm' => exact (nb (hm'.source l hlb)).elim
    | tcld | tcst => have := List.mem_singleton.1 hlb; rw [hh] at this; cases this
    | loadW hm => exact (nb ((hm.whole l).1 (.inl hlb))).elim
    | loadZ hm => exact (nb ((hm.whole l).1 (.inr hlb))).elim
    | loadS | commit | askW | askS => exact (nb hlb).elim
    | scores hU ha =>
      have rows {o i : Nat} (h : l ∈ rowsOf t.1 o i) : False := by
        unfold rowsOf at h; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        obtain ⟨r, -, e, -, y, -, h⟩ := h; rw [hh, sm_eq] at h; cases h
      rcases hU.cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨-, _, rfl⟩ | ⟨_, rfl⟩
      · exact (rows hlb).elim
      · exact (rows hlb).elim
      all_goals obtain ⟨_, _, -, -, h⟩ := mem_plate hlb; rw [hh] at h; cases h
    | sums hU ha =>
      rcases hU.cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨-, _, rfl⟩ | ⟨_, rfl⟩
      · unfold probOf at hlb; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hlb
        obtain ⟨r, -, e, -, h⟩ := hlb; rw [hh] at h; cases h
      · unfold colsOf at hlb; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hlb
        obtain ⟨r, -, e, -, y, -, h⟩ := hlb; rw [hh, sm_eq] at h; cases h
      all_goals obtain ⟨_, _, -, -, h⟩ := mem_plate hlb; rw [hh] at h; cases h

/-- A row of a tile of the output names the tile. -/
theorem row_inj {L L' u u' r0 r0' : Nat} (hL : L < q.nblocks) (hL' : L' < q.nblocks) (hu : u < 2) (hu' : u' < 2) (hr : r0 < 128) (hr' : r0' < 128) (h : q.row0 L + 128 * u + r0 = q.row0 L' + 128 * u' + r0') : q.tileX L = q.tileX L' ∧ u = u' ∧ r0 = r0' := by
  have h1 := tileX_lt W.set hL; have h2 := tileX_lt W.set hL'
  unfold Call.row0 at h; omega

/-- Two reads of the same bytes from the same writes return the same number. -/
theorem read_same {e1 e2 : E} {fp : Fp} (h1 : H.Reads e1) (h2 : H.Reads e2) (hf1 : H.fp e1 = fp) (hf2 : H.fp e2 = fp) (hb : ∀ l ∈ fp, ∃ p, l = sm c p) (hs : ∀ l ∈ fp, ∀ w1 w2, H.rf w1 l e1 → H.rf w2 l e2 → w1 = w2 ∧ ∃ n, H.wv w1 = .num n) : ∃ n, H.rv e1 = .num n ∧ H.rv e2 = .num n := by
  have hsp : ∀ l ∈ fp, (H.space l).bits = 8 := fun l hl => by obtain ⟨p, rfl⟩ := hb l hl; rw [(W.home_sm c p).1]; rfl
  have num {e' : E} (h' : H.Reads e') (hf' : H.fp e' = fp) (hs' : ∀ l ∈ fp, ∀ w, H.rf w l e' → ∃ n, H.wv w = .num n) : ∃ n, H.rv e' = .num n ∧ n < 256 ^ fp.length := by
    obtain ⟨n, hn⟩ := (W.ha.wf.rv_wf e' h').number fun w l hw => by
      have hl : l ∈ fp := by rw [← hf']; exact (W.ha.wf.rf_wf _ _ _ hw).2.2.2
      obtain ⟨n, hn⟩ := hs' l hl w hw; rw [hn]; rfl
    refine ⟨n, hn, ?_⟩
    have := W.ha.rv_num_lt h' hn
    rw [hf', show (fp.map fun l => (H.space l).bits) = fp.map fun _ => 8 from List.map_congr_left hsp] at this
    simp at this
    rwa [show 256 = 2 ^ 8 by rfl, ← Nat.pow_mul, Nat.mul_comm]
  have src {l : Loc} {e' : E} (h' : H.Reads e') (hf' : H.fp e' = fp) (hl : l ∈ fp) : ∃ w, H.rf w l e' := W.ha.wf.rf_total e' l h' (by rw [Exec.In, hf']; exact hl)
  obtain ⟨n1, r1, b1⟩ := num h1 hf1 fun l hl w hw => by obtain ⟨w2, h⟩ := src h2 hf2 hl; exact (hs l hl w w2 hw h).2
  obtain ⟨n2, r2, b2⟩ := num h2 hf2 fun l hl w hw => by obtain ⟨w2, h⟩ := src h1 hf1 hl; obtain ⟨rfl, h⟩ := hs l hl w2 w h hw; exact h
  obtain ⟨x, hx, hxy⟩ := load_num W.ha h1 hf1 n2 (fun w l i hw hi => by
    have hl := List.mem_of_getElem? hi
    obtain ⟨w2, h⟩ := src h2 hf2 hl
    obtain ⟨rfl, n, hn⟩ := hs l hl w w2 hw h
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (W.ha.wf.rf_wf _ _ _ h).2.2.1
    refine ⟨j, n, hn, hj, ?_⟩
    rcases W.ha.wf.rv_wf e2 h2 with ⟨ho, -⟩ | ⟨-, hp⟩
    · rw [r2] at ho; cases ho
    · have := (hp w l h).2 i j (n / 256 ^ j % 256) (by rw [hf2]; exact hi) hj (by rw [hsp l hl, hn, part_eight])
      rw [hsp l hl, r2, part_eight] at this
      exact (Option.some.inj this).symm) hsp
  rw [r1] at hx; cases hx
  rw [Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at hxy
  subst hxy; exact ⟨n1, r1, r2⟩

/-- What a copy to the output writes was read in the staging, behind the laying out of the tile. -/
theorem sent_from {b' : Access Loc E .unit} {g : Fp} {t0 u v col row h b0 : Nat} (hc : t.1.val = c) (hw : wp t = 13) (ht : t0 < (wld runs t).T) (hu : u < 2) (hv : v < 2) (hp : x.place = (t0 + 1, 0, 4 * u + 1 + v)) (hx : x.act = .store (outAt_ u + 16384 * v) col row h b0) (K : Work k q runs P ts F' H t x i 1 .bulkGroup ⟨g, .copy 0⟩ b' i0 e) :
    ∃ (e1 : E) (s : Fp), Laid k q t.1 (outAt_ u + 16384 * v) col row h b0 s g ∧ H.ev e = .unit i0 ⟨g, .copy e1⟩ ∧ H.Reads e1 ∧ H.fp e1 = s ∧ ∀ p, sm c p ∈ s → OutT k q runs P ts F' H c u p (2 * t0 + 1) e1 := by
  have hA := K.acc; rw [hx] at hA
  cases hA with
  | @storeW _ _ _ _ _ s _ hm =>
  obtain ⟨e1, b1', b1, hop, hev1, hA1, hf1, hr1⟩ := K.copy _ rfl
  have hev : H.ev e = .unit i0 ⟨g, .copy e1⟩ := by
    have h1 := K.ev; have h2 := K.fp
    obtain ⟨fp', op'⟩ := b'; simp only at h2 hop; subst h2; subst hop; exact h1
  rw [hx] at hA1
  cases hA1 with
  | @storeR _ _ _ _ _ s1 g1 v1 hm1 =>
  have hs1 : s1 = s := hm1.fixed.1.trans hm.fixed.1.symm
  subst hs1
  have hop1 := hr1 _ _ _ rfl
  refine ⟨e1, s1, hm, hev, by simp [Exec.Reads, acc?, hev1, hop1, Op.reads], by simp only [Exec.fp, hev1]; exact hf1, fun p hp' => ?_⟩
  rcases W.evu hev1 with ⟨t2, x2, i2, j2, op2, b3, K1⟩ | ⟨h, -⟩
  swap; · obtain ⟨_, _, _, h⟩ := h (sm c p) (by rw [hf1]; exact hp'); rw [sm_eq] at h; cases h
  have h6 := K1.issue.ev.symm.trans K.issue.ev
  injection h6 with h7 h8 _ h10; subst h7; injection h8 with _ h9; subst h9; injection h10 with h10; subst h10
  obtain rfl := W.came_uniq K1.issue.seen.choose_spec.came K.issue.seen.choose_spec.came
  have hA2 := K1.acc; rw [hx] at hA2
  have hK1 := K1
  cases hA2 with
  | storeW hm2 => obtain ⟨e9, _, _, h9, -⟩ := K1.copy _ rfl; rw [hop1] at h9; cases h9
  | @storeR _ _ _ _ _ s9 _ _ hm2 =>
    exact .take ⟨_, _, _, _, _, hx⟩ hc hw (by rw [← wd_c hc]; exact ht) hv hp (by have h := K1.fp; rw [hf1] at h; have h' : s1 = s9 := h; rw [← h']; exact hp') K1

/-- **The lanes that store a tile's piece store one value.** -/
theorem tiled_same (ha : Tiled k q runs P ts F' H l a) (hb : Tiled k q runs P ts F' H l b) : H.SameWrite a b := by
  cases ha with
  | @mk t x i b1 i0 g t0 u v L r0 e0 y0 hw ht hu hv hp hL hx K hr hl =>
  cases hb with
  | @mk t' x' i' b2 i0' g' t1 u' v' L' r0' e0' y0' hw' ht' hu' hv' hp' hL' hx' K' hr' hl' =>
  have hbL : L < q.nblocks := hL ▸ W.blk K.issue.seen.choose_spec.rec_ ht
  have hbL' : L' < q.nblocks := hL' ▸ W.blk K'.issue.seen.choose_spec.rec_ ht'
  obtain ⟨-, a1, a2, a3, a4⟩ := hl
  obtain ⟨-, c1, c2, c3, c4⟩ := hl'
  have h1 := KLaunch.allocLoc_inj a4 c4
  unfold outB at h1
  obtain ⟨h2, rfl⟩ : ((q.tileB L * q.queries + (q.row0 L + 128 * u + r0)) * q.heads + q.tileH L) * q.dimV + (64 * v + e0) = ((q.tileB L' * q.queries + (q.row0 L' + 128 * u' + r0')) * q.heads + q.tileH L') * q.dimV + (64 * v' + e0') ∧ y0 = y0' := by omega
  obtain ⟨h3, h4⟩ := nest_inj a2 c2 h2
  obtain ⟨h5, h6⟩ := nest_inj (tileH_lt W.set) (tileH_lt W.set) h3
  obtain ⟨h7, h8⟩ := nest_inj a1 c1 h5
  obtain ⟨h9, rfl, rfl⟩ := W.row_inj hbL hbL' hu hu' hr.1 hr'.1 h8
  obtain rfl : v = v' := by omega
  obtain rfl := tile_inj W.set hbL hbL' h9 h6 h7
  obtain ⟨hcc, rfl⟩ := block_one W.set W.V.sched (W.ran K.issue) (W.ran K'.issue) ht ht' (hL.symm.trans hL')
  obtain ⟨e1, s, hm, hev, hr1, hf1, hT⟩ := W.sent_from (c := t.1.val) rfl hw ht hu hv hp hx K
  obtain ⟨e2, s', hm', hev', hr2, hf2, hT'⟩ := W.sent_from (c := t.1.val) (congrArg Fin.val hcc.symm) hw' ht' hu hv hp' hx' K'
  have hss : s = s' := by rw [hm.fixed.1, hm'.fixed.1, hcc]
  have hgg : g = g' := List.map_injective_iff.2 (Option.some_injective _) (hm.fixed.2.trans hm'.fixed.2.symm)
  subst hss; subst hgg
  have hsm : ∀ l ∈ s, ∃ p, l = sm t.1.val p := fun l hl => by obtain ⟨p, h, -⟩ := mem_by.1 (hm.source l hl); exact ⟨p, h⟩
  obtain ⟨n, hn1, hn2⟩ := W.read_same (c := t.1.val) hr1 hr2 hf1 hf2 hsm fun l hl w1 w2 h1 h2 => by
    obtain ⟨p, rfl, hp1, hp2⟩ := mem_by.1 (hm.source l hl)
    have S := W.out_turns (c := t.1.val) hu (p := p) (by omega)
    have t1 := S.reads W.ha (hT p hl) (by omega) h1
    have t2 := S.reads W.ha (hT' p hl) (by omega) h2
    refine ⟨?_, S.num t1 (W.ha.wf.rf_wf _ _ _ h1).1⟩
    refine (S.same t1 t2 (by omega)).resolve_right fun ⟨i9, h9, _⟩ => ?_
    generalize hk : 2 * t0 = κ at t1
    cases t1 with
    | put _ _ _ _ _ _ _ _ D => simp [issueOf, D.ev] at h9
    | take => omega
  exact ⟨⟨by simp [Exec.Writes, acc?, hev, Op.writes], by simp [Exec.Reads, acc?, hev, Op.reads]⟩, ⟨by simp [Exec.Writes, acc?, hev', Op.writes], by simp [Exec.Reads, acc?, hev', Op.reads]⟩, by simp [Exec.fp, hev, hev'], by simp [Exec.wv, acc?, hev, hev', hn1, hn2], by simp [Exec.wv, acc?, hev, hn1]⟩

/-- A word of the log-sum-exp is one lane's. -/
theorem logged_same (ha : Logged k q runs P ts F' H l a) (hb : Logged k q runs P ts F' H l b) : a = b := by
  cases ha with
  | @mk t x i g t0 u L j0 v hw ht hu hp hL hr hx D hj hl =>
  cases hb with
  | @mk t' x' i' g' t1 u' L' j0' v' hw' ht' hu' hp' hL' hr' hx' D' hj' hl' =>
  have hbL : L < q.nblocks := hL ▸ W.blk D.seen.choose_spec.rec_ ht
  have hbL' : L' < q.nblocks := hL' ▸ W.blk D'.seen.choose_spec.rec_ ht'
  have h1 := KLaunch.allocLoc_inj hl.2 hl'.2
  have h2 : (q.tileB L * q.heads + q.tileH L) * q.queries + (q.row0 L + rowOf (wp t) (ln t) + 128 * u) = (q.tileB L' * q.heads + q.tileH L') * q.queries + (q.row0 L' + rowOf (wp t') (ln t') + 128 * u') := by omega
  obtain ⟨h3, h4⟩ := nest_inj hr hr' h2
  obtain ⟨h5, h6⟩ := nest_inj (tileH_lt W.set) (tileH_lt W.set) h3
  have l1 := lane_lt t; have l2 := lane_lt t'
  obtain ⟨h7, rfl, h8⟩ := W.row_inj hbL hbL' hu hu' (r0 := rowOf (wp t) (ln t)) (r0' := rowOf (wp t') (ln t')) (by unfold rowOf; omega) (by unfold rowOf; omega) (by omega)
  obtain rfl := tile_inj W.set hbL hbL' h7 h6 h5
  obtain ⟨hcc, rfl⟩ := block_one W.set W.V.sched (W.ran D) (W.ran D') ht ht' (hL.symm.trans hL')
  obtain rfl := thr_eq (congrArg Fin.val hcc) rfl (by unfold rowOf at h8; omega) (by unfold rowOf at h8; omega)
  exact W.same_ev D D' (hp.trans hp'.symm) fun r h => by unfold Is at h; rw [hx] at h; cases h; exact ⟨_, rfl⟩

theorem tiled_rng (h : Tiled k q runs P ts F' H l e) : ∃ a, k.allocLoc 1 a = some l ∧ q.out ≤ a ∧ a < q.out + q.outSize := by
  cases h with
  | @mk t x i b1 i0 g t0 u v L r0 e0 y0 hw ht hu hv hp hL hx K hr hl =>
  have hbL : L < q.nblocks := hL ▸ W.blk K.issue.seen.choose_spec.rec_ ht
  obtain ⟨-, a1, a2, a3, a4⟩ := hl
  refine ⟨_, a4, by unfold outB; omega, ?_⟩
  have h8 := nest (nest (nest (tileB_lt W.set hbL) a1) (tileH_lt (L := L) W.set)) a2
  unfold outB Call.outSize
  calc _ < q.out + 2 * (q.batches * q.queries * q.heads * q.dimV) := by omega
    _ = _ := by ring
theorem logged_rng (h : Logged k q runs P ts F' H l e) : ∃ a, k.allocLoc 1 a = some l ∧ q.lse ≤ a ∧ a < q.lse + q.lseSize := by
  cases h with
  | @mk t x i g t0 u L j0 v hw ht hu hp hL hr hx D hj hl =>
  have hbL : L < q.nblocks := hL ▸ W.blk D.seen.choose_spec.rec_ ht
  refine ⟨_, hl.2, by omega, ?_⟩
  have h2 := nest (nest (tileB_lt W.set hbL) (tileH_lt (L := L) W.set)) hr
  unfold Call.lseSize
  calc _ < q.lse + 4 * (q.batches * q.heads * q.queries) := by omega
    _ = _ := by ring
/-- The output and the log-sum-exp lie apart. -/
theorem no_both (h : Tiled k q runs P ts F' H l a) (h' : Logged k q runs P ts F' H l b) : False := by
  obtain ⟨m, h1, h2⟩ := W.tiled_rng h
  obtain ⟨n, h3, h4⟩ := W.logged_rng h'
  obtain rfl := KLaunch.allocLoc_inj h1 h3
  have := W.set.host.outputs.2.2.2.1
  unfold Apart at this; omega
end Play

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {e : E} {l : Loc}
include W

/-- What touches a place that is no meeting's is an access. -/
theorem touches (hi : ¬H.IsInit e) (hl : H.In e l) (h : ∀ c w μ m, l ≠ .meet c w μ m) : H.IsMemOp e := by
  suffices ∃ op, op ∈ H.acc? e by obtain ⟨op, h⟩ := this; exact (Exec.acc_mem h).2
  cases he : H.ev e with
  | init l v => exact (hi ⟨_, _, he⟩).elim
  | unit => simp [acc?, he]
  | own t rr j y =>
    cases y with
    | acc => simp [acc?, he]
    | meet l' o ins =>
      exfalso
      obtain ⟨i, r, rfl, hr, j', hj⟩ := W.V.of_own he
      obtain ⟨μ, m, -, -, h'⟩ := (Warp.later_meets (W.V.later t).choose_spec).2 l' o ins (Warp.meetIn_of_ownAt (rs := runs) (t := t) (i := i) (k := j) (j := j') (by simp [ownAt, hr, hj]))
      simp only [Exec.In, Exec.fp, he, Ev.fp, List.mem_singleton] at hl
      exact h _ _ _ _ (hl.trans h')
    | _ => simp [Exec.In, Exec.fp, he, Ev.fp] at hl

/-- What touches a byte that is no allocation's nor a block's reads a parameter. -/
theorem par_at (hi : ¬H.IsInit e) (hl : H.In e l) {n : String} {j : Nat} (hh : l = .byte n none j) : H.Data e ∧ Fixed l := by
  have hm := W.touches hi hl (by rw [hh]; exact nofun)
  cases hev : H.ev e with
  | init l v => exact (hi ⟨_, _, hev⟩).elim
  | own t rr j y =>
    obtain ⟨b, rfl⟩ : ∃ b, y = .acc b := by cases y <;> simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hm ⊢
    have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
    rcases W.evo hev with ⟨x, i, rfl, D, hA⟩ | ⟨⟨v, hv⟩, -, h⟩ | h | h
    · exfalso
      have nb {c' o' n' : Nat} (h : l ∈ by_ c' o' n') : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [hh, sm_eq] at h; cases h
      generalize x.act = a at hA
      cases hA with
      | meetA | meetW | barA | barW | wg | room | relinq | free => rw [hh] at hl'; simp at hl'
      | grant | freeCells => obtain ⟨_, _, h⟩ := mem_cells hl'; rw [hh] at h; cases h
      | stl hg =>
        obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hl'
        obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte (hg.2 j' _ hj'); rw [hh] at h; cases h
      | _ => exact nb hl'
    · obtain ⟨fp, op⟩ := b; simp only at hv; subst hv; exact ⟨.read hev, h l hl'⟩
    · rw [h] at hl'; cases hl'
    · obtain ⟨_, _, _, h⟩ := h l hl'; rw [hh] at h; cases h
  | unit i0 b' =>
    exfalso
    have hl' : l ∈ b'.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    have nb {c' o' n' : Nat} (h : l ∈ by_ c' o' n') : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [hh, sm_eq] at h; cases h
    have nh {a : Nat} (h : k.allocLoc 1 a = some l) : False := by obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte h; rw [hh] at h; cases h
    have np {c a : Nat} (h : l ∈ plate c a) : False := by obtain ⟨_, _, -, -, h⟩ := mem_plate h; rw [hh] at h; cases h
    rcases W.evu hev with ⟨t, x, i, j, op, b, hK⟩ | ⟨h, -⟩
    swap; · obtain ⟨_, _, _, h⟩ := h l hl'; rw [hh] at h; cases h
    have hlb : l ∈ b.fp := hK.fp ▸ hl'
    have hA := hK.acc
    generalize x.act = a at hA
    cases hA with
    | loadR hm => obtain ⟨_, _, _, -, -, -, -, h⟩ := hm.source l hlb; exact nh h
    | storeW hm => obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := (hm.place l).1 hlb; exact nh h
    | storeR hm => exact nb (hm.source l hlb)
    | loadW hm => exact nb ((hm.whole l).1 (.inl hlb))
    | loadZ hm => exact nb ((hm.whole l).1 (.inr hlb))
    | tcld | tcst => have := List.mem_singleton.1 hlb; rw [hh] at this; cases this
    | loadS | commit | askW | askS => exact nb hlb
    | scores hU ha =>
      rcases hU.cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨-, _, rfl⟩ | ⟨_, rfl⟩ <;> first
        | exact np hlb
        | (unfold rowsOf at hlb; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hlb
           obtain ⟨r, -, e, -, y, -, h⟩ := hlb; rw [hh, sm_eq] at h; cases h)
    | sums hU ha =>
      rcases hU.cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨-, _, rfl⟩ | ⟨_, rfl⟩ <;> first
        | exact np hlb
        | (unfold colsOf at hlb; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hlb
           obtain ⟨r, -, e, -, y, -, h⟩ := hlb; rw [hh, sm_eq] at h; cases h)
        | (unfold probOf at hlb; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hlb
           obtain ⟨r, -, e, -, h⟩ := hlb; rw [hh] at h; cases h)

/-- **A parameter's byte is used well.** -/
theorem kept_par (hX : (k.prog d).Executes runs H) (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hl : H.In e l) {n : String} {j : Nat} (hh : l = .byte n none j) : H.Protected l ((k.prog d).Complete runs) := by
  have par {e : E} (hi : ¬H.IsInit e) (hl : H.In e l) := W.par_at hi hl hh
  have hF := (par hi hl).2
  have hin : ∃ n, k.init d l = .num n := by
    obtain ⟨v, hv, j, hj, rfl⟩ := hF
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hv
    exact ⟨_, KLaunch.init_arg W.set.admits (W.set.dec.names.sublist (List.filter_sublist.map _)) (i := i) (by rw [W.set.params]; exact hi) j⟩
  exact hX.read_only W.ha hin (by rw [(W.space_ _).1, View.fixed_space W.set hF]; simp) fun hi hl => ⟨(par hi hl).1, fun hw => W.V.fixed hw hi hl hF⟩

/-- **A byte of global memory is used well.** -/
theorem kept_heap (hX : (k.prog d).Executes runs H) {n o : Nat} (hh : l = .heap n o) : H.Protected l ((k.prog d).Complete runs) := by
  have hsp : ¬(H.space l = .shared ∨ H.space l = .tmem) ∧ H.space l ≠ .local := by rw [(W.space_ _).1, hh]; simp [Vars.spaceOf]
  have some_ {e : E} (hi : ¬H.IsInit e) (hl : H.In e l) (hin : InByte k q l) : H.Data e ∧ ¬H.Writes e := by
    rcases W.heap_at hi (W.touches hi hl (by rw [hh]; exact nofun)) hl hh with ⟨-, h⟩ | ⟨-, -, h | h⟩
    · exact h
    · obtain ⟨a, h1, h2⟩ := W.tiled_rng h; exact (in_out W.set hin ⟨a, h1, .inl h2⟩).elim
    · obtain ⟨a, h1, h2⟩ := W.logged_rng h; exact (in_out W.set hin ⟨a, h1, .inr h2⟩).elim
  by_cases hin : InByte k q l
  · exact hX.read_only W.ha (in_num W.set hin) hsp.1 fun hi hl => some_ hi hl hin
  · have at_ {e : E} (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hl : H.In e l) := (W.heap_at hi hm hl hh).resolve_left fun h => hin h.1
    have num {a : E} (h : Tiled k q runs P ts F' H l a ∨ Logged k q runs P ts F' H l a) : ∃ n, H.wv a = .num n := by
      rcases h with h | h
      · have := (W.tiled_same h h).2.2.2.2
        revert this; cases H.wv a <;> simp
      · cases h with | mk _ _ _ _ _ _ _ D => exact ⟨_, by simp [Exec.wv, D.ev, Exec.acc?]; rfl⟩
    refine ⟨fun {a b} hne hw hm hi hi' hl hl' hu => ?_, fun {r w} hr hi _ hl _ _ => ((at_ hi (.inl hr) hl).2.1 hr).elim, fun _ {e} hi hm hl op hop => (at_ hi hm hl).1.2.2 op hop fun hr => ((at_ hi hm hl).2.1 hr).elim, fun {a b} hco _ hobj _ _ hl _ => ?_, fun _ _ _ _ _ _ => hsp.2, fun _ {e} hr => (hsp.1 hr.2.2.1).elim, fun _ _ {a} hw hi hl _ => ?_⟩
    · have h1 := (at_ hi (.inr hw) hl).2.2; have h2 := (at_ hi' hm hl').2.2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact .inr (.inr (.inr (W.tiled_same h1 h2)))
      · exact (W.no_both h1 h2).elim
      · exact (W.no_both h2 h1).elim
      · exact (hne (W.logged_same h1 h2)).elim
    · by_cases hia : H.IsInit a
      · rw [W.init_val hia hl, hh] at hobj
        simp only [KLaunch.init, Loc.init] at hobj; split at hobj <;> cases hobj
      · obtain ⟨n, hn⟩ := num (at_ hia (.inr (W.ha.wf.co_wf _ _ hco).1) hl).2.2
        rw [hn] at hobj; cases hobj
    · obtain ⟨n, hn⟩ := num (at_ hi (.inr hw) hl).2.2; rw [hn]; rfl
end Play
end Lachesis.FA4Causal
