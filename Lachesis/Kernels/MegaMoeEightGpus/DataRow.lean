import Kernels.MegaMoeEightGpus.DataTurn
import Kernels.MegaMoeEightGpus.DataRead
import Kernels.MegaMoeEightGpus.OwnRow2

/-! # The row itself: from its rank's buffer through the warp's place into the ring -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Num

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j q x c : Nat}

/-- The bytes of a warp's place in order. -/
def smRun (k : Job) (c o n : Nat) : List Loc := (List.range n).map fun z => sm k c (o + z)
theorem smRun_get {k : Job} {c o n z : Nat} (h : z < n) : (smRun k c o n)[z]? = some (sm k c (o + z)) := by simp [smRun, h]

/-- Places from an address of the own shared memory on, one by one. -/
theorem run_sm_eq (W : World k C) {t : Thread k} {sw : Win} (hw : sw = .sp .shared ∨ sw = .cluster) {x z : Nat} (hx : x + z ≤ smBytes) {ls : List Loc} (h : (List.range z).mapM (fun j => (env k t).locate sw 1 (adr t.1 x + j)) = some ls) : ls = smRun k t.1 x z := by
  have hsm : smBytes = 229764 := rfl
  obtain ⟨hlen, hget⟩ := Front.mapM_getElem? h
  rw [List.length_range] at hlen
  refine List.ext_getElem? fun j => ?_
  by_cases hj : j < z
  · rw [smRun_get hj]
    have h3 := hget j
    rw [List.getElem?_range hj, Option.bind_some, List.getElem?_eq_getElem (by omega : j < ls.length)] at h3
    rw [List.getElem?_eq_getElem (by omega : j < ls.length)]
    congr 1
    rw [adr_add] at h3
    rcases hw with rfl | rfl
    · obtain ⟨o, h1, h2, h4⟩ := W.set.own_inv t h3
      rw [adr_def, adr_def] at h2
      rw [h4, show o = x + j by omega]
    · obtain ⟨c', o, h1, -, h2, h4, h5⟩ := W.set.both_inv t h3
      have : c' = t.1 ∧ o = x + j := by rw [adr_def, adr_def] at h4; unfold ld at h1; omega
      rw [h5, this.1, this.2]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [smRun]; omega)]

/-- **A copy into a warp's place, byte by byte**: from the row that the turn is for. -/
theorem copied_in (TN : ToldAll W) (hpc : W.pc t i = 680) {e0 : W.E} {y : Ev Loc} (he : W.H.ev e0 = .own t (t, i) j y) (T : Turns W t i q x c) :
    ∃ (r w : W.E) (u0 : Val), W.H.ev r = .unit e0 ⟨bufRun k q (At.token + 7168 * x) 7168, .read .weak (.feed .src) u0⟩ ∧ W.H.ev w = .unit e0 ⟨smRun k t.1 (rowAt (wp t)) 7168, .copy r⟩ ∧ ∀ {e : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit e0 b → e = r ∨ e = w ∨ ∃ l z u, b = .signal l z u := by
  have hi := ev_lt he
  have hp := past_of he
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨hl, h1, h2, h3⟩ := line680
  have hw := pull_warp hi hp (by omega)
  have hsm : smBytes = 229764 := rfl
  have hs : At.size = 3699186432 ∧ At.token = 165449472 := ⟨rfl, rfl⟩
  have hx := T.row
  have v1 : (W.st t i).val (env k t) (.disp 517 64 0) = some (C.buffer k.r q + (At.token + 7168 * x)) := by
    obtain ⟨s1, -⟩ := turn_srcs
    unfold srcIs at s1
    rw [hl] at s1
    obtain ⟨tm, a1, a2⟩ := (Option.any_eq_true _ _).1 s1
    rw [rd_ok N0.win N0.lt32 N0.on.2 (show rd (bankAt (W.st t i).pc) _ = some tm by rw [show (W.st t i).pc = 680 from hpc]; exact a1), ← strip_eval, sameT_eq a2, (turn_from hi.le hp (by omega) T).1]
  have v2 := val hi hp hpc (by omega) _ _ h3 (fun _ => rfl)
  have v3 := val hi hp hpc (by omega) _ _ h1 (fun _ => rfl)
  have v4 := val hi hp hpc (by omega) _ _ h2 (fun _ => rfl)
  have hmb := mb_own' W t (o := rowMb (wp t)) (by unfold rowMb; omega) (by unfold rowMb; omega)
  obtain ⟨z, hz⟩ : ∃ z, z = 7168 := ⟨_, rfl⟩
  rw [← hz] at v2
  obtain ⟨ls, ld, u0, u1, a4, a5, a7⟩ := N0.rec_bytes_mb ((congrArg line hpc).trans hl) (valid_ev TN he) v2 (by omega) v3 v1 v4 hmb
  rw [sa_adr] at a5
  obtain rfl := run_buf W T.low (by omega) a4
  obtain rfl := run_sm_eq W (.inr rfl) (x := rowAt (wp t)) (z := z) (by unfold rowAt; omega) a5
  obtain ⟨-, -, -, ⟨r, w, b', b3, b4, rfl, b5⟩, -⟩ := bytes_events ((List.getElem?_eq_getElem hi).trans (congrArg some a7)) (m := mb k t.1 (rowMb (wp t))) (u1 := u1) (fun a ha => by cases ha; rfl) he
  subst hz
  exact ⟨r, w, u0, b3, b4, fun h => (b5 h).imp id (Or.imp id fun h => ⟨_, _, _, h.2⟩)⟩

/-- **A copy out of a warp's place, byte by byte**: to the turn's place in the ring. -/
theorem copied_out (TN : ToldAll W) (hpc : W.pc t i = 757) {e0 : W.E} {y : Ev Loc} (he : W.H.ev e0 = .own t (t, i) j y) :
    ∃ (r w : W.E) (u0 : Val), W.H.ev r = .unit e0 ⟨smRun k t.1 (rowAt (wp t)) 7168, .read .weak (.feed .src) u0⟩ ∧ W.H.ev w = .unit e0 ⟨bufRun k k.r (391748352 + 7168 * (W.place t i % 122880)) 7168, .copy r⟩ ∧ ∀ {e : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit e0 b → e = r ∨ e = w := by
  have hi := ev_lt he
  have hp := past_of he
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨hl, h1, h2⟩ := line757
  have hw := pull_warp hi hp (by omega)
  have hsm : smBytes = 229764 := rfl
  have hs' : At.size = 3699186432 := rfl
  have v1 := to_at hi hp hpc
  have v2 := val hi hp hpc (by omega) _ _ h2 (fun _ => rfl)
  have v3 := val hi hp hpc (by omega) _ _ h1 (fun _ => rfl)
  obtain ⟨z, hz⟩ : ∃ z, z = 7168 := ⟨_, rfl⟩
  rw [← hz] at v2
  obtain ⟨ls, ld, u0, a4, a5, a7⟩ := N0.rec_bytes_grp ((congrArg line hpc).trans hl) (valid_ev TN he) v2 (by omega) v1 v3
  rw [sa_adr] at a4
  have hm := Nat.mod_lt (W.place t i) (show 0 < 122880 by decide)
  obtain rfl := run_buf W W.set.gpu (by omega) a5
  obtain rfl := run_sm_eq W (.inl rfl) (x := rowAt (wp t)) (z := z) (by unfold rowAt; omega) a4
  obtain ⟨-, -, -, ⟨r, w, b', b3, b4, rfl, b5⟩, -⟩ := bytes_events ((List.getElem?_eq_getElem hi).trans (congrArg some a7)) (m := []) (z := 0) (u1 := u0) (fun a ha => by cases ha) he
  subst hz
  exact ⟨r, w, u0, b3, b4, fun h => (b5 h).imp id fun h => h.elim id fun h => absurd h.1 (by simp)⟩

theorem bufRun_fp (h : Setup k C) {q o n : Nat} (hq : q < 8) : (bufRun k q o n).map k.byte = (List.range n).map fun z => bufOf q (o + z) := by
  unfold bufRun
  rw [List.map_map]
  refine List.map_congr_left fun z _ => ?_
  show k.byte (k.own (.heap q (o + z))) = _
  rw [Job.byte_heap, h.host.memories q (by omega), ite_eq_left hq]; rfl
theorem smRun_fp {c o n : Nat} : (smRun k c o n).map k.byte = smRun k c o n := map_lone fun l hl => by
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hl
  infer_instance
theorem run_index {f : Nat → Loc} (hf : ∀ a b, f a = f b → a = b) {n i z : Nat} (h : ((List.range n).map f)[i]? = some (f z)) : i = z ∧ z < n := by
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨y, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h1
  rw [List.getElem_range] at h4
  rw [List.length_range] at h3
  have := hf _ _ h2; omega

/-- **What a copy out of a warp's place reads was copied in in the same turn** (MegaMoe's `out_from`): the places are used turn after turn. -/
def RowFrom (W : World k C) : Prop := ∀ {t : Thread k} {i : Nat} {e0 r w2 : W.E} {y : Ev Loc} {u0 : Val} {z : Nat}, W.pc t i = 757 → W.H.ev e0 = .own t (t, i) 0 y → W.H.ev r = .unit e0 ⟨smRun k t.1 (rowAt (wp t)) 7168, .read .weak (.feed .src) u0⟩ → z < 7168 → W.H.rf w2 (sm k t.1 (rowAt (wp t) + z)) r →
  ∃ (v : Thread k) (iv : Nat) (e1 : W.E) (y1 : Ev Loc) (l1 : List Loc) (r1 : W.E), Mate v t ∧ W.pc v iv = 680 ∧ trn W v iv = trn W t i ∧ W.H.ev e1 = .own v (v, iv) 0 y1 ∧ W.H.ev w2 = .unit e1 ⟨l1, .copy r1⟩
/-- **All lanes of a warp fetch one row in a turn.** -/
def RowOne (W : World k C) : Prop := ∀ {t u : Thread k} {i j q x c : Nat}, i < (W.runs t).length → j < (W.runs u).length → W.Past t i → W.Past u j → 643 ≤ W.pc t i ∧ W.pc t i < 777 → 643 ≤ W.pc u j ∧ W.pc u j < 777 → Mate t u → trn W t i = trn W u j → Turns W t i q x c → Turns W u j q x c

/-- **A row that a turn copies into the ring is the row that the turn is for**, byte by byte as its rank's writer had it from the host. -/
theorem row_value (F : Finished W) (TN : ToldAll W) (R1 : RowFrom W) (R2 : RowOne W) (hpc : W.pc t i = 757) {e0 w : W.E} {y : Ev Loc} (he : W.H.ev e0 = .own t (t, i) 0 y) (T : Turns W t i q x c) {fp : List Loc} {r0 : W.E} (hw : W.H.ev w = .unit e0 ⟨fp, .copy r0⟩) {z : Nat} (hz : z < 7168) :
    LeavesAt W.X w (buf k (391748352 + 7168 * (W.place t i % 122880) + z)) (given k.S (MegaMoeEightGpus.source k.j q) (7168 * x + z)) := by
  obtain ⟨r, w', u0, a1, a2, a3⟩ := copied_out TN hpc he
  have hi := ev_lt he
  have hp := past_of he
  have hww : w = w' := by
    rcases a3 hw with rfl | rfl
    · rw [a1] at hw; cases hw
    · rfl
  subst hww
  have fw : W.H.fp w = (List.range 7168).map fun z => buf k (391748352 + 7168 * (W.place t i % 122880) + z) := by rw [World.fp_unit a2, bufRun_fp W.set W.set.gpu]
  have fr : W.H.fp r = smRun k t.1 (rowAt (wp t)) 7168 := by rw [World.fp_unit a1, smRun_fp]
  have hr : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, a1, Op.reads]
  have hv : W.H.wv w = W.H.rv r := copy_part a2
  -- what stands at each byte of the warp's place
  have each : ∀ z < 7168, ∀ w2, W.H.rf w2 (sm k t.1 (rowAt (wp t) + z)) r → LeavesAt W.X w2 (sm k t.1 (rowAt (wp t) + z)) (given k.S (MegaMoeEightGpus.source k.j q) (7168 * x + z)) := fun z hz w2 hrf => by
    obtain ⟨v, iv, e1, y1, l1, r1, b1, b2, b3, b4, b5⟩ := R1 hpc he a1 hz hrf
    have hiv := ev_lt b4
    have Tv : Turns W v iv q x c := R2 hi hiv hp (past_of b4) (by omega) (by omega) ⟨b1.1.symm, b1.2.symm⟩ b3.symm T
    obtain ⟨r', w', u1, c1, c2, c3⟩ := copied_in TN b2 b4 Tv
    have : w2 = w' := by
      rcases c3 b5 with rfl | rfl | ⟨_, _, _, h⟩
      · rw [c1] at b5; cases b5
      · rfl
      · cases h
    subst this
    have hct : v.1 = t.1 := b1.1
    have hwt : wp v = wp t := b1.2
    rw [hct, hwt] at c2
    have f1 : W.H.fp r' = (List.range 7168).map fun z => bufOf q (At.token + 7168 * x + z) := by rw [World.fp_unit c1, bufRun_fp W.set T.low]
    have f2 : W.H.fp w2 = smRun k t.1 (rowAt (wp t)) 7168 := by rw [World.fp_unit c2, smRun_fp]
    have r1' : W.H.Reads r' := by simp [Exec.Reads, Exec.acc?, c1, Op.reads]
    have hx := T.row
    have hs : At.sharedInner = 325393152 ∧ At.token = 165449472 := ⟨rfl, rfl⟩
    have me : W.Mine r' := ⟨v, by simp [Exec.thOf, c1, b4]⟩
    have K := W.copied F.uses F.lone F.fenced F.rooms me r1' T.low
    -- each byte of the source's reading
    have src : ∀ z' < 7168, ∀ s, W.H.rf s (bufOf q (At.token + 7168 * x + z')) r' → LeavesAt W.X s (bufOf q (At.token + 7168 * x + z')) (given k.S (MegaMoeEightGpus.source k.j q) (7168 * x + z')) := fun z' hz' s hs' => by
      obtain ⟨s', v', -, d1, d2, d3⟩ := K (7168 * x + z') (by have := (W.ha.wf.rf_wf _ _ _ hs').2.2.2; rwa [Nat.add_assoc] at this) (by omega)
      have e : (bufOf q (At.token + 7168 * x + z') : Loc) = (none, .heap q (At.token + (7168 * x + z'))) := by unfold bufOf; rw [Nat.add_assoc]
      rw [e] at hs' ⊢
      obtain rfl := d3 s hs'
      have : given k.S (MegaMoeEightGpus.source k.j q) (7168 * x + z') = v' := by unfold given; rw [d1]; rfl
      rw [this]; exact d2
    have num : ∃ n, W.H.rv r' = .num n := read_num r1' fun w3 l h => by
      have := (W.ha.wf.rf_wf _ _ _ h).2.2.2
      unfold Exec.In at this; rw [f1] at this
      obtain ⟨z', h1, rfl⟩ := List.mem_map.1 this
      exact ⟨_, src z' (List.mem_range.1 h1) _ h⟩
    refine ⟨by simp [Exec.Writes, Exec.acc?, c2, Op.writes], by unfold Exec.In; rw [f2]; exact List.mem_of_getElem? (smRun_get hz), fun p hp => ?_⟩
    rw [f2] at hp
    obtain ⟨rfl, -⟩ := run_index (f := fun z => sm k t.1 (rowAt (wp t) + z)) (fun a b h => by have := (sm_inj h).2; omega) hp
    rw [copy_part c2]
    have hin : W.H.In r' (bufOf q (At.token + 7168 * x + p)) := by unfold Exec.In; rw [f1]; exact List.mem_map.2 ⟨p, List.mem_range.2 hz, rfl⟩
    obtain ⟨s, hs'⟩ := W.ha.wf.rf_total r' _ r1' hin
    exact get_part hs' (src p hz s hs') (by rw [show W.H.space (bufOf q (At.token + 7168 * x + p)) = .global from space_global _]; rfl) num (by rw [f1, List.getElem?_map, List.getElem?_range hz]; rfl)
  have num : ∃ n, W.H.rv r = .num n := read_num hr fun w3 l h => by
    have := (W.ha.wf.rf_wf _ _ _ h).2.2.2
    unfold Exec.In at this; rw [fr] at this
    obtain ⟨z', h1, rfl⟩ := List.mem_map.1 this
    exact ⟨_, each z' (List.mem_range.1 h1) _ h⟩
  refine ⟨by simp [Exec.Writes, Exec.acc?, a2, Op.writes], by unfold Exec.In; rw [fw]; exact List.mem_map.2 ⟨z, List.mem_range.2 hz, rfl⟩, fun p hp => ?_⟩
  rw [fw] at hp
  obtain ⟨rfl, -⟩ := run_index (f := fun z => buf k (391748352 + 7168 * (W.place t i % 122880) + z)) (fun a b h => by unfold buf bufOf at h; injection h with _ h; injection h; omega) hp
  rw [hv]
  have hin : W.H.In r (sm k t.1 (rowAt (wp t) + p)) := by unfold Exec.In; rw [fr]; exact List.mem_of_getElem? (smRun_get hz)
  obtain ⟨w2, hrf⟩ := W.ha.wf.rf_total r _ hr hin
  exact get_part hrf (each p hz w2 hrf) (by rw [(home_sm W t.1 _).2]; rfl) num (by rw [fr]; exact smRun_get hz)
end Lachesis.MegaMoeEightGpus
