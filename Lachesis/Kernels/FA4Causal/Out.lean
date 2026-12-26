import Kernels.FA4Causal.Scale

/-! # The output's staging

The warps that lay out write a tile's bytes, each byte once; behind a proxy fence and `laid` all lanes of warp 13 have them copied out, and behind the copies' reading and another proxy fence `sent` frees them.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

inductive OutT (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c u p : Nat) : Nat → E → Prop
  | put {t x i t0 i' j' e} {v : Nat} (hx : ∃ o, x.act = .stv o) (hc : t.1.val = c) (hw : 8 ≤ wp t ∧ wp t < 12) (ht : t0 < (world runs c).T) (hi : i' < 16) (hj : j' < 4) (hp : x.place = (t0 + 1, (world runs c).n k q c t0, 50 * u + 8 + 3 * (i' / 2) + i' % 2))
      (hin : pieceAt u (rowOf (wp t) (ln t)) i' + 4 * j' ≤ p ∧ p < pieceAt u (rowOf (wp t) (ln t)) i' + 4 * j' + 4) (D : Do k q runs P ts F' H t x i 0 (.acc ⟨by_ c (pieceAt u (rowOf (wp t) (ln t)) i' + 4 * j') 4, .write .weak v⟩) e) : OutT k q runs P ts F' H c u p (2 * t0) e
  | take {t x i op b' i0 s v t0 v' e} (hx : ∃ o col row h b, x.act = .store o col row h b) (hc : t.1.val = c) (hw : wp t = 13) (ht : t0 < (world runs c).T) (hv : v' < 2) (hp : x.place = (t0 + 1, 0, 4 * u + 1 + v')) (hs : sm c p ∈ s) (K : Work k q runs P ts F' H t x i 0 op ⟨s, .read .weak (.feed .src) v⟩ b' i0 e) : OutT k q runs P ts F' H c u p (2 * t0 + 1) e

/-- Two events of one stage and place in it are one. -/
theorem View.once_ (V : View k d q pre runs H) {t : Thread k} {i j : Nat} {y y' : Ev Loc} {e e' : E} (h : H.ev e = .own t (t, i) j y) (h' : H.ev e' = .own t (t, i) j y') {r : Rec} (hr : (runs t)[i]? = some r) (hs : ∀ n n' : Nat, (r.own[j]?).bind (·[n]?) = some y → (r.own[j]?).bind (·[n']?) = some y' → n = n') : e = e' := by
  obtain ⟨name, hi, -, hn, -⟩ := id V.he
  obtain ⟨n, m, h1, h2, h3⟩ := Prog.own_name hn h
  obtain ⟨n', m', h1', h2', h3'⟩ := Prog.own_name hn h'
  cases h1; cases h1'
  simp only [ownAt, hr, Option.bind_some] at h3 h3'
  obtain rfl := hs _ _ h3 h3'
  exact hi (h2.trans h2'.symm)

/-- The piece of a byte. -/
theorem piece_of {u p : Nat} (hp : outAt_ u ≤ p ∧ p < outAt_ u + 32768) : ∃ r i j, r < 128 ∧ i < 16 ∧ j < 4 ∧ pieceAt u r i + 4 * j ≤ p ∧ p < pieceAt u r i + 4 * j + 4 := by
  obtain ⟨o, rfl⟩ : ∃ o, p = outAt_ u + o := ⟨p - outAt_ u, by omega⟩
  have ho : o < 32768 := by omega
  have hx : (o % 128 / 16) ^^^ (o % 16384 / 128 % 8) < 2 ^ 3 := Nat.xor_lt_two_pow (by omega) (by omega)
  refine ⟨o % 16384 / 128, 8 * (o / 16384) + ((o % 128 / 16) ^^^ (o % 16384 / 128 % 8)), o % 16 / 4, by omega, by omega, by omega, ?_⟩
  unfold pieceAt
  rw [show (8 * (o / 16384) + ((o % 128 / 16) ^^^ (o % 16384 / 128 % 8))) / 8 = o / 16384 by omega, show (8 * (o / 16384) + ((o % 128 / 16) ^^^ (o % 16384 / 128 % 8))) % 8 = (o % 128 / 16) ^^^ (o % 16384 / 128 % 8) by omega, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  omega
theorem piece_inj {u r r' i i' j j' p : Nat} (hr : r < 128) (hr' : r' < 128) (hi : i < 16) (hi' : i' < 16) (hj : j < 4) (hj' : j' < 4) (h : pieceAt u r i + 4 * j ≤ p ∧ p < pieceAt u r i + 4 * j + 4) (h' : pieceAt u r' i' + 4 * j' ≤ p ∧ p < pieceAt u r' i' + 4 * j' + 4) : r = r' ∧ i = i' ∧ j = j' := by
  have hx : (i % 8) ^^^ (r % 8) < 2 ^ 3 := Nat.xor_lt_two_pow (by omega) (by omega)
  have hx' : (i' % 8) ^^^ (r' % 8) < 2 ^ 3 := Nat.xor_lt_two_pow (by omega) (by omega)
  unfold pieceAt at h h'
  generalize hy : (i % 8) ^^^ (r % 8) = y at h hx
  generalize hy' : (i' % 8) ^^^ (r' % 8) = y' at h' hx'
  obtain rfl : r = r' := by omega
  obtain rfl : y = y' := by omega
  have h3 : i % 8 = i' % 8 := by
    have := congrArg (· ^^^ (r % 8)) (hy.trans hy'.symm)
    simpa [Nat.xor_assoc] using this
  exact ⟨rfl, by omega, by omega⟩

section
variable {c w l : Nat} {W : World}
theorem piece_mem {t0 u i : Nat} (hw : 8 ≤ w ∧ w < 12) (ht : t0 < W.T) (hu : u < 2) (hi : i < 16) : (⟨t0 + 1, W.n k q c t0, 50 * u + 8 + 3 * (i / 2) + i % 2, .stv fun l => pieceAt u (rowOf w l) i⟩ : Entry) ∈ prog k q c W w l := by
  interval_cases u
  · refine in8 hw ht (.inr (.inl ?_)); unfold layOut; simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]; interval_cases i <;> mm
  · refine in8 hw ht (.inr (.inr (.inl ?_))); unfold layOut; simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]; interval_cases i <;> mm
theorem laid_fence {t0 u : Nat} (hw : 8 ≤ w ∧ w < 12) (ht : t0 < W.T) (hu : u < 2) : (⟨t0 + 1, W.n k q c t0, 50 * u + 40, .fence (.proxy (.sp .shared))⟩ : Entry) ∈ prog k q c W w l := by
  interval_cases u
  · refine in8 hw ht (.inr (.inl ?_)); unfold layOut; mm
  · refine in8 hw ht (.inr (.inr (.inl ?_))); unfold layOut; mm
/-- What warp 13 does behind its copies. -/
theorem sent_mem {t0 : Nat} (hw : w = 13) (ht : t0 < W.T) : (∀ u < 2, (⟨t0 + 1, 0, 4 * u + 3, .commitG⟩ : Entry) ∈ prog k q c W w l ∧ (⟨t0 + 1, 0, 8 + 3 * u, .waitRead (1 - u)⟩ : Entry) ∈ prog k q c W w l ∧ (⟨t0 + 1, 0, 9 + 3 * u, .fence (.proxy (.sp .shared))⟩ : Entry) ∈ prog k q c W w l) := by
  intro u hu
  refine ⟨in13 hw ht fun m => ?_, in13 hw ht fun m => ?_, in13 hw ht fun m => ?_⟩ <;> unfold step13 <;> dsimp only <;> interval_cases u <;> mm
theorem store_mem {t0 u v : Nat} (hw : w = 13) (ht : t0 < W.T) (hu : u < 2) (hv : v < 2) : (⟨t0 + 1, 0, 4 * u + 1 + v, .store (outAt_ u + 16384 * v) (64 * v) (q.row0 (W.block k c t0) + 128 * u) (q.tileH (W.block k c t0)) (q.tileB (W.block k c t0))⟩ : Entry) ∈ prog k q c W w l := by
  refine in13 hw ht fun m => ?_; unfold step13; dsimp only; interval_cases u <;> interval_cases v <;> mm
end

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t t' : Thread k} {i i' j j' k' m n p p' c u r t0 t1 : Nat} {x x' : Item} {e e' i0 e0 a b w : E} {y y' : Ev Loc} {l : Loc}
include W

theorem home_sm (c p : Nat) : H.space (sm c p) = .shared ∧ H.home (sm c p) = c := by
  obtain ⟨_, _, _, _, _, hct, hcl, hsp, hh, -⟩ := id W.he
  exact ⟨by rw [hsp, sm_eq]; rfl, by rw [hh, sm_eq]; rfl⟩
/-- An own access of shared bytes, a unit's. -/
theorem lc_own {o n : Nat} {op : Op Empty .thread} (D : Do k q runs P ts F' H t x i j (.acc ⟨by_ c o n, op⟩) e) (h0 : 0 < n) (hn : (match op with | .nc _ => false | _ => true) = true := by rfl) : Lc H c e := by
  have hf : H.fp e = by_ c o n := by simp [Exec.fp, D.ev, Ev.fp]
  refine ⟨by rw [hf]; exact List.ne_nil_of_mem (mem_by.2 ⟨o, rfl, le_rfl, by omega⟩), fun l hl => ?_, .inl (proxy_own D.ev (by rintro _ _ ⟨⟩; cases hn))⟩
  rw [Exec.In, hf] at hl
  obtain ⟨p, rfl, -⟩ := mem_by.1 hl; exact W.home_sm c p
theorem lc_unit {b : Access Loc E .unit} (h : H.ev e = .unit i0 b) (hl : ∀ l ∈ b.fp, ∃ p, l = sm c p) (hne : b.fp ≠ []) (hm : ∀ a, b.op.operand? ≠ some (.map a)) : Lc H c e := by
  have hf : H.fp e = b.fp := by simp [Exec.fp, h]
  refine ⟨by rwa [hf], fun l hl' => ?_, ?_⟩
  · rw [Exec.In, hf] at hl'; obtain ⟨p, rfl⟩ := hl l hl'; exact W.home_sm c p
  · unfold Exec.proxy; rw [h]; simp only
    split
    · rename_i h1; exfalso
      cases ho : b.op.operand? with
      | none => simp [ho] at h1
      | some o => cases o <;> first | (simp [ho] at h1; done) | exact hm _ ho
    · split <;> [exact .inr rfl; exact .inl rfl]

/-- What a unit does comes after what reached its issue. -/
theorem unit_after {b : Access Loc E .unit} (h : H.ev e = .unit i0 b) (ho : b.op.obj = false) : H.BasePath i0 e := IssueEdge.base ⟨by simp [Exec.obj, acc?, h, ho], by simp [issueOf, h]⟩

/-- A stage-0 event of an entry before one that has an event. -/
theorem was {en : Entry} (hen : en ∈ prog k q t.1 (wld runs t) (wp t) (ln t)) (D : Do k q runs P ts F' H t x i j y e) (hlt : en.place.lt x.place) {y1 : Ev Loc} (h : ∀ m r, Is k q t ⟨en, m⟩ r → r.own[0]? = some [y1]) : ∃ m i' e', i' < i ∧ Do k q runs P ts F' H t ⟨en, m⟩ i' 0 y1 e' := by
  obtain ⟨i', m, r', hl, hs⟩ := W.done_ D.seen.choose_spec.came hen (Entry.lt_place.2 hlt)
  obtain ⟨e', he'⟩ := W.there hs D.ev (.inl hl) (j := 0) (j1 := 0) (y1 := y1) (by rw [h m r' hs.is]; rfl)
  exact ⟨m, i', e', hl, he'⟩

theorem take_op {col row h b0 o : _} {op : AsyncOp} (hx : x.act = .store o col row h b0) (D : Do k q runs P ts F' H t x i 0 (.issue op) i0) : op = .bulkGroup ∧ H.tcgen05 i0 = false := by
  obtain ⟨⟨r1, hs1⟩, hev⟩ := D
  have hd := hs1.is; unfold Is at hd; rw [hx] at hd
  obtain ⟨_, r2, h5, h6, j1, h7⟩ := W.V.of_own hev
  cases h5; rw [hs1.rec_] at h6; cases h6
  cases hd; rcases j1 with _ | j1 <;> simp at h7
  subst h7; exact ⟨rfl, by simp [tcgen05, hev, AsyncOp.tcgen05, AsyncOp.committed]⟩
theorem take_lc {op : AsyncOp} {s : Fp} {v : Val} {b' : Access Loc E .unit} (hc : t.1.val = c) (hs : sm c p ∈ s) (K : Work k q runs P ts F' H t x i 0 op ⟨s, .read .weak (.feed .src) v⟩ b' i0 e) (hx : ∃ o col row h b, x.act = .store o col row h b) : Lc H c e := by
  have hA := K.acc
  refine W.lc_unit K.ev (fun l hl => ?_) (by rw [K.fp]; exact List.ne_nil_of_mem hs) (fun a => by rw [K.read _ _ _ rfl]; simp [Op.operand?])
  rw [K.fp] at hl
  rw [← hc]
  obtain ⟨_, _, _, _, _, hx⟩ := hx
  rw [hx] at hA
  cases hA with
  | storeR hm => obtain ⟨p, rfl, -⟩ := mem_by.1 (hm.source l hl); exact ⟨p, rfl⟩

/-- What a tile is laid out by comes before its sending, and all later ones. -/
theorem out_ahead (hu : u < 2) (ha : OutT k q runs P ts F' H c u p (2 * t0) a) (hb : OutT k q runs P ts F' H c u p (2 * t1 + 1) b) (hle : t0 ≤ t1) : H.Cause a b := by
  generalize h1 : 2 * t0 = κ at ha
  generalize h2 : 2 * t1 + 1 = κ' at hb
  cases ha with
  | take => omega
  | @put t x i t0' i' j' a v hx hc hw ht hi hj hp hin D =>
    cases hb with
    | put => omega
    | @take t' x' i2 op b' i0 s v2 t1' v' b hx' hc' hw' ht' hv hp' hs K =>
      obtain rfl : t0 = t0' := by omega
      obtain rfl : t1 = t1' := by omega
      subst hc
      have hly : Arrives_ k q t.1 (wld runs t) (wp t) (ln t) (.ly u) _ _ _ := .ly (t := t0) hw ht hu
      have hwt : Waits_ k q t'.1 (wld runs t') (wp t') (ln t') (.ly u) _ _ := .ly (t := t1) hw' (by rw [wd_c hc']; exact ht') hu
      have hop := let ⟨_, _, _, _, _, h⟩ := hx'; (W.take_op h K.issue).2
      -- the fence behind the laying out
      obtain ⟨xa, ia, e0, a0, hpa, hh, hpath⟩ := W.hear K.issue (.inl hop) hwt (by rw [hp']; plt) (by omega) (Fin.ext hc'.symm) hly
      obtain ⟨y0, D0, -⟩ := hh.src
      obtain ⟨m, jf, f, hjf, Df⟩ := W.was (laid_fence hw ht hu) D0 (by rw [hpa]; plt) (y1 := .fence (.proxy (.sp .shared))) (fun m r h => by unfold Is at h; cases h; rfl)
      have tf : H.tcgen05 f = false := by simp [tcgen05, Df.ev]
      have hff := (W.over Df tf hly (Wd.own rfl) (by plt) K.issue (.inl hop) hwt (by rw [hp']; plt) (by omega) (Fin.ext hc'.symm)).trans (W.unit_after K.ev (by rw [K.read _ _ _ rfl]; rfl))
      have la : Lc H t.1 a := W.lc_own D (by omega)
      have lb : Lc H t.1 b := W.take_lc hc' hs K hx'
      exact la.cross lb (by rintro rfl; have := D.ev; rw [K.ev] at this; cases this) Df.ev (W.V.cta_own Df.ev) (W.V.path D.ev Df.ev (.inl ((W.idx D Df).2 (Entry.lt_place.2 (by rw [hp]; plt)))) (W.tc_free D.ev rfl) tf).reach hff

/-- What is sent has been read before the next tile is laid out there. -/
theorem out_back (hu : u < 2) (ha : OutT k q runs P ts F' H c u p (2 * t0 + 1) a) (hb : OutT k q runs P ts F' H c u p (2 * t1) b) (hle : t0 < t1) : H.Cause a b := by
  generalize h1 : 2 * t0 + 1 = κ at ha
  generalize h2 : 2 * t1 = κ' at hb
  cases hb with
  | take => omega
  | @put t x i t1' i' j' b v hx hc hw ht hi hj hp hin D =>
    cases ha with
    | put => omega
    | @take t' x' i2 op b' i0 s v2 t0' v' a hx' hc' hw' ht' hv hp' hs K =>
      obtain rfl : t0 = t0' := by omega
      obtain rfl : t1 = t1' := by omega
      subst hc
      have hla := lane_lt t'
      have hsn : Arrives_ k q t'.1 (wld runs t') (wp t') (ln t') (.sn u) _ _ _ := .sn (t := t0) hw' (by rw [wd_c hc']; exact ht') hu
      have hwt : Waits_ k q t.1 (wld runs t) (wp t) (ln t) (.sn u) _ _ := .sn (t := t1) hw ht hu
      obtain ⟨xa, ia, e0, a0, hpa, hh, hpath⟩ := W.hear D (.inl (W.tc_free D.ev rfl)) hwt (by rw [hp]; plt) hle (Fin.ext hc') hsn
      obtain ⟨y0, D0, -⟩ := hh.src
      obtain ⟨mm1, mm2, mm3⟩ := sent_mem (k := k) (q := q) (c := t'.1) (l := ln t') hw' (show t0 < (wld runs t').T by rw [wd_c hc']; exact ht') u hu
      obtain ⟨-, mc2, -⟩ := sent_mem (k := k) (q := q) (c := t'.1) (l := ln t') hw' (show t0 < (wld runs t').T by rw [wd_c hc']; exact ht') 1 (by omega)
      obtain ⟨mc1, -, -⟩ := sent_mem (k := k) (q := q) (c := t'.1) (l := ln t') hw' (show t0 < (wld runs t').T by rw [wd_c hc']; exact ht') 1 (by omega)
      obtain ⟨m3, j3, f, hj3, Df⟩ := W.was mm3 D0 (by rw [hpa]; plt) (y1 := .fence (.proxy (.sp .shared))) (fun m r h => by unfold Is at h; cases h; rfl)
      obtain ⟨m2, j2, b2, hj2, Db⟩ := W.was mm2 D0 (by rw [hpa]; plt) (y1 := .asyncWait (.groupRead (1 - u))) (fun m r h => by unfold Is at h; cases h; rfl)
      obtain ⟨m1, j1, c1, hj1, Dc⟩ := W.was mm1 D0 (by rw [hpa]; plt) (y1 := .commitGroup true) (fun m r h => by unfold Is at h; cases h; rfl)
      obtain ⟨m1', j1', c1', hj1', Dc'⟩ := W.was mc1 D0 (by rw [hpa]; plt) (y1 := .commitGroup true) (fun m r h => by unfold Is at h; cases h; rfl)
      obtain ⟨op', h0'⟩ : op = .bulkGroup ∧ H.tcgen05 i0 = false := by obtain ⟨_, _, _, _, _, h⟩ := hx'; exact W.take_op h K.issue
      subst op'
      have po {x1 x2 : Item} {i1 i2 j1 j2 : Nat} {y1 y2 : Ev Loc} {e1 e2 : E} (D1 : Do k q runs P ts F' H t' x1 i1 j1 y1 e1) (D2 : Do k q runs P ts F' H t' x2 i2 j2 y2 e2) (h : x1.place.lt x2.place) : H.po e1 e2 := W.V.po D1.ev D2.ev (.inl ((W.idx D1 D2).2 (Entry.lt_place.2 h)))
      have hbet : H.CommitsBetween true i0 b2 (1 - u + 1) := by
        have hu' : u = 0 ∨ u = 1 := by omega
        rcases hu' with rfl | rfl
        · exact ⟨c1, po K.issue Dc (by rw [hp']; plt), ⟨_, _, _, Dc.ev⟩, c1', po Dc Dc' (by plt), ⟨_, _, _, Dc'.ev⟩, po Dc' Db (by plt)⟩
        · exact ⟨c1, po K.issue Dc (by rw [hp']; plt), ⟨_, _, _, Dc.ev⟩, po Dc Db (by plt)⟩
      have hrd := K.read _ _ _ rfl
      have hcomp : H.CompletedBy a b2 := ⟨by simp [Exec.obj, acc?, K.ev, hrd, Op.obj], .inr ⟨i0, .bulkGroup, ⟨by simp [issueOf, K.ev], by simp [asyncOp, K.issue.ev]⟩, by
        unfold TrackedByArm; rw [Db.ev]; exact ⟨.inl rfl, hbet, by simp [Exec.operand?, acc?, K.ev, hrd, Op.operand?]⟩⟩⟩
      have tf : H.tcgen05 f = false := by simp [tcgen05, Df.ev]
      have hbf := W.V.path Db.ev Df.ev (.inl ((W.idx Db Df).2 (Entry.lt_place.2 (by plt)))) (by simp [tcgen05, Db.ev]) tf
      have hfd := W.over Df tf hsn (Wd.own rfl) (by plt) D (.inl (W.tc_free D.ev rfl)) hwt (by rw [hp]; plt) hle (Fin.ext hc')
      exact (W.take_lc hc' hs K hx').cross (W.lc_own D (by omega)) (by rintro rfl; have := D.ev; rw [K.ev] at this; cases this) Df.ev ((W.V.cta_own Df.ev).trans hc') (hcomp.reach.path hbf) hfd

theorem out_turns (hu : u < 2) (hp : outAt_ u ≤ p ∧ p < outAt_ u + 32768) : Turns H c p (OutT k q runs P ts F' H c u p) := by
  have two {κ : Nat} {a : E} (h : OutT k q runs P ts F' H c u p κ a) : ∃ N, κ = 2 * N ∨ κ = 2 * N + 1 := by cases h <;> [exact ⟨_, .inl rfl⟩; exact ⟨_, .inr rfl⟩]
  have row {t : Thread k} : rowOf (wp t) (ln t) < 128 := by have := lane_lt t; unfold rowOf; omega
  constructor
  · intro e hi hm hl
    rcases W.at_out hi hm hl (by unfold outAt_ at hp; omega) with ⟨t, x, i, t0, u', i', j', v, hc, hx, hw, ht, hu', hi', hj', hpl, h, D⟩ | ⟨t, x, i, op, b', i0, s, v, t0, u', v', hc, hw, ht, hu', hv', hpl, h, hx, K⟩
    · have := outAt_rng hu' (row (t := t)) hi'
      obtain rfl : u' = u := by unfold outAt_ at this hp; omega
      exact ⟨_, .put hx hc hw ht hi' hj' hpl h D⟩
    · obtain rfl : u' = u := by unfold outAt_ at h hp; omega
      refine ⟨_, .take ?_ hc hw ht hv' hpl (by have := K.fp; simp only [Exec.In, Exec.fp, K.ev] at hl; rw [this] at hl; exact hl) K⟩
      obtain ⟨_, _, _, _, hx⟩ := hx; exact ⟨_, _, _, _, _, hx⟩
  · rintro κ e (⟨-, -, -, -, -, -, -, hin, D⟩ | ⟨-, -, -, -, -, -, hs, K⟩)
    · simp only [Exec.In, Exec.fp, D.ev, Ev.fp]; exact mem_by.2 ⟨p, rfl, hin.1, hin.2⟩
    · simp only [Exec.In, Exec.fp, K.ev]; rw [K.fp]; exact hs
  · rintro κ e (⟨-, -, -, -, -, -, -, hin, D⟩ | ⟨-, -, -, -, -, -, hs, K⟩)
    · exact not_init_own D.ev
    · rintro ⟨_, _, h⟩; rw [K.ev] at h; cases h
  · rintro κ e (⟨-, hc, -, -, -, -, -, hin, D⟩ | ⟨-, hc, -, -, -, -, hs, K⟩)
    · exact ⟨.write D.ev, by simp only [originCta, D.ev]; rw [W.V.cta_own D.ev, hc]⟩
    · have := K.ev; have hr := K.read _ _ _ rfl
      rename_i b' _ _ _ _ _
      obtain ⟨fp', op'⟩ := b'; simp only at hr; subst hr
      exact ⟨.unit_read this, by simp only [originCta, this]; rw [W.V.cta_own K.issue.ev, hc]⟩
  · rintro κ e (⟨-, -, -, -, -, -, -, hin, D⟩ | ⟨-, -, -, -, -, -, hs, K⟩)
    · exact ⟨fun _ => by omega, fun h => by simp [Exec.Reads, Exec.acc?, D.ev, Op.reads] at h⟩
    · exact ⟨fun h => by simp [Exec.Writes, Exec.acc?, K.ev, K.read _ _ _ rfl, Op.writes] at h, fun _ => by omega⟩
  · rintro κ e (⟨-, -, -, -, -, -, -, hin, D⟩ | ⟨-, -, -, -, -, -, hs, K⟩) hw
    · exact ⟨_, by simp [Exec.wv, D.ev, Exec.acc?]; rfl⟩
    · simp [Exec.Writes, Exec.acc?, K.ev, K.read _ _ _ rfl, Op.writes] at hw
  · intro κ κ' a b ha hb hlt hev
    obtain ⟨N, rfl | rfl⟩ := two ha <;> obtain ⟨N', rfl | rfl⟩ := two hb
    · generalize h1 : 2 * N = κ at ha
      generalize h2 : 2 * N' = κ' at hb
      cases ha with
      | take => omega
      | @put t x i t0 i' j' a v hx hc hw ht hi hj hp1 hin D =>
        cases hb with
        | take => omega
        | @put t' x' i2 t0' i2' j2' b v' hx' hc' hw' ht' hi' hj' hp1' hin' D' =>
          obtain ⟨h3, -, -⟩ := piece_inj row row hi hi' hj hj' hin hin'
          have hl := lane_lt t; have hl' := lane_lt t'
          obtain rfl := thr_eq hc hc' (by unfold rowOf at h3; omega) (by unfold rowOf at h3; omega)
          exact W.ha.base_cause (W.V.path D.ev D'.ev (.inl ((W.idx D D').2 (Entry.lt_place.2 (by rw [hp1, hp1']; exact .inl (by simp only; omega))))) (W.tc_free D.ev rfl) (W.tc_free D'.ev rfl)) (proxy_own D.ev (by simp)) (proxy_own D'.ev (by simp))
    · exact W.out_ahead hu ha hb (by omega)
    · exact W.out_back hu ha hb (by omega)
    · omega
  · intro κ a b ha hb hev
    cases ha with
    | take => omega
    | @put t x i t0 i' j' a v hx hc hw ht hi hj hp1 hin D =>
      generalize h2 : 2 * t0 = κ' at hb
      cases hb with
      | take => omega
      | @put t' x' i2 t0' i2' j2' b v' hx' hc' hw' ht' hi' hj' hp1' hin' D' =>
        obtain ⟨h3, rfl, rfl⟩ := piece_inj row row hi hi' hj hj' hin hin'
        have hl := lane_lt t; have hl' := lane_lt t'
        obtain rfl := thr_eq hc hc' (by unfold rowOf at h3; omega) (by unfold rowOf at h3; omega)
        obtain rfl : t0 = t0' := by omega
        left
        obtain ⟨rfl, rfl⟩ := W.one D.seen.choose_spec.came D'.seen.choose_spec.came (hp1.trans hp1'.symm)
        obtain ⟨o, ho⟩ := hx
        obtain ⟨⟨r1, hs⟩, hev1⟩ := D
        have hd := hs.is; unfold Is at hd; rw [ho] at hd
        cases hd with
        | @stv _ vs hv =>
          have key {n : Nat} {v : Nat} (h : ((⟨[((List.range 4).zip vs).map fun (i, v) => .acc ⟨by_ t.1 (o (ln t) + 4 * i) 4, .write .weak v⟩], []⟩ : Rec).own[0]?).bind (·[n]?) = some (.acc ⟨by_ c (pieceAt u (rowOf (wp t) (ln t)) i' + 4 * j') 4, .write .weak v⟩)) : o (ln t) + 4 * n = pieceAt u (rowOf (wp t) (ln t)) i' + 4 * j' := by
            simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff, Prod.exists, Ev.acc.injEq, Access.mk.injEq] at h
            obtain ⟨a1, b1, h, h4, h4'⟩ := h
            obtain ⟨h5, h6⟩ := List.getElem?_zip_eq_some.1 h
            have h7 : a1 = n := by have := (List.getElem?_eq_some_iff.1 h5).2; simp at this; exact this.symm
            subst h7
            have m1 : sm t.1 (o (ln t) + 4 * a1) ∈ by_ c (pieceAt u (rowOf (wp t) (ln t)) i' + 4 * j') 4 := by rw [← h4]; exact mem_by.2 ⟨_, rfl, le_rfl, by omega⟩
            have m2 : sm c (pieceAt u (rowOf (wp t) (ln t)) i' + 4 * j') ∈ by_ t.1 (o (ln t) + 4 * a1) 4 := by rw [h4]; exact mem_by.2 ⟨_, rfl, le_rfl, by omega⟩
            obtain ⟨p1, m1, m3, -⟩ := mem_by.1 m1
            obtain ⟨p2, m2, m4, -⟩ := mem_by.1 m2
            rw [sm_eq, sm_eq] at m1 m2; cases m1; cases m2; omega
          exact W.V.once_ hev1 D'.ev hs.rec_ fun n n' h h' => by have := key h; have := key h'; omega
  · intro κ e he hodd
    generalize h2 : κ = κ' at he
    cases he with
    | put => omega
    | @take t x i op b' i0 s v t0 v' e hx hc hw ht hv hp1 hs K =>
      obtain ⟨r, i', j', hr, hi', hj', hin⟩ := piece_of hp
      obtain ⟨g, hgc, hgw, hgl⟩ := W.set.thread (c := c) (w := 8 + r / 32) (l := r % 32) t hc (by omega) (by omega)
      have hrow : rowOf (wp g) (ln g) = r := by unfold rowOf; omega
      subst hc
      have hly : Arrives_ k q g.1 (wld runs g) (wp g) (ln g) (.ly u) _ _ _ := .ly (t := t0) (by omega) (by rw [wd_c hgc]; exact ht) hu
      have hwt : Waits_ k q t.1 (wld runs t) (wp t) (ln t) (.ly u) _ _ := .ly (t := t0) hw ht hu
      have hop := let ⟨_, _, _, _, _, h⟩ := hx; (W.take_op h K.issue).2
      obtain ⟨xa, ia, e0, a0, hpa, hh, -⟩ := W.hear K.issue (.inl hop) hwt (by rw [hp1]; plt) (by omega) (Fin.ext hgc) hly
      obtain ⟨y0, D0, -⟩ := hh.src
      obtain ⟨i1, m1, r1, hl1, hs1⟩ := W.done_ D0.seen.choose_spec.came (piece_mem (l := ln g) (by omega) (show t0 < (wld runs g).T by rw [wd_c hgc]; exact ht) hu hi') (Entry.lt_place.2 (by rw [hpa]; plt))
      have hd := hs1.is; unfold Is at hd
      obtain ⟨v1, hv1⟩ : ∃ v1 : Nat, (r1.own[0]?).bind (·[j']?) = some (.acc ⟨by_ g.1 (pieceAt u (rowOf (wp g) (ln g)) i' + 4 * j') 4, .write .weak v1⟩) := by
        cases hd with
        | @stv _ vs hv =>
          obtain ⟨v1, h1⟩ : ∃ v1, vs[j']? = some v1 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
          refine ⟨v1, ?_⟩
          simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map]
          rw [show ((List.range 4).zip vs)[j']? = some (j', v1) from List.getElem?_zip_eq_some.2 ⟨List.getElem?_range hj', h1⟩]; rfl
      obtain ⟨e1, De⟩ := W.there hs1 D0.ev (.inl hl1) hv1
      rw [hgc] at De
      exact ⟨e1, 2 * t0, rfl, .put ⟨_, rfl⟩ hgc (by omega) ht hi' hj' (by simp only [Entry.place, wd_c hgc, hgc]) (by rw [hrow]; exact hin) De, by simp [Exec.Writes, Exec.acc?, De.ev, Op.writes]⟩
end Play
end Lachesis.FA4Causal
