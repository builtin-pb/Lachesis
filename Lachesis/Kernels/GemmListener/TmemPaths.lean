import Kernels.GemmListener.TmemTouch

/-! # Whom a returned wait has heard, and by which path

At the warp's barrier behind the allocation and at barrier 6 the arrivals release and the waits acquire, and what comes before the one comes before the other. The arrivals at `tempty` and `gone` are relaxed: across them only what is done to Tensor Memory is ordered, by the fences beside them.
-/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded}

namespace World
variable {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' m n p s v : Nat} {x x' x0 : Entry} {y y' : Ev Loc} {e e' a b q f f' i0 : E} {r : Rec} {w : Wd}

/-- Two blocks of a pair are of one cluster. -/
theorem clu_fst (W : World k d E) {c : Nat} (hc : c < k.nctas) : bl k (fst k c) 0 = bl k c 0 := bl_fst W.set hc (by decide)

/-- A wait has heard each seat of the phases that it waited for. -/
theorem reached (R : W.Right) (hq : W.bars.wait w m q) (hj : n < m) (hp : p < (w.mode k).slots) : ∃ a u i x i0, w.Ok k ∧ w.Seat n p u x ∧ W.Hit u i x (w.place) ((w.mode k).upd p) a i0 ∧ (W.H.MorallyStrong a q → W.H.Obs a q) := by
  obtain ⟨a, ⟨hw, -, u, i, x, i0, h1, h2⟩, -, h3⟩ := (((W.rules R).good W.ha q).wait hq).reached n hj p hp
  exact ⟨a, u, i, x, i0, hw, h1, h2, h3⟩

/-- An arrival's event. -/
theorem Hit.arrive (R : W.Right) {c' o' : Nat} {up : Upd} {r o tx : Nat} {wr : Wr} {sc : Scope} (h : W.Hit t i x (mb c' o') up a i0) (hx : x.act = .arrive r o tx wr sc) : ∃ b v, W.Do t i x 0 (.acc ⟨mb c' o', .rmw (.strong (.relaxed, wr) sc) up b v⟩) a := by
  have key {j : Nat} {y : Ev Loc} {e : E} (D : W.Do t i x j y e) (hy : y.fp ≠ [.meet t.1 (wp t) full x.m]) : j = 0 ∧ ∃ v, y = .acc ⟨mb (bl k t.1 r) o, .rmw (.strong (.relaxed, wr) sc) (.mb 1 (tx : Nat)) (some .ret) v⟩ := by
    obtain ⟨rc, n, hr, hn⟩ := D.rcd R fun _ => hy
    obtain ⟨_, _, _, h0, hd⟩ := hr.said
    rw [hx] at hd
    cases hd with
    | arrive => rcases j with _ | j <;> rcases n with _ | n <;> simp at hn; exact ⟨rfl, _, hn.symm⟩
    | bad hs => cases hs
    | loose hp => exact absurd h0 hp
  cases h with
  | own D =>
    obtain ⟨rfl, v, h⟩ := key D by_meet
    simp only [Ev.acc.injEq, Access.mk.injEq, Op.rmw.injEq] at h
    obtain ⟨-, rfl, rfl, -⟩ := h; exact ⟨_, _, D⟩
  | unit D => obtain ⟨-, _, h⟩ := key D nofun; cases h

/-- An arrival at a barrier of the block. -/
theorem Hit.bar (R : W.Right) {c' n : Nat} {id : Fin 16} {up : Upd} (h : W.Hit t i x [.bar c' id] up a i0) (hx : x.act = .barArr id n ∨ x.act = .barSync id n) : ∃ v, W.Do t i x 2 (.acc ⟨[.bar c' id], .rmw (.strong (.relaxed, .release) .cta) up none v⟩) a := by
  cases h with
  | @own j _ _ _ _ D =>
    obtain ⟨rc, m, hr, hm⟩ := D.rcd R (fun _ => nofun)
    obtain ⟨_, _, _, h0, hd⟩ := hr.said
    rcases hx with hx | hx <;> rw [hx] at hd <;> cases hd <;> try exact absurd h0 ‹_›
    case inl.barArr | inr.barSync =>
      rcases j with _ | _ | _ | _ | j <;> rcases m with _ | _ | m <;> simp [met] at hm
      obtain ⟨-, rfl, -, rfl, -⟩ := hm; exact ⟨_, D⟩
    all_goals rcases j with _ | _ | j <;> rcases m with _ | m <;> simp at hm
  | unit D =>
    obtain ⟨rc, m, hr, hm⟩ := D.rcd R (fun _ => nofun)
    obtain ⟨_, _, _, h0, hd⟩ := hr.said
    rcases hx with hx | hx <;> rw [hx] at hd <;> cases hd <;> try exact absurd h0 ‹_›
    all_goals rcases m with _ | _ | m <;> simp [met] at hm

/-- A signal of a commit. -/
theorem Hit.commit (R : W.Right) {c' o' o : Nat} {ds : List Nat} {up : Upd} (h : W.Hit t i x (mb c' o') up a i0) (hx : x.act = .commit o ds) : ∃ v, W.Do t i x 0 (.issue .commit) i0 ∧ W.H.ev a = .unit i0 (.signal (mb c' o') up v) := by
  have key {j : Nat} {y : Ev Loc} {e : E} (D : W.Do t i x j y e) (hy : y.fp ≠ [.meet t.1 (wp t) full x.m]) : y = .issue .commit := by
    obtain ⟨rc, n, hr, hn⟩ := D.rcd R fun _ => hy
    obtain ⟨_, _, _, h0, hd⟩ := hr.said
    rw [hx] at hd
    cases hd with
    | commit =>
      rcases j with _ | j <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.bind_some, Option.bind_none, reduceCtorEq] at hn
      obtain ⟨_, -, h⟩ := List.mem_map.1 (List.mem_of_getElem? hn); exact h.symm
    | bad hs => cases hs
    | loose hp => exact absurd h0 hp
  cases h with
  | own D => cases key D by_meet
  | unit D he => cases key D nofun; exact ⟨_, D, he⟩

/-! ## The first meetings -/

/-- A fence of Tensor Memory lets what is before it through to what follows it. -/
theorem after (R : W.Right) (D : W.Do t i x j y b) (F : W.Do t i' x0 j' (.fence .tcAfter) f) (D' : W.Do t n x' m y' a) (h1 : x.lt x0) (h2 : x0.lt x') (hy : tcEv y = false) (hy' : tcEv y' = true) : W.H.BasePath b a :=
  path_after F.ev (do_po R D F (.inl h1)) (do_po R F D' (.inl h2)) (D'.tc.trans hy') (not_allocator (D.tc.trans hy))

/-- **The warp that allocates meets behind the allocation**: whoever goes on has come after every lane. -/
theorem met_ (R : W.Right) (D : W.Do t i x j y e) (hw : wp t = 0) (hx : (op 819 (m0 0 + 1) .wbar).lt x) :
    ∃ i' q v, W.Do t i' (op 819 (m0 0 + 1) .wbar) 1 (.acc ⟨[.meet t.1 0 full (m0 0 + 1)], .read (.strong .acquire .cta) (.wait (.reached 32)) v⟩) q ∧
      ∀ u : Thread k, u.1 = t.1 → wp u = 0 → ∃ n m a b, W.Do u n (op 819 (m0 0 + 1) .wbar) m (.acc b) a ∧ tcEv (.acc b) = false ∧ W.H.BasePath a q := by
  have hmem : op 819 (m0 0 + 1) .wbar ∈ W.prog t := in_before (by unfold before; rw [hw]; exact .tail _ (.head _))
  obtain ⟨i', q, _, ⟨v, rfl⟩, Q⟩ := D.earlier R (j' := 1) (S := fun y => ∃ v, y = .acc ⟨[.meet t.1 0 full (m0 0 + 1)], .read (.strong .acquire .cta) (.wait (.reached 32)) v⟩) hmem (fun h => by cases h) hx fun h0 hf h => by
    change Did k d t.1 (wp t) (ln t) 819 (m0 0 + 1) .wbar _ _ _ _ at h
    rw [hw] at h
    cases h with
    | wbar => exact ⟨0, _, rfl, _, rfl⟩
    | bad => simp [StepOut.fails] at hf
    | loose hp => exact (hp h0).elim
  refine ⟨i', q, v, Q, fun u hu hu0 => ?_⟩
  have Q' := Q
  rw [← hw] at Q'
  obtain ⟨n, m, s, v', a, A, -, hs⟩ := R.hear Q' u hu (hu0.trans hw.symm)
  rw [hw] at A
  exact ⟨n, m, a, _, A, rfl, (hs rfl).base (not_restrictedFence_acc A.ev) (not_restrictedFence_acc Q.ev)⟩

/-- **Barrier 6**: a warp that stores comes after the lane that made the allocation. -/
theorem six (R : W.Right) (D : W.Do t i x j y e) (hw : 4 ≤ wp t) (hx : (op 1094 (m0 (wp t)) (.barSync 6 160)).lt x) (hu : u.1.val = t.1.val) (hu0 : wp u = 0 ∧ ln u = 0) :
    ∃ i' q b, W.Do t i' (op 1094 (m0 (wp t)) (.barSync 6 160)) 3 (.acc b) q ∧ tcEv (.acc b) = false ∧ ∃ n m a b, W.Do u n (op 822 (m0 0 + 2) (.barArr 6 160)) m (.acc b) a ∧ tcEv (.acc b) = false ∧ W.H.BasePath a q := by
  have hmem : op 1094 (m0 (wp t)) (.barSync 6 160) ∈ W.prog t := in_before (by unfold before; rw [ite_eq_right (by omega), ite_eq_left hw]; exact .head _)
  obtain ⟨i', q, _, ⟨p, v, rfl⟩, Q⟩ := D.earlier R (j' := 3) (S := fun y => ∃ p v, y = .acc ⟨[.bar t.1 6], .read (.strong .acquire .cta) (.wait (.past p)) v⟩) hmem (fun h => by cases h) hx fun h0 hf h => by
    change Did k d t.1 (wp t) (ln t) 1094 _ (.barSync 6 160) _ _ _ _ at h
    cases h with
    | barSync => exact ⟨0, _, rfl, _, _, rfl⟩
    | bad => simp [StepOut.fails] at hf
    | loose hp => exact (hp h0).elim
  have hq : W.bars.wait (.bar t.1 6) 1 q := ⟨⟨t.1.isLt, .inr rfl⟩, t, i', _, 3, _, _, _, Q, rfl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨a, u', n, xa, i0, -, ⟨h1, h2⟩, h3, h4⟩ := reached R hq (n := 0) (p := 0) (by decide) (by change 0 < 160; decide)
  obtain ⟨-, -, hp, ha⟩ := h2.resolve_right fun h => by have := h.1; revert this; decide
  obtain ⟨v', A⟩ := h3.bar R ha
  rcases at_bar6 (R.mem A).1 ha with ⟨hw', hx'⟩ | ⟨hw', -⟩
  · obtain rfl : u' = u := thread_ext ((congrArg Fin.val (Fin.ext h1)).trans hu.symm) (hw'.trans hu0.1.symm) (by rw [ite_eq_left hw'] at hp; rw [hu0.2]; exact hp.symm)
    rw [hx', hw'] at A
    have hO := h4 (.of_cta A.ev Q.ev (by rw [W.cta_own A.ev, W.cta_own Q.ev]; exact h1) rfl rfl)
    exact ⟨i', q, _, Q, rfl, n, 2, a, _, A, rfl, (Sync.of_obs hO (by simp [Exec.rel, acc?, A.ev, Op.mapR, Op.rel]) (heads_own Q.ev rfl (by simp [Op.query])) (by simp [Exec.acq, acc?, Q.ev, Op.mapR, Op.acq]) (.of_cta A.ev Q.ev (by rw [W.cta_own A.ev, W.cta_own Q.ev]; exact h1) rfl rfl) (fun h => by have := A.ev; rw [h, Q.ev] at this; cases this)).base (not_restrictedFence_acc A.ev) (not_restrictedFence_acc Q.ev)⟩
  · rw [ite_eq_right (by omega)] at hp; omega

/-! ## The barriers of the accumulators -/

theorem wait_there (R : W.Right) (D : W.Do t i x j y e) {o : Nat} {od : Bool} {rd : Rd} {sc : Scope} (hx : x0 ∈ W.prog t) (hl : x0.lead = false) (ha : x0.act = .wait o od rd sc) (hlt : x0.lt x) :
    ∃ i' q v, W.Do t i' x0 1 (.acc ⟨mb t.1 o, .read (.strong rd sc) (.wait (.parity od)) v⟩) q := by
  obtain ⟨i', _, -, O⟩ := R.past D hx (fun h => by rw [hl] at h; cases h) hlt
  obtain ⟨v, q, Q⟩ := O.wait ha; exact ⟨i', q, v, Q⟩

/-- **The sums are there**: behind its wait in square `v` a thread that stores comes after the commit of each square before, up to `v`, of its accumulator. -/
theorem summed (R : W.Right) (D : W.Do t i x j y e) (hw : 4 ≤ wp t) (hv : v < W.sq (clu t)) (hx : x.v = v + 1 ∧ (0 < x.j ∨ 1423 < x.i)) :
    ∃ i' x0 q b, W.Do t i' x0 1 (.acc b) q ∧ (x0.v = v + 1 ∧ x0.j = 0 ∧ x0.i = 1423) ∧ tcEv (.acc b) = false ∧
      ∀ v' ≤ v, v' % 4 = v % 4 → ∃ u n xc i0 a, u.1.val = fst k t.1 ∧ wp u = 0 ∧ ln u = chosen k u.1 0 ∧ (xc.v = v' + 1 ∧ xc.j = steps k + 1 ∧ xc.i = 1021) ∧ W.Do u n xc 0 (.issue .commit) i0 ∧ (∃ up vv, W.H.ev a = .unit i0 (.signal (mb t.1 (tfullAt (v % 4))) up vv)) ∧ W.H.BasePath a q := by
  obtain ⟨⟨m, hm⟩, -⟩ := in_store (k := k) (c := t.1) (l := ln t) (W := el t) (a := W.ans (clu t)) hw hv
  obtain ⟨i', q, vq, Q⟩ := wait_there R D (x0 := ⟨v + 1, 0, 1423, m, .wait (tfullAt (v % 4)) (odd (v / 4 + 1)) .acquire .cta, false⟩) hm rfl rfl (by unfold Entry.lt; simp only; omega)
  refine ⟨i', _, q, _, Q, ⟨rfl, rfl, rfl⟩, rfl, fun v' hv' h4 => ?_⟩
  have hq : W.bars.wait (.tfull t.1 (v % 4)) (v / 4 + 1) q := ⟨⟨t.1.isLt, by omega⟩, t, i', _, 1, _, _, _, Q, rfl, hw, by simp, by simp only; omega⟩
  obtain ⟨a, u, n, xa, i0, -, ⟨h1, h2, h3, h4', h5, -, ds, h6⟩, h7, h8⟩ := reached R hq (n := v' / 4) (p := 0) (by omega) (by change 0 < 1; decide)
  obtain ⟨vv, A, he⟩ := h7.commit R h6
  obtain ⟨-, hl, v2, hv2, hp⟩ := at_commit (R.mem A).1 h6
  have hc : W.H.ctaOf a = t.1.val := by
    have hs : W.H.space (sm t.1 (tfullAt (v % 4))) = .shared := by rw [(W.place_space _).1, sm_eq]; rfl
    have hh : W.H.home (sm t.1 (tfullAt (v % 4))) = t.1.val := by rw [(W.place_space _).2, sm_eq]; rfl
    have hf : mb t.1.val (tfullAt (v % 4)) = sm t.1 (tfullAt (v % 4)) :: (List.range 7).map fun j => sm t.1 (tfullAt (v % 4) + (j + 1)) := by unfold mb by_; simp [List.range_succ_eq_map]
    have ht : W.H.thOf a = some u := by unfold thOf; rw [he]; simp only [A.ev]
    unfold ctaOf
    rw [ht, he]
    simp only [Access.signal, hf]
    rw [List.find?_cons_of_pos (by simpa using hs), Option.map_some, Option.getD_some, hh]
  have hcq : W.H.ctaOf q = t.1.val := W.cta_own Q.ev
  have hms : W.H.MorallyStrong a q := ⟨.inr ⟨.of_cta (hc.trans hcq.symm) (by simp [Exec.strong, scope?, acc?, he, Access.signal, Op.scope?]), .of_cta (hcq.trans hc.symm) (by simp [Exec.strong, scope?, acc?, Q.ev, Op.mapR, Op.scope?])⟩, by
      rw [proxy_own Q.ev]; simp [Exec.proxy, he, Access.signal, Op.obj, Op.operand?, Wd.mode, Mode.upd, Upd.obj], fun _ _ => ⟨fun l => by simp [Exec.In, Exec.fp, he, Q.ev, Access.signal, Ev.fp], by simp⟩⟩
  refine ⟨u, n, xa, i0, a, ?_, h2, ?_, ?_, A, ⟨_, _, he⟩, (Sync.of_obs (h8 hms) (by simp [Exec.rel, acc?, he, Access.signal, Op.rel]) (heads_own Q.ev rfl (by simp [Op.query, Op.blocks])) (by simp [Exec.acq, acc?, Q.ev, Op.mapR, Op.acq]) hms (fun h => by rw [h, Q.ev] at he; cases he)).base (by rintro ⟨_, _, _, _, h⟩; rw [he] at h; cases h) (not_restrictedFence_acc Q.ev)⟩
  · refine block_ext W.set u.1.isLt (fst_lt W.set t.1.isLt) ?_ (by rw [rk_fst W.set t.1.isLt]; exact h5)
    rw [clu_fst W t.1.isLt]; exact h1
  · have := (R.mem A).2 hl; rwa [el, h2] at this
  · refine ⟨?_, hp.2⟩; omega

/-- What is done to a cell is carried across a relaxed arrival by the fences beside it (S:41264–41265). -/
theorem carried (R : W.Right) {b1 b2 : Access Loc Empty .thread} (F : W.Do t i x j (.fence .tcBefore) f) (A : W.Do t i' x' j' (.acc b1) a) (h1 : x.lt x') (hO : W.H.Obs a q) (Q : W.Do u n x0 m (.acc b2) q) (hb : b2.op.blocks = true) {y0 : Entry} (F' : W.Do u p y0 s (.fence .tcAfter) f') (h2 : x0.lt y0) {z : Loc} {e : E} (hl : W.H.In e z) (hz : W.H.space z = .tmem) : W.H.Along e f f' :=
  .single (.inr (.inr (.inl ⟨⟨by simp [tcBeforeFence, F.ev], by simp [tcAfterFence, F'.ev], a, q, .inr (do_po R F A (.inl h1)), hO, by
    obtain ⟨fp, op⟩ := b2
    simpa [Exec.blocks, acc?, Q.ev, show ∀ (o : Op Empty .thread) (f : Empty → E), (o.mapR f).blocks = o.blocks from fun o f => by cases o with | read _ u => cases u <;> rfl | rmw _ _ b => rcases b with _ | u <;> [rfl; cases u <;> rfl] | _ => rfl] using hb, do_po R Q F' (.inl h2)⟩, z, hl, hz⟩)))

/-- Two relaxed or stronger operations of one cluster on one barrier are morally strong. -/
theorem moral {o : Nat} {c : Nat} {x y : Op Empty .thread} {r r' : Thread k × Nat} (A : W.H.ev a = .own t r j (.acc ⟨mb c o, x⟩)) (Q : W.H.ev q = .own u r' j' (.acc ⟨mb c o, y⟩)) (hx : x.scope? = some .cluster) (hy : y.scope? = some .cluster) (hc : clu t = clu u) : W.H.MorallyStrong a q := by
  have sm_ {o : Op Empty .thread} {f : Empty → E} : (o.mapR f).scope? = o.scope? := by
    cases o with
    | read s | write s | rmw s => cases s <;> rfl
    | _ => rfl
  refine .of_acc A Q (.inr ⟨?_, ?_⟩) (by rintro v rfl; cases hx) (by rintro v rfl; cases hy)
  · simp [ScopeIncludes, scope?, acc?, A, sm_, hx, W.clu_own A, W.clu_own Q, hc]
  · simp [ScopeIncludes, scope?, acc?, Q, sm_, hy, W.clu_own A, W.clu_own Q, hc]

/-- A thread's place among those that read an accumulator tells which it is. -/
theorem reader_ext (W : World k d E) (h0 : bl k t.1 0 = bl k u.1 0) (hl : lead (rk k t.1) = lead (rk k u.1)) (hw : 4 ≤ wp t) (hw' : 4 ≤ wp u) (hp : 128 * (rk k t.1 - lead (rk k t.1)) + 32 * (wp t - 4) + ln t = 128 * (rk k u.1 - lead (rk k u.1)) + 32 * (wp u - 4) + ln u) : t = u := by
  have h1 := ln_lt t; have h2 := ln_lt u; have h3 := W.set.wp_lt t; have h4 := W.set.wp_lt u
  have hr : rk k t.1 = rk k u.1 := by unfold lead at hl hp; omega
  exact thread_ext (block_ext W.set t.1.isLt u.1.isLt h0 hr) (by omega) (by omega)

/-- **The loads are over**: whoever has waited at `tempty` for the readers of square `v` has observed the arrival there of each thread of the pair that stores. -/
theorem read_over (R : W.Right) (hq : W.bars.wait (.tempty t.1 (v % 4)) m q) (hj : v / 4 < m) {us : Use .thread} {vq : Val} (Q : W.Do t i x0 j (.acc ⟨mb t.1 (temptyAt (v % 4)), .read (.strong .relaxed .cluster) us vq⟩) q) (hu : fst k u.1 = t.1) (hw : 4 ≤ wp u) :
    ∃ n xr b a, W.Do u n xr 0 (.acc b) a ∧ (xr.v = v + 1 ∧ xr.j = 0 ∧ xr.i = 1762) ∧ v < W.sq (clu u) ∧ W.H.Obs a q := by
  have h1 := ln_lt u; have h2 := W.set.wp_lt u
  have hr := rk_fst W.set u.1.isLt
  rw [hu] at hr
  obtain ⟨a, u', n, xr, i0, -, ⟨h3, h4, h5, h6, h7, h8, wr, sc, h9⟩, h10, h11⟩ := reached R hq (n := v / 4) (p := 128 * (rk k u.1 - lead (rk k u.1)) + 32 * (wp u - 4) + ln u) hj (by change _ < 256; unfold lead; omega)
  have h12 : clu u' = clu t := h3
  obtain rfl : u = u' := reader_ext W (by rw [← clu_fst W u.1.isLt, hu]; exact h3.symm) (h7.trans hr).symm hw h4 (by
    have : lead (rk k u'.1) = lead (rk k u.1) := h7.trans hr
    rw [this]; simp only [Wd.blk] at h8; rw [hr] at h8; exact h8)
  obtain ⟨b, vr, A⟩ := h10.arrive R h9
  obtain ⟨-, -, rfl, v2, hv2, hp⟩ := at_read (R.mem A).1 (Nat.mod_lt v (by decide)) h9
  obtain rfl : v2 = v := by omega
  exact ⟨n, xr, _, a, A, hp, hv2, h11 (moral A.ev Q.ev rfl rfl h12)⟩

/-- **The other block is done**: whoever has waited at `gone` has observed the arrival there of each lane of the other block's warp that multiplies. -/
theorem gone_ (R : W.Right) (D : W.Do t i x j y e) (hw : wp t = 0) (hx : x.v = W.sq (clu t) + 1 ∧ (0 < x.j ∨ 1078 < x.i)) (hu : u.1.val = oth k t.1) (hu0 : wp u = 0) :
    ∃ i' x0 q v0, W.Do t i' x0 1 (.acc ⟨mb t.1 doneAt, .read (.strong .acquire .cluster) (.wait (.parity (odd 1))) v0⟩) q ∧ (x0.v = W.sq (clu t) + 1 ∧ x0.j = 0 ∧ x0.i = 1078) ∧
      ∃ n xg b a, W.Do u n xg 0 (.acc b) a ∧ (xg.v = W.sq (clu t) + 1 ∧ xg.j = 0 ∧ xg.i = if rk k u.1 % 2 = 0 then 1086 else 1073) ∧ W.H.Obs a q := by
  obtain ⟨-, -, ⟨m, hm⟩, -⟩ := in_end (k := k) (c := t.1) (l := ln t) (W := el t) (a := W.ans (clu t)) (V := W.sq (clu t)) hw
  obtain ⟨i', q, vq, Q⟩ := wait_there R D (x0 := ⟨W.sq (clu t) + 1, 0, 1078, m, .wait doneAt (odd 1) .acquire .cluster, false⟩) hm rfl rfl (by unfold Entry.lt; simp only; omega)
  refine ⟨i', _, q, vq, Q, ⟨rfl, rfl, rfl⟩, ?_⟩
  have hq : W.bars.wait (.gone t.1) 1 q := ⟨t.1.isLt, t, i', _, 1, _, _, _, Q, rfl, hw, rfl⟩
  obtain ⟨a, u', n, xg, i0, -, ⟨h3, h4, -, h5, h6, wr, sc, h9⟩, h10, h11⟩ := reached R hq (n := 0) (p := ln u) (by decide) (by have := ln_lt u; change _ < 32; exact this)
  have h12 : clu u' = clu t := h3
  obtain rfl : u = u' := thread_ext (block_ext W.set u.1.isLt u'.1.isLt (by rw [hu, oth, W.set.bl_bl t.1.isLt (by have := W.set.rk_lt t.1; unfold mate; split <;> omega) (by decide)]; exact h3.symm) (by rw [hu, rk_oth W.set t.1.isLt]; exact h5.symm)) (hu0.trans h4.symm) h6
  obtain ⟨b, vr, A⟩ := h10.arrive R h9
  obtain ⟨-, rfl, hp⟩ := at_gone (R.mem A).1 h9
  rw [h12] at hp
  exact ⟨n, xg, _, a, A, hp, h11 (moral A.ev Q.ev rfl rfl h12)⟩
end World
end Lachesis.GemmListener
