import Kernels.GemmListener.Stages
import Kernels.GemmListener.AnswersHeld

/-! # The bytes of the stages are used well -/

namespace Lachesis.GemmListener
open Front Exec Ans

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t : Thread k} {i j c g g' p : Nat} {x : Entry} {y : Ev Loc} {e e' i0 : E}

namespace Stg
open World

theorem Of.inj {s s' : Nat} (h : Of s p) (h' : Of s' p) (hs : s < 8) (hs' : s' < 8) : s = s' := by unfold Of rowsAt colsAt at *; omega

theorem Fills.of (R : W.Right) (F : Fills W c p g e) : Of (g % 8) p := by
  obtain @⟨t, _, _, x, _, _, _, _, _, _, _, _, _, D, hx, rfl, -, -, -, -, -, hl, hf⟩ := F
  obtain ⟨-, -, v, -, j, -, hxv, hxj, -, -, hP⟩ := load_step R D hx
  have hG : x.g k = v * steps k + j := by unfold Entry.g; rw [hxv, hxj, Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [← hG] at hP
  obtain ⟨-, h1, h2⟩ := sm_mem.1 (hf _ hl)
  unfold Of
  have := W.set.rk_lt t.1
  rcases hP with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · generalize rowsAt (x.g k % 8) = b at *; omega
  · exact .inr ⟨h1, h2⟩
theorem Takes.of (R : W.Right) (T : Takes W c p g e) : Of (g % 8) p := by obtain ⟨_, _, _, _, -, h, -⟩ := T.waited R; exact h

/-- One byte's writes in one filling are of one copy. -/
theorem Fills.same (R : W.Right) (F : Fills W c p g e) (F' : Fills W c p g e') : W.H.SameUnit e e' := by
  obtain @⟨t, i, u, x, i0, ds, o, o', b, X, Y, Z, a, D, hx, hG, hu, hi, hc, he, -, hl, hf⟩ := F
  obtain @⟨t', i', u', x', i1, ds', o1, o1', b', X', Y', Z', a', D', hx', hG', hu', hi', hc', he', -, hl', hf'⟩ := F'
  have hrc := W.set.rk_lt c
  obtain ⟨-, -, v, -, j, -, hxv, hxj, -, -, hP⟩ := load_step R D hx
  obtain ⟨-, -, v', -, j', -, hxv', hxj', -, -, hP'⟩ := load_step R D' hx'
  unfold Entry.g at hG hG'
  rw [hxv, hxj, Nat.add_sub_cancel, Nat.add_sub_cancel] at hG; rw [hxv', hxj', Nat.add_sub_cancel, Nat.add_sub_cancel] at hG'
  rw [hG] at hP; rw [hG'] at hP'
  obtain ⟨h1, h2⟩ := piece_inj hP hP' (W.set.rk_lt _) (W.set.rk_lt _) hu hu' (sm_mem.1 (hf _ hl)).2 (sm_mem.1 (hf' _ hl')).2 (Nat.mod_lt _ (by decide))
  have h3 : t.1.val = t'.1.val := by
    rw [← W.set.bl_rk t.1.isLt, ← W.set.bl_rk t'.1.isLt, ← W.set.bl_bl t.1.isLt hrc (W.set.rk_lt _), ← W.set.bl_bl t'.1.isLt hrc (W.set.rk_lt _), hc, hc', h1]
  obtain ⟨rfl, rfl, rfl⟩ := same_copy R D hx D' hx' h3 (by unfold Entry.g; rw [hxv, hxj, hxv', hxj']; simpa using hG.trans hG'.symm) h2
  cases hx.symm.trans hx'
  obtain rfl := piece_one hP hu hu'
  cases World.name_inj (hi.trans hi'.symm)
  exact ⟨i0, by simp [issueOf, he], by simp [issueOf, he']⟩

/-- **What a product reads was filled.** -/
theorem Takes.filled (R : W.Right) (hc : c < k.nctas) (T : Takes W c p g e) : ∃ e', Fills W c p g e' := by
  have hrc := W.set.rk_lt c
  have hL := (lead_lt W.set c).1
  obtain ⟨m, q, q1, G, hm, hp, ⟨B, hq, -⟩, B1, hq1, -⟩ := T.waited R
  obtain ⟨r, hr, n, hs, hP⟩ := piece_of hp hrc
  have hkm : rk k m.1 = lead (rk k c) := by rw [hm, W.set.rk_bl hc hL]
  -- a wait in the block itself: the multiplying warp's, or its listener's
  obtain ⟨u, q', hu, B', hq'⟩ : ∃ (u : Thread k) (q' : E), u.1.val = c ∧ Back W u (fullAt (g % 8)) q' .acquire q' ∧ W.bars.wait (.full u.1 (g % 8)) (g / 8 + 1) q' := by
    by_cases h : rk k c % 2 = 0
    · exact ⟨m, q, by rw [hm, show lead (rk k c) = rk k c by unfold lead; omega, W.set.bl_rk hc], B, hq⟩
    · obtain ⟨u, q', hu, B', hq', -⟩ := heard_mate R B1 hq1 (Nat.lt_succ_self _) (by rw [hkm]; exact (lead_lt W.set c).2)
      exact ⟨u, q', by rw [hu, hkm, hm, W.set.bl_bl hc hL (by unfold lead; omega), show lead (rk k c) + 1 = rk k c by unfold lead; omega, W.set.bl_rk hc], B', hq'⟩
  obtain ⟨t, i, u', x, i0, sg, z', ds, o, b, X, Y, Z, D, ht, hv, hj, hG, rfl, hx, -⟩ := heard_full R B' hq' (Nat.lt_succ_self _) (r := r) (n := n) (by rw [hu]; exact hs)
  obtain ⟨-, -, v, -, j, -, hxv, hxj, -, -, hP'⟩ := load_step R D hx
  have hG' : v * steps k + j = g := by unfold Entry.g at hG; rwa [hxv, hxj, Nat.add_sub_cancel, Nat.add_sub_cancel] at hG
  have htc : t.1.val = bl k c r := by rw [ht, hu]
  rw [hG', htc, W.set.rk_bl hc hr] at hP'
  obtain ⟨⟨u, hu⟩, ho⟩ := hP hP'
  have hbc : bl k t.1 (rk k c) = c := by rw [htc, W.set.bl_bl hc hr hrc, W.set.bl_rk hc]
  -- the unit that brings the byte
  obtain ⟨-, -, us, hrd, hn, hU⟩ := load_rcd R D hx
  obtain ⟨U, h1, s, g', f, v', z1, rfl, h4, h5, h6, -⟩ := hU u _ hu
  rw [hbc] at h5
  have hiu : (((⟨[us.map fun _ => .issue .bulkMb], us⟩ : Rec).own[0]?).bind (·[u]?)) = some (.issue .bulkMb) := by simp [(List.getElem?_eq_some_iff.1 h1).1]
  obtain ⟨n, b0, h7, h8, h9⟩ : ∃ (n : Nat) (b0 : Access Loc Nat .unit), (us[u]?).bind (·[n]?) = some b0 ∧ sm c p ∈ b0.fp ∧ ∀ (op : Op E .unit) (f : E → Name (Thread k) Loc), op.mapR f = b0.op.mapR (.unit t i u) → Puts op := by
    rcases (h5 (sm c p)).2 (sm_mem.2 ⟨rfl, ho⟩) with h | h
    · refine ⟨1, ⟨g', .copy 0⟩, by simp [h1], h, fun op f h => ?_⟩
      cases op <;> simp [Op.mapR] at h; trivial
    · have hf : f ≠ [] := by rintro rfl; cases h
      refine ⟨3, ⟨f, .write .weak 0⟩, by simp [h1, hf], h, fun op f h => ?_⟩
      cases op <;> simp [Op.mapR] at h
      obtain ⟨rfl, rfl⟩ := h; trivial
  obtain ⟨e', i1, b1, he, hi1, name, hb⟩ := W.units D.ev hrd.rec_ hiu h7
  simp only [Access.mk.injEq] at hb
  have hl : sm c p ∈ b1.fp := by rw [hb.1]; exact h8
  have hput := h9 _ _ hb.2
  have D1 : W.Do t i x 0 (.issue .bulkMb) i1 := ⟨D.tag, hi1⟩
  obtain ⟨u2, r2, h10, h11, ⟨_, _, rfl, -⟩ | ⟨_, rfl⟩ | ⟨h12, -⟩⟩ := load_unit R D1 hx he
  · exact hput.elim
  · exact hput.elim
  obtain ⟨h13, -⟩ := sm_mem.1 (h12 _ hl)
  have hr2 : r2 < 4 := (piece_to hP' hr h10).1
  obtain rfl : r2 = rk k c := by conv_rhs => rw [h13]
                                 exact (W.set.rk_bl t.1.isLt hr2).symm
  exact ⟨e', .mk D1 hx hG h10 h11 hbc he hput hl fun l h => by have := h12 l h; rwa [hbc] at this⟩

/-! ## Who touches a stage -/

theorem mma_rcd (R : W.Right) {s a n : Nat} {b : Bool} (D : W.Do t i x j y e) (hx : x.act = .mma s a b n) : ∃ α β, y = .issue (.mma α β) := by
  obtain ⟨r, n, h, hn⟩ := D.rcd R (by rw [hx]; nofun)
  obtain ⟨m, hd⟩ := h.did
  have hp := h.ptr
  rw [hx] at hd
  generalize W.told t i = q at hd hp; generalize W.told t (i + 1) = q' at hd
  cases hd with
  | mma => rcases j with _ | j <;> rcases n with _ | _ | n <;> simp at hn <;> exact ⟨_, _, hn.symm⟩
  | bad h0 => cases h0
  | loose h => exact (h hp).elim

/-- A meeting's event is at a meeting's place. -/
theorem did_meet {b w l pl m m' : Nat} {a : Act} {q q' : St} {r : Rec} (h : Did k d b w l pl m a q r m' q') (h0 : q.ptr = 0) {st : List (Ev Loc)} (hs : st ∈ r.own) {L : Loc} {o : Offer} {ins : Offers} (hy : .meet L o ins ∈ st) : ∃ a b c, L = .meet a b full c := by
  cases h
  case loose h _ _ _ => exact (h h0).elim
  all_goals
    refine (?_ : ∀ st ∈ _, ∀ y ∈ st, y = Ev.meet L o ins → _) st hs _ hy rfl
    clear hs hy
  all_goals simp only [met, allocLast, handWait, handPut, ptrPut, allocAgain, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, List.forall_mem_map, all_ite, reduceCtorEq, false_imp_iff, implies_true, and_true, true_and, List.not_mem_nil, Ev.meet.injEq]
  all_goals try exact fun h => ⟨_, _, _, h.1.symm⟩

/-- **Only copies and products touch a stage.** -/
theorem touches (R : W.Right) (hi : ¬W.H.IsInit e) (hl : W.H.In e (sm c p)) (hp : 33792 ≤ p) : (∃ g, Fills W c p g e) ∨ ∃ g, Takes W c p g e := by
  have low {c' o n : Nat} (h : sm c p ∈ by_ c' o n) (hn : o + n ≤ 33792) : False := by have := sm_mem.1 h; omega
  have small {t : Thread k} : wp t < 8 ∧ ln t < 32 := ⟨W.set.wp_lt t, ln_lt t⟩
  cases he : W.H.ev e with
  | init l v => exact absurd ⟨l, v, he⟩ hi
  | own t r j y =>
    exfalso
    have hl : sm c p ∈ y.fp := by simpa [Exec.In, Exec.fp, he] using hl
    cases y with
    | acc b =>
      have hl : sm c p ∈ b.fp := hl
      rcases R.acc he with ⟨i, x, rfl, D, h⟩ | ⟨-, -, h | h⟩
      · have ho := off (R.mem D).1
        have ha := at_acts small.1 small.2 (R.mem D).1
        unfold At at ha
        generalize x.act = act at h ho ha
        cases h with
        | meetA | meetW => exact sm_meet (sm_one.1 hl)
        | cluA | cluW => exact sm_cround (sm_one.1 hl)
        | barA | barW => exact sm_bar (sm_one.1 hl)
        | tmem => exact sm_pool (sm_one.1 hl)
        | cells _ _ h => obtain ⟨_, _, _, -, h⟩ := h _ hl; exact sm_cell h
        | hand => exact sm_hand (sm_one.1 hl)
        | ptrPut | ptr => exact low hl (by decide)
        | init | test | query | wait | arrive => exact low hl (by simp only [Off] at ho; omega)
        | answer => exact low hl (by simp only [Off] at ho; unfold respAt; omega)
        | scale _ h => exact given_no h.2 hl
        | stage => exact low hl (by simp only at ha; unfold scaleAt; omega)
        | cols => exact low hl (by simp only at ha; unfold scaleAt; omega)
        | put => exact low hl (by simp only at ha; omega)
      · obtain ⟨_, h⟩ := h _ hl; exact sm_param h
      · exact given_no h hl
    | meet L o ins =>
      obtain ⟨_, _, _, h⟩ : ∃ a b c, L = .meet a b full c := by
        obtain ⟨i, rc, n, rfl, -, hn, ⟨-, -, h⟩ | ⟨x, h⟩ | ⟨x, -, -, -, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩⟩ := R.own he
        · obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hn
          rcases h with h | ⟨st', h, hq⟩
          · rw [h] at h1; cases h1
          · rw [h] at h1; obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? h1); exact (hq _ (List.mem_of_getElem? h2)).elim
        · obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hn
          obtain ⟨_, hd⟩ := h.did
          exact did_meet hd h.ptr (List.mem_of_getElem? h1) (List.mem_of_getElem? h2)
        · cases h; exact ⟨_, _, _, rfl⟩
        · cases h
      exact sm_meet ((sm_one.1 hl).trans h)
    | _ => cases hl
  | unit i0 b =>
    have hl : sm c p ∈ b.fp := by simpa [Exec.In, Exec.fp, he] using hl
    obtain ⟨t, i, x, o, b0, f, D, h, hb, -⟩ := R.unit he
    have hl0 : sm c p ∈ b0.fp := by rw [hb] at hl; exact hl
    have ho := off (R.mem D).1
    have ha := at_acts small.1 small.2 (R.mem D).1
    have hrt := W.set.rk_lt t.1
    unfold At at ha
    generalize hx : x.act = act at h ho ha
    cases h with
    | tcld h => obtain ⟨_, -, h⟩ := List.mem_map.1 h; exact (sm_cell ((sm_one.1 hl0).trans h.symm)).elim
    | askW => exact (low hl0 (by simp only [Off] at ho; unfold respAt; omega)).elim
    | askE => exact (low hl0 (by simp only [Off] at ho; unfold ansAt; omega)).elim
    | loadS h => exact (given_no h hl0).elim
    | loadE => exact (low hl0 (by simp only [Off] at ho; omega)).elim
    | loadW | loadZ =>
      left
      obtain ⟨-, h, -⟩ := load_rcd R D hx; cases h
      obtain ⟨u, r, hu, hi, ⟨_, _, h, h'⟩ | ⟨_, h⟩ | ⟨h, h'⟩⟩ := load_unit R D hx he
      · rw [h] at hl; exact (given_no h' hl).elim
      · rw [h] at hl; exact (low hl (by simp only [Off] at ho; omega)).elim
      · obtain ⟨-, -, _, -, _, -, -, -, -, -, hP⟩ := load_step R D hx
        have hr := (piece_to hP hrt hu).1
        obtain ⟨rfl, -⟩ := sm_mem.1 (h _ hl)
        have hrk := W.set.rk_bl t.1.isLt hr
        exact ⟨_, .mk D hx rfl (by rw [hrk]; exact hu) hi (by rw [hrk]) he h' hl h⟩
    | storeS h => exact (low (h _ hl0) (by simp only at ha; unfold bufAt; omega)).elim
    | storeW h =>
      obtain ⟨_, _, _, _, _, _, h⟩ := h _ hl0
      unfold Arr.at at h
      split at h
      · obtain ⟨_, _, _, _, h⟩ := KLaunch.allocLoc_heap h; rw [sm_eq] at h; cases h
      · cases h
    | mmaS hh h =>
      right
      obtain ⟨_, _, h'⟩ := mma_rcd R D hx; cases h'
      have hc := (h _ hl0).elim (fun h => (sm_mem.1 h).1) fun h => (sm_mem.1 h).1
      rw [← hc] at h
      exact ⟨_, .mk D hx rfl hh hc.symm (by rw [he, hb]; rfl) hl0 h⟩
    | mmaA | mmaW => exact (sm_acc hl0).elim
    | commit => exact (low hl0 (by simp only [Off] at ho; omega)).elim

/-! ## What is copied are numbers -/

/-- Nobody writes what the host gave. -/
theorem given_num (R : W.Right) {w : E} {l : Loc} (hw : W.H.Writes w) (hl : W.H.In w l) (hg : Given k d l) : ∃ n, W.H.wv w = .num n := by
  obtain ⟨⟨a, o, rfl⟩, ⟨n, hn⟩, hout⟩ := hg
  have no {c q n : Nat} : Loc.heap a o ∉ by_ c q n := fun h => by obtain ⟨_, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h
  cases he : W.H.ev w with
  | init l v =>
    obtain rfl : Loc.heap a o = l := by simpa [Exec.In, Exec.fp, he] using hl
    exact ⟨n, (W.init_val ⟨_, _, he⟩ (by simp [Exec.In, Exec.fp, he])).trans hn⟩
  | own t r j y =>
    exfalso
    cases y with
    | acc b =>
      have hl : Loc.heap a o ∈ (Ev.acc b).fp := by simpa [Exec.In, Exec.fp, he] using hl
      have hl : Loc.heap a o ∈ b.fp := hl
      have hw : b.op.writes = true := by
        obtain ⟨_, op⟩ := b; cases op <;> simp_all [Exec.Writes, acc?, Op.mapR, Op.writes]
      rcases R.acc he with ⟨i, x, rfl, D, h⟩ | ⟨⟨_, h⟩, -⟩
      · generalize x.act = act at h
        cases h with
        | cells _ _ h => obtain ⟨_, _, _, -, h⟩ := h _ hl; cases h
        | scale => cases hw
        | meetA | meetW | cluA | cluW | barA | barW | tmem | hand => cases List.mem_singleton.1 hl
        | _ => exact no hl
      · rw [h] at hw; cases hw
    | _ => simp [Exec.Writes, he, acc?] at hw
  | unit i0 b =>
    exfalso
    have hl : Loc.heap a o ∈ b.fp := by simpa [Exec.In, Exec.fp, he] using hl
    obtain ⟨t, i, x, o1, b0, f, D, h, rfl, -⟩ := R.unit he
    have hw : b0.op.writes = true := by
      obtain ⟨_, op⟩ := b0; cases op <;> simp_all [Exec.Writes, acc?, Op.mapR, Op.writes]
    generalize x.act = act at h
    cases h with
    | tcld | loadS | storeS | mmaS | mmaA => cases hw
    | loadW _ h | loadZ _ h => exact no (h _ hl)
    | storeW h =>
      obtain ⟨q1, h1, q0, h0, e1, h2, h⟩ := h _ hl
      unfold Arr.at at h
      split at h
      · rename_i hin
        refine hout _ ?_ h
        simp only [Arr.elem, Arr.wide, Arr.lines, Arr.size] at hin ⊢
        obtain ⟨h3, h4, -⟩ := hin
        have h5 := Nat.mul_le_mul_left (N k) (Nat.succ_le_of_lt h4)
        rw [Nat.mul_succ] at h5
        rw [Nat.mul_comm (M k)]; omega
      · cases h
    | mmaW => obtain ⟨_, _, _, _, h⟩ := mem_acc.1 hl; cases h
    | _ => exact no hl

theorem Fills.num (R : W.Right) (F : Fills W c p g e) : ∃ n, W.H.wv e = .num n := by
  obtain @⟨t, i, u, x, i0, ds, o, o', b, X, Y, Z, ⟨fp, op⟩, D, hx, -, -, -, -, he, ho, -, -⟩ := F
  cases op with
  | copy q =>
    obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := R.unit he
    obtain ⟨s, v, hq⟩ := h q rfl
    have hr : W.H.Reads q := by simp [Exec.Reads, acc?, hq, Op.reads]
    rw [show W.H.wv e = W.H.rv q by simp [Exec.wv, he, acc?]]
    refine (W.ha.wf.rv_wf q hr).number fun w l h => ?_
    obtain ⟨hw, -, hwl, hql⟩ := W.ha.wf.rf_wf _ _ _ h
    obtain ⟨_, _, _, _, ⟨_, _, h1, h2⟩ | ⟨_, h1⟩ | ⟨-, h1⟩⟩ := load_unit R D hx hq
    · cases h1
      obtain ⟨n, hn⟩ := given_num R hw hwl (h2 l (by simpa [Exec.In, Exec.fp, hq] using hql))
      rw [hn]; rfl
    · cases h1
    · cases h1
  | write s n => exact ⟨n, by simp [Exec.wv, he, acc?]⟩
  | _ => cases ho

theorem Fills.data (F : Fills W c p g e) : W.H.Data e ∧ W.H.Writes e ∧ ¬W.H.Reads e := by
  obtain @⟨t, i, u, x, i0, ds, o, o', b, X, Y, Z, ⟨fp, op⟩, D, hx, -, -, -, -, he, ho, -, -⟩ := F
  have h1 := ho.ops
  refine ⟨?_, by simpa [Exec.Writes, acc?, he] using h1.2.2.2, by simp [Exec.Reads, acc?, he, h1.2.2.1]⟩
  cases op with
  | copy => exact .copy he
  | write s => cases s <;> [exact .unit_write he; cases ho]
  | _ => cases ho
theorem Takes.data (T : Takes W c p g e) : W.H.Data e ∧ ¬W.H.Writes e := by
  obtain ⟨-, -, -, -, -, he, -, -⟩ := T
  exact ⟨.unit_read he, by simp [Exec.Writes, acc?, he, Op.writes]⟩

end Stg

open Stg in
/-- **The bytes of the eight stages**: filling after filling, the products of each between. -/
theorem held_stages (R : W.Right) (hc : c < k.nctas) (hp : 33792 ≤ p) : Held W.H (sm c p) W.Done := by
  have mod {g : Nat} : g % 8 < 8 := Nat.mod_lt _ (by decide)
  refine held_of_plain (T := fun e => (∃ g, Fills W c p g e) ∨ ∃ g, Takes W c p g e) W.ha (fun hi hl => touches R hi hl hp) ?_ (fun hi hl => by rw [W.init_sm hi hl]; rfl) ?_ ?_ ?_ ?_
  · rintro e (⟨g, F⟩ | ⟨g, T⟩)
    · obtain ⟨-, -, -, -, -, -, he, -, hl, -⟩ := F; simpa [Exec.In, Exec.fp, he] using hl
    · obtain ⟨-, -, -, -, -, he, hl, -⟩ := T; simpa [Exec.In, Exec.fp, he] using hl
  · rintro e (⟨g, F⟩ | ⟨g, T⟩) <;> [exact F.data.1; exact T.data.1]
  · rintro e (⟨g, F⟩ | ⟨g, T⟩) hw <;> [exact F.num R; exact (T.data.2 hw).elim]
  · rintro a b (⟨g, F⟩ | ⟨g, T⟩) hb hw hne hu
    swap; · exact (T.data.2 hw).elim
    rcases hb with ⟨g', F'⟩ | ⟨g', T'⟩
    · have hs := (F.of R).inj (F'.of R) mod mod
      rcases Nat.lt_trichotomy g g' with h | rfl | h
      · exact .inl (refill R F F' h hs)
      · exact (hu (F.same R F')).elim
      · exact .inr (refill R F' F h hs.symm)
    · have hs := (F.of R).inj (T'.of R) mod mod
      rcases Nat.lt_or_ge g' g with h | h
      · exact .inr (T'.fills R F h hs.symm)
      · exact .inl (F.takes R hc T' h hs)
  · rintro e (⟨g, F⟩ | ⟨g, T⟩) hr
    · exact (F.data.2.2 hr).elim
    obtain ⟨e', F⟩ := T.filled R hc
    have h := F.takes R hc T le_rfl rfl
    exact ⟨e', .inl ⟨g, F⟩, F.data.2.1, (by rintro rfl; exact F.data.2.2 hr), h⟩

end Lachesis.GemmListener
