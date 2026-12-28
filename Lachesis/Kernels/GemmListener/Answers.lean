import Kernels.GemmListener.AnswersBase
import Kernels.GemmListener.AnswersList

/-! # The answers' slots, use after use

Request `v` writes slot `v % 2` of each block and signals there; whoever waits for it reads the slot, and gives it back behind two fences; request `v + 2` is made when all have.
-/

namespace Lachesis.GemmListener.Ans
open Front Exec

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t u : Thread k} {i i' j v v' s : Nat} {x : Entry} {y : Ev Loc} {e i0 : E}

/-- A request's record: four issues, and a unit for each block. -/
theorem rcd_ask (R : W.Right) (D : W.Do t i x j y e) (hx : x.act = .ask s) : ∃ (n : Nat) (z : Nat → Val), j = 0 ∧ y = .issue (.tryCancel n) ∧
    W.Rcd t i x ⟨[(List.range 4).map fun _ => .issue (.tryCancel n)], (List.range 4).map fun r => [⟨by_ (bl k t.1 r) (respAt s) 16, .write .weak n⟩, .signal (mb (bl k t.1 r) (ansAt s)) (.mb 0 (-16)) (z r)]⟩ := by
  obtain ⟨r, n, h, hn⟩ := D.rcd R (by rw [hx]; nofun)
  obtain ⟨m, hd⟩ := h.did
  rw [hx] at hd
  generalize W.told t i = q at hd; generalize W.told t (i + 1) = q' at hd
  cases hd with
  | @ask _ _ n z =>
    obtain rfl : j = 0 := by rcases j with _ | j <;> simp at hn ⊢
    refine ⟨n, z, rfl, ?_, h⟩
    simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hn
    obtain ⟨_, _, h⟩ := hn; exact h.symm
  | bad h0 => cases h0
  | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h

/-- What a request's unit does. -/
theorem ask_unit (R : W.Right) (D : W.Do t i x 0 y i0) (hx : x.act = .ask s) {b : Access Loc E .unit} (he : W.H.ev e = .unit i0 b) : ∃ r < 4, ∃ n, y = .issue (.tryCancel n) ∧ W.name i0 = .own t i 0 r ∧
    (b = ⟨by_ (bl k t.1 r) (respAt s) 16, .write .weak n⟩ ∨ ∃ z, b = .signal (mb (bl k t.1 r) (ansAt s)) (.mb 0 (-16)) z) := by
  obtain ⟨n, z, -, rfl, h⟩ := rcd_ask R D hx
  obtain ⟨t', i', x', r, u, c, b0, h', hi0, hi, -, ⟨m, hb⟩, -, hf, ho⟩ := World.unit_ R he; have D' : W.Do _ _ _ _ _ _ := ⟨h'.tag, hi0⟩
  obtain ⟨rfl, hr, -⟩ := Event.own.inj (D.ev.symm.trans D'.ev)
  obtain ⟨-, rfl⟩ := Prod.mk.inj hr
  cases h.rec_.symm.trans h'.rec_
  have hu : u < 4 := by
    by_contra hn
    simp [List.getElem?_eq_none (show (List.range 4).length ≤ u by simpa using hn)] at hb
  refine ⟨u, hu, n, rfl, hi, ?_⟩
  simp only [List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.bind_some] at hb
  obtain ⟨fp, op⟩ := b
  rcases m with _ | _ | m <;> simp at hb <;> subst hb
  · left; simp only at hf ho; subst hf
    cases op <;> simp [Op.mapR] at ho
    obtain ⟨rfl, rfl⟩ := ho; rfl
  · right; simp only [Access.signal] at hf ho; subst hf
    cases op <;> simp [Op.mapR] at ho
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ho; exact ⟨_, rfl⟩

/-- The write of a request's unit into a block is there. -/
theorem ask_write (R : W.Right) {n r : Nat} (D : W.Do t i x 0 (.issue (.tryCancel n)) i0) (hx : x.act = .ask s) (hr : r < 4) (hi : W.name i0 = .own t i 0 r) :
    ∃ w, W.H.ev w = .unit i0 ⟨by_ (bl k t.1 r) (respAt s) 16, .write .weak n⟩ := by
  obtain ⟨n', z, -, hn, h⟩ := rcd_ask R D hx
  cases hn
  obtain ⟨w, i1, b, hw, h1, name, hb⟩ := W.units D.ev h.rec_ (u := r) (n := 0) (by simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_range hr, Option.map_some]) (b := ⟨by_ (bl k t.1 r) (respAt s) 16, .write .weak n⟩) (by simp [List.getElem?_range hr])
  obtain ⟨r', hr', n', hn, hi', h2 | ⟨_, h2⟩⟩ := ask_unit R ⟨D.tag, h1⟩ hx hw
  · cases hn
    subst h2
    simp only [Access.mk.injEq] at hb
    have h3 := by_inj (by decide) hb.1
    obtain rfl : r' = r := by rw [← W.set.rk_bl t.1.isLt hr', h3, W.set.rk_bl t.1.isLt hr]
    cases World.name_inj (hi.trans hi'.symm)
    exact ⟨w, hw⟩
  · subst h2; simp [Access.signal, Op.mapR] at hb

/-- **Whoever waits for answer `v'` has heard the signals of the requests before it that filled the same slot, and of its own.** -/
theorem heard_ans (R : W.Right) {c : Cond} {z : Val} {q : E} (D : W.Do u i x j (.acc ⟨mb u.1 (ansAt (v % 2)), .read (.strong .acquire .cta) (.wait c) z⟩) q) (hx : x.v = v' + 1) (hv : v ≤ v') (hp : v % 2 = v' % 2) :
    ∃ (t : Thread k) (i' n : Nat) (i0 sg : E) (z : Val), W.Do t i' (askE v) 0 (.issue (.tryCancel n)) i0 ∧ wp t = 1 ∧ t.1.val = bl k u.1 0 ∧ W.name i0 = .own t i' 0 (rk k u.1) ∧
      W.H.ev sg = .unit i0 (.signal (mb u.1 (ansAt (v % 2))) (.mb 0 (-16)) z) ∧ W.H.BasePath sg q ∧ W.H.Obs sg q := by
  have hq : W.bars.wait (.ans u.1 (v % 2)) (v' / 2 + 1) q := ⟨⟨u.1.isLt, by omega⟩, u, i, x, j, _, _, _, D, rfl, by omega, by omega⟩
  obtain ⟨sg, ⟨-, -, t, i', x', i0, hs, hh⟩, -, ho⟩ := (((W.rules R).good W.ha q).wait hq).reached (v / 2) (by omega) 1 (show 1 < 2 by decide)
  obtain ⟨hn, hr, hw, h0, hv', ⟨h, -⟩ | ⟨-, ha⟩⟩ := hs
  · cases h
  have hup : (Wd.mode k (.ans u.1 (v % 2))).upd 1 = .mb 0 (-16) := rfl
  have ht : t.1.val = bl k u.1 0 := by rw [← W.set.bl_rk t.1.isLt, hr]; exact hn
  rw [hup] at hh
  cases hh with
  | own D' => obtain ⟨_, _, _, h, -⟩ := rcd_ask R D' ha; cases h
  | @unit _ z' _ _ D' he =>
    have hy := only (R.mem D').1
    unfold Only at hy; rw [ha] at hy
    obtain ⟨-, -, v1, -, rfl⟩ := hy
    obtain rfl : v1 = v := by simp only [askE] at hv' h0; omega
    obtain ⟨r, hr4, n, h1, h2, h3 | ⟨z, h3⟩⟩ := ask_unit R D' ha he
    · simp [Access.signal] at h3
    cases h1
    have hc : u.1.val = bl k t.1 r := by_inj (by decide) (congrArg Access.fp h3 :)
    have hrk : rk k u.1 = r := by rw [hc, W.set.rk_bl t.1.isLt hr4]
    have hsg : W.H.ctaOf sg = u.1 := by
      have h5 : mb u.1 (ansAt (v1 % 2)) = sm u.1 (ansAt (v1 % 2)) :: (mb u.1 (ansAt (v1 % 2))).tail := by simp [by_, List.range_succ_eq_map]
      simp only [ctaOf, thOf, he, D'.ev, Access.signal, Wd.place]
      rw [h5, List.find?_cons_of_pos (by simp [W.sp_sm])]
      simp [W.sp_sm]
    have ms : W.H.MorallyStrong sg q := ⟨.inr ⟨by simp [ScopeIncludes, scope?, acc?, he, Access.signal, Op.scope?, cluOf, hsg, W.cta_own D.ev], by simp [ScopeIncludes, scope?, acc?, D.ev, Op.mapR, Op.scope?, hsg, W.cta_own D.ev]⟩, by
      rw [proxy_own D.ev]; simp [Exec.proxy, he, Access.signal, Op.obj, Op.operand?, Upd.obj], fun _ _ => ⟨fun l => by simp [Exec.In, Exec.fp, he, D.ev, Access.signal, Ev.fp, Wd.place], .inl (by simp [Exec.address, he, D.ev])⟩⟩
    have hs := ho ms
    refine ⟨t, i', n, i0, sg, z', D', hw, ht, by rw [hrk]; exact h2, he, ?_, hs⟩
    refine (Sync.of_obs hs (by simp [rel, acc?, he, Access.signal, Op.rel]) (heads_own D.ev rfl fun _ => rfl) (by simp [acq, acc?, D.ev, Op.mapR, Op.acq]) ?_ ?_).base ?_ (not_restrictedFence_acc D.ev)
    · exact ms
    · rintro rfl; rw [D.ev] at he; cases he
    · rintro ⟨_, _, _, _, h⟩; rw [he] at h; cases h

/-! ## All have read before the slot is written again -/

theorem back_rng (v : Nat) : 224 ≤ backAt (v % 2) ∧ backAt (v % 2) < 240 := by unfold backAt; omega
theorem rcd_back (R : W.Right) {o tx : Nat} {wr : Wr} {sc : Scope} {r : Nat} (D : W.Do t i x j y e) (hx : x.act = .arrive r o tx wr sc) : j = 0 ∧ ∃ z, y = .acc ⟨mb (bl k t.1 r) o, .rmw (.strong (.relaxed, wr) sc) (.mb 1 (tx : Nat)) (some .ret) z⟩ := by
  obtain ⟨r, n, h, hn⟩ := D.rcd R (by rw [hx]; nofun)
  obtain ⟨m, hd⟩ := h.did
  rw [hx] at hd
  generalize W.told t i = q at hd; generalize W.told t (i + 1) = q' at hd
  cases hd with
  | arrive => rcases j with _ | j <;> rcases n with _ | n <;> simp at hn; exact ⟨rfl, _, hn.symm⟩
  | bad h0 => cases h0
  | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h

/-- **A slot is written again only when all have given it back**: whatever touches only the shared memory of a reader's block, and has come to that reader's proxy fence behind its load of answer `v`, goes on to the request for a later answer in the same slot. -/
theorem turn (R : W.Right) {c : AsyncOp} (D : W.Do t i (askE v') 0 (.issue c) i0) (hu : World.clu u = World.clu t) (h : Reads k u.1 (wp u) (ln u) (el u)) (hv : v + 2 ≤ v') (hp : v % 2 = v' % 2) :
    ∃ i' g, W.Do u i' (readE k u.1 (wp u) v 2 (.fence (.proxy (.sp .shared)))) 0 (.fence (.proxy (.sp .shared))) g ∧
      ∀ z, W.H.IsMemOp z → (∀ l, W.H.In z l → W.H.space l = .shared ∧ W.H.home l = u.1.val) → W.H.Along z g i0 := by
  obtain ⟨hm, hd⟩ := R.mem D
  obtain ⟨hw, hr, v1, hv1, h1⟩ : wp t = 1 ∧ rk k t.1 = 0 ∧ ∃ v < W.sq (World.clu t), askE v' = askE v := only hm
  obtain rfl : v' = v1 := by simpa [askE] using congrArg Entry.v h1
  clear h1
  have ht : t.1.val = World.clu t := by rw [← W.set.bl_rk t.1.isLt, hr]; rfl
  have hin : ∀ x ∈ _, x ∈ W.prog t := fun x hx => by unfold World.prog; rw [hw]; exact asks_mem hr hv1 x hx
  -- the asker's wait and its fence
  obtain ⟨iq, rq, hiq, Oq⟩ := R.past D (hin _ (.head _)) nofun (.inr ⟨rfl, .inr ⟨rfl, show 740 < 757 by decide⟩⟩)
  obtain ⟨zq, q, Dq⟩ := Oq.wait rfl
  obtain ⟨iA, rA, hiA, OA⟩ := R.past D (hin _ (.tail _ (.head _))) nofun (.inr ⟨rfl, .inr ⟨rfl, show 741 < 757 by decide⟩⟩)
  obtain ⟨A, DA⟩ := OA.fence rfl
  have hqA : iq < iA := (R.order Dq DA).2 (.inr ⟨rfl, .inr ⟨rfl, show 740 < 741 by decide⟩⟩)
  -- the reader's arrival
  have hq : W.bars.wait (.back t.1 (v' % 2)) (v' / 2) q := ⟨⟨t.1.isLt, hr, by omega⟩, t, iq, _, _, _, _, _, Dq, rfl, hw, by simp, by simp; omega⟩
  have hlu : ln u < 32 := Nat.mod_lt _ (by decide)
  have h8 (t : Thread k) : wp t < 8 := W.set.wp_lt t
  obtain ⟨a, ⟨-, -, u', ia, x, ia0, ⟨hn, h0, hxv, hps, wr, sc, ha⟩, hh⟩, -, ho⟩ := (((W.rules R).good W.ha q).wait hq).reached (v / 2) (by omega)
    (Wd.readAt (rk k u.1) (wp u) (ln u)) (by
      have := W.set.rk_lt u.1; have := h8 u
      unfold Reads at h
      change _ < 802 + 0; unfold Wd.readAt; split_ifs <;> omega)
  have hnear : bl k u'.1 0 = bl k u.1 0 := hn.trans hu.symm
  obtain ⟨z, Da⟩ : ∃ z, W.Do u ia (readE k u.1 (wp u) v 4 (.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster)) 0 (.acc ⟨mb t.1 (backAt (v' % 2)), .rmw (.strong (.relaxed, .relaxed) .cluster) (.mb 1 0) (some .ret) z⟩) a := by
    generalize (W.bars.mode (.back t.1 (v' % 2))).upd _ = up at hh
    cases hh with
    | unit D' he => obtain ⟨-, _, h⟩ := rcd_back R D' ha; cases h
    | own D' =>
      obtain ⟨rfl, z, hz⟩ := rcd_back R D' ha
      have hy := only (R.mem D').1
      unfold Only at hy; rw [ha] at hy
      obtain ⟨h3, v2, -, rfl⟩ := hy rfl (back_rng v').1 (back_rng v').2
      have h4 : v2 + 1 - 1 = 2 * (v / 2) + v' % 2 := hxv
      obtain rfl : v2 = v := by clear * - h4 hp; omega
      obtain ⟨e1, e2, e3⟩ := seat_inj hlu (Nat.mod_lt _ (by decide)) (W.set.rk_lt u.1) (W.set.rk_lt u'.1) (h8 u) (h8 u') h.1 h3.1 (fun e => (h.2 e).1) (fun e => (h3.2 e).1) hps
      have e4 : u'.1.val = u.1.val := by
        rw [← W.set.bl_rk u'.1.isLt, ← W.set.bl_rk u.1.isLt, ← e1, ← W.set.bl_bl u'.1.isLt (r := 0) (by decide) (W.set.rk_lt _), hnear, W.set.bl_bl u.1.isLt (by decide) (W.set.rk_lt _)]
      obtain rfl : u' = u := thread_ext e4 e2.symm (by
        by_cases hw3 : wp u = 3
        · rw [(h.2 hw3).2, (h3.2 (e2 ▸ hw3)).2, el, el, e4, e2]
        · exact (e3 hw3).symm)
      obtain ⟨-, -, -, rfl, rfl⟩ := Act.arrive.inj ha
      refine ⟨z, D'.tag, ?_⟩
      rw [D'.ev, hz]
      have : bl k u'.1 0 = t.1 := hu.trans ht.symm
      rw [this]; rfl
  -- its two fences
  have hv2 : v < W.sq (World.clu u) := by rw [hu]; omega
  have hrd : ∀ x ∈ _, x ∈ W.prog u := reads_mem (l := ln u) (W := el u) (a := W.ans (World.clu u)) h hv2
  have hln : line5 (wp u) 2 < line5 (wp u) 3 ∧ line5 (wp u) 3 < line5 (wp u) 4 := by unfold line5; split <;> [skip; split <;> [skip; split <;> [skip; split]]] <;> decide
  obtain ⟨iF, rF, hiF, OF⟩ := R.past Da (hrd _ (.tail _ (.tail _ (.tail _ (.head _))))) nofun (.inr ⟨rfl, .inr ⟨rfl, hln.2⟩⟩)
  obtain ⟨F, DF⟩ := OF.fence rfl
  obtain ⟨ig, rg, hig, Og⟩ := R.past DF (hrd _ (.tail _ (.tail _ (.head _)))) nofun (.inr ⟨rfl, .inr ⟨rfl, hln.1⟩⟩)
  obtain ⟨g, Dg⟩ := Og.fence rfl
  have hcl : World.clu u = World.clu t := hu
  have ms : W.H.MorallyStrong a q := .of_acc Da.ev Dq.ev (.inr ⟨by simp [ScopeIncludes, scope?, acc?, Da.ev, Op.mapR, Op.scope?, W.clu_own Da.ev, W.clu_own Dq.ev, hcl], by simp [ScopeIncludes, scope?, acc?, Dq.ev, Op.mapR, Op.scope?, W.clu_own Da.ev, W.clu_own Dq.ev, hcl]⟩)
  obtain ⟨n, -, -, hc, -⟩ := rcd_ask R D rfl
  cases hc
  refine ⟨ig, g, Dg, fun z hz hl => ((W.path Dg.ev DF.ev (.inl hig)).along z).trans ((fences W.set W.he DF.ev DA.ev (released W.he DF.ev Da.ev hiF ?_) Dq.ev hqA ?_ (heads_own Dq.ev rfl fun _ => rfl) (ho ms) hu hz hl).trans ((W.path DA.ev D.ev (.inl hiA)).along z))⟩
  · simp [strong, scope?, acc?, Da.ev, Op.mapR, Op.scope?]
  · simp [strong, scope?, acc?, Dq.ev, Op.mapR, Op.scope?]

end Lachesis.GemmListener.Ans
