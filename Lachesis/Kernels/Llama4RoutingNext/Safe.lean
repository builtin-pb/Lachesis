import Kernels.Llama4RoutingNext.Order
import Kernels.Llama4RoutingNext.Bar
import Proofs.Kit.ByLocation
import Proofs.Kit.Warp.Protect

/-! # Every admitted execution is free of races and of faults -/

namespace Lachesis.Llama4RoutingNext
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E}
  {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {F' : Thread k → List Entry}

theorem Setup.init_par (h : Setup k d) (b : Nat) : ∃ n, k.init d (.byte parameter.name none b) = .num n :=
  ⟨_, KLaunch.init_arg h.admits (by simp [h.params]) (show d.params[0]? = some parameter by rw [h.params]; rfl) b⟩

/-- A number was there before the launch at each byte of the counts and of the active tokens' ids. -/
theorem Setup.init_word (h : Setup k d) {x : Arr} {i : Nat} {l : Loc} (hx : x = .counts ∨ x = .packed ∧ i < active k) (hs : (Spot.gl x i).Has k l) : ∃ n, k.init d l = .num n := by
  obtain ⟨h0, hi, hl⟩ := hs
  obtain ⟨j, hj, hl⟩ := mem_gl hl
  rcases hx with rfl | ⟨rfl, hi'⟩
  · change i < 2 * experts k at hi
    by_cases h1 : i < experts k
    · exact ⟨_, KLaunch.Holds.init h.admits (h.host.counts i h1).1 hj hl⟩
    · have := (h.host.counts (i - experts k) (by omega)).2
      rw [show experts k + (i - experts k) = i by omega] at this
      exact ⟨_, KLaunch.Holds.init h.admits this hj hl⟩
  · exact ⟨_, KLaunch.Holds.init h.admits (packed_word h hi').1 hj hl⟩

namespace World
variable (W : World k d runs G A ts F') {t t' : Thread k} {i i' it it' c q q' p z j : Nat} {s : Spot} {fp fp' : Fp} {o o' : Op Empty .thread} {e a b : E} {l : Loc} {x : Entry} {as : List Nat}
include W

/-- A store of an earlier round, as a cause. -/
theorem before {n} (hx : x ∈ trace k (active k) t' (A t')) (hi : x.item = .act (.st fp n) as) (hg : (ts t')[i']? = some (.did x.label)) (hc : t'.1 = t.1) (hlt : x.ph < rnd (runs t) i)
    (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp', o⟩)) (ha : Acc k A ts t i fp' o) (hl : l ∈ fp) : ∃ y, G.Writes y ∧ G.In y l ∧ ¬G.IsInit y ∧ y ≠ e ∧ G.Cause y e := by
  obtain ⟨y, hy⟩ := W.ran_st hx hi hg
  have hr := W.round_of hx (.inl hg)
  refine ⟨y, by simp [Exec.Writes, Exec.acc?, hy, Op.writes], by simpa [Exec.In, Exec.fp, hy, Ev.fp] using hl, (by intro ⟨_, _, h⟩; rw [hy] at h; cases h), ?_, W.cause_round hy he hc (by omega) (.st hx hi hg) ha⟩
  rintro rfl
  rw [hy] at he
  simp only [Event.own.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := he
  omega

/-- **What is read was there before the launch, or has been stored.** -/
theorem source (hu : Use k runs A ts t i s fp o) (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, o⟩)) (ha : Acc k A ts t i fp o) (hr : o.reads = true) (hl : l ∈ fp) (hs : s.Has k l) :
    (∃ n, k.init d l = .num n) ∨ ∃ y, G.Writes y ∧ G.In y l ∧ ¬G.IsInit y ∧ y ≠ e ∧ G.Cause y e := by
  have ht := W.set.tid t
  cases hu with
  | par hne h => obtain ⟨b, rfl⟩ := h l hl; exact .inl (W.set.init_par b)
  | count | add => exact .inl (W.set.init_word (.inl rfl) hs)
  | half _ _ hk => exact .inl (W.set.init_word (.inr ⟨rfl, hk⟩) hs)
  | @temp j v hj r g hv =>
    obtain ⟨u, hu1, hu2⟩ : ∃ u : Thread k, u.1 = t.1 ∧ u.2.val = 32 * j + 31 := ⟨W.set.at t (u := 32 * j + 31) (by omega), rfl, rfl⟩
    have hy : (⟨7, 0, 6, .act (.st (sh tempVar u.1 (u.2 / 32)) (part k u.2 (A u) 5 % 2 ^ 32)) (A u 7)⟩ : Entry) ∈ trace k (active k) u (A u) := trace_head (by simp [headE, hu2])
    obtain ⟨i', hi'⟩ := W.done_by hu1 (m := 0) (by rw [r]; exact Nat.one_pos) hy rfl le_rfl
    have hq : u.2.val / 32 = j := by omega
    rw [hq, hu1] at hy
    exact .inr (W.before hy rfl hi' hu1 (by rw [r]; exact Nat.one_pos) he ha hl)
  | @tick it q v hb hq hk hL r g hv =>
    have hE : ex k A t it q < experts k := by have := W.set.host.locals_; have := hL.2; omega
    obtain ⟨S, hS⟩ := W.fin_of (Q := IsTick runs G A ts t.1 it (ex k A t it q)) fun a ⟨t, i, q, _, _, _, _, _, _, _, v, h, _⟩ => ⟨t, _, _, _, h⟩
    obtain ⟨u, x, as, iu, hu1, hu2, hx, hxi, hxl, hxp, hgu⟩ := W.clear_ran hS hb hE rfl (t' := t) (i' := i) (by omega)
    rw [← hxl] at hgu
    exact .inr (W.before hx hxi hgu (Fin.ext hu1) (by omega) he ha hl)
  | @sum it v hb hE r g hv =>
    obtain ⟨S, hS⟩ := W.fin_of (Q := IsTick runs G A ts t.1 it t.2) fun a ⟨t, i, q, _, _, _, _, _, _, _, v, h, _⟩ => ⟨t, _, _, _, h⟩
    obtain ⟨u, x, as, iu, hu1, hu2, hx, hxi, hxl, hxp, hgu⟩ := W.clear_ran hS hb hE rfl (t' := t) (i' := i) (by omega)
    rw [← hxl] at hgu
    exact .inr (W.before hx hxi hgu (Fin.ext hu1) (by omega) he ha hl)
  | @getOff it v hb hE r g hv =>
    have hy : (⟨10, 1, 7, .act (.st (sh offsetVar t.1 t.2) (off k t.2 (A t) * tile k % 2 ^ 32)) (A t 10)⟩ : Entry) ∈ trace k (active k) t (A t) := trace_head (by simp [headE, hE])
    obtain ⟨j, -, hj⟩ := (W.path t).past trace_up g rfl hy rfl (by simp only [base]; omega)
    exact .inr (W.before hy rfl hj rfl (by rw [r]; simp only [Z]; omega) he ha hl)
  | @getTile it q v hb hq hk hL r g hv =>
    have hE : ex k A t it q < experts k := by have := W.set.host.locals_; have := hL.2; omega
    have hE' := W.set.host.experts_
    obtain ⟨u, hu1, hu2⟩ : ∃ u : Thread k, u.1 = t.1 ∧ u.2.val = ex k A t it q := ⟨W.set.at t (u := ex k A t it q) (by omega), rfl, rfl⟩
    obtain ⟨m, -, -, -, hy⟩ := tally_in (t := u) (it := it) W.set (A u) (by rw [hu1]; exact hb) (by rw [hu2]; exact hE)
    obtain ⟨i', hi'⟩ := W.done_by hu1 (m := Z u.1 it + 2) (by rw [r, hu1]; omega) hy rfl le_rfl
    exact .inr (W.before hy rfl hi' hu1 (by rw [r, hu1]; simp only; omega) he ha (by rw [hu1, hu2]; exact hl))
  | _ => cases hr

/-- **An addition reads a number.** -/
theorem atom_num (hu : Use k runs A ts t i s fp o) (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, o⟩)) (ha : Acc k A ts t i fp o) {n v} (ho : o = plusOp n v) : ∃ m, v = .num m := by
  cases hu with
  | @tick it q v' hb hq hk hL r g hv =>
    obtain ⟨-, rfl⟩ : _ ∧ v' = v := by simpa [plusOp] using ho
    obtain ⟨S, hS⟩ := W.fin_of (Q := IsTick runs G A ts t.1 it (ex k A t it q)) fun a ⟨t, i, q, _, _, _, _, _, _, _, v, h, _⟩ => ⟨t, _, _, _, h⟩
    have := (W.tick_tally hS hb).value W.ha e ((hS e).2 ⟨t, i, q, rfl, hq, hk, hL, rfl, g, r, _, he, ha⟩)
    exact ⟨_, by simpa [Exec.rv, he, Exec.acc?, Op.rv?] using this⟩
  | @add it v' hb hE r g hv =>
    obtain ⟨-, rfl⟩ : _ ∧ v' = v := by simpa [plusOp] using ho
    obtain ⟨S, hS⟩ := W.fin_of (Q := IsAdd runs G A ts t.2) fun a ⟨t, i, it, _, _, _, _, _, v, h, _⟩ => ⟨t, _, _, _, h⟩
    have := (W.add_tally hS hE).value W.ha e ((hS e).2 ⟨t, i, it, rfl, hE, hb, g, r, _, he, ha⟩)
    exact ⟨_, by simpa [Exec.rv, he, Exec.acc?, Op.rv?] using this⟩
  | _ => simp [plusOp] at ho

/-- The three kinds of access. -/
theorem kinds (hu : Use k runs A ts t i s fp o) : (∃ v, o = .read .weak .ret v) ∨ (∃ n, o = .write .weak n) ∨ ∃ n v, o = plusOp n v := by
  cases hu <;> first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, _, rfl⟩)

/-- **What is written is a number.** -/
theorem writes_num (hu : Use k runs A ts t i s fp o) (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, o⟩)) (ha : Acc k A ts t i fp o) (hw : G.Writes e) : ∃ n, G.wv e = .num n := by
  rcases W.kinds hu with ⟨v, rfl⟩ | ⟨n, rfl⟩ | ⟨n, v, rfl⟩
  · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw
  · exact ⟨n, by simp [Exec.wv, he, Exec.acc?]⟩
  · obtain ⟨m, rfl⟩ := W.atom_num hu he ha rfl
    exact ⟨_, by simp [Exec.wv, he, Exec.acc?, plusOp, Upd.eval]; rfl⟩

/-- **The accesses of a byte are in order.** -/
theorem in_order (hu : Use k runs A ts t i s fp o) (he : G.ev a = .own t (t, i) 0 (.acc ⟨fp, o⟩)) (ha : Acc k A ts t i fp o) (hu' : Use k runs A ts t' i' s fp' o') (he' : G.ev b = .own t' (t', i') 0 (.acc ⟨fp', o'⟩))
    (ha' : Acc k A ts t' i' fp' o') (hw : o.writes = true) : G.AtomicWith a b ∨ G.Cause a b ∨ G.Cause b a := by
  rcases W.use_order hu hu' hw with rfl | ⟨hc, hr⟩ | ⟨n, v, n', v', rfl, rfl, rfl⟩
  · rcases Nat.lt_trichotomy i i' with h | rfl | h
    · exact .inr (.inl (W.cause_same he he' h (ha.plain (G := G)).1 (ha'.plain (G := G)).1))
    · have hf : fp = fp' := by
        rcases hu.fp_eq with ⟨-, h⟩ | ⟨_, -, h⟩ | h
        · rw [hw] at h; cases h
        · rw [hw] at h; cases h
        rcases hu'.fp_eq with ⟨rfl, -⟩ | ⟨_, rfl, -⟩ | h'
        · cases hu; simp [Op.writes] at hw
        · rw [at_packed hu] at hw; cases hw
        · rw [h, h']
      subst hf
      exact .inl (.inl (.of_acc he he' (.inl rfl) (ha.plain (G := G)).1 (ha'.plain (G := G)).1))
    · exact .inr (.inr (W.cause_same he' he h (ha'.plain (G := G)).1 (ha.plain (G := G)).1))
  · rcases Nat.lt_or_gt_of_ne hr with h | h
    · exact .inr (.inl (W.cause_round he he' hc h ha ha'))
    · exact .inr (.inr (W.cause_round he' he hc.symm h ha' ha))
  · exact .inl (.inl (.of_acc he he' (.inr ⟨by simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, he, plusOp, Op.scope?], by simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, he', plusOp, Op.scope?]⟩) (by simp [plusOp]) (by simp [plusOp])))

/-- **The count is read alone.** -/
theorem protect_live (h0 : Arr.live.addr k ≠ 0) (hl0 : l ∈ word k .live 0) : G.Protected l ((k.prog d).Complete runs) := by
  have hs0 : (Spot.gl .live 0).Has k l := ⟨h0, Nat.one_pos, hl0⟩
  obtain ⟨j0, hj0, hloc⟩ := mem_gl hl0
  have num : ∃ n, k.init d l = .num n := ⟨_, KLaunch.Holds.init W.set.admits (word_holds W.set (W.set.host.live h0)).1 hj0 hloc⟩
  obtain ⟨u1, u2, hh⟩ : ∃ a b, l = .heap a b := by obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte hloc; exact ⟨_, _, h⟩
  have at_ {a : E} (hi : ¬G.IsInit a) (hm : G.IsMemOp a) (hl : G.In a l) : ∃ t i k' v, G.ev a = .own t (t, i) k' (.acc ⟨word k .live 0, .nc v⟩) := by
    obtain ⟨t, i, k', y, he, ⟨rfl, fp, o, rfl, ha⟩ | hy | ⟨-, v, rfl⟩⟩ := W.every hi
    · obtain ⟨s, ⟨hs, -⟩, hu⟩ := W.acc_use ha
      obtain rfl := Spot.eq W.set (hs _ (by simpa [Exec.In, Exec.fp, he, Ev.fp] using hl)) hs0
      exact (at_live hu).elim
    · cases hy with
      | none h => cases y <;> first | exact absurd rfl (h _) | simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he] at hm
      | _ => simp [Exec.In, Exec.fp, he, Ev.fp] at hl; rw [hl] at hh; cases hh
    · exact ⟨t, i, k', v, he⟩
  have nw {a : E} (hi : ¬G.IsInit a) (hw : G.Writes a) (hl : G.In a l) : False := by
    obtain ⟨t, i, k', v, he⟩ := at_ hi (.inr hw) hl
    simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw
  refine ⟨fun _ hw _ hi _ hl => (nw hi hw hl).elim, ?_, ?_, fun _ _ _ hw hi _ hl => (nw hi hw.1 hl).elim, ?_, ?_, fun _ _ _ hw hi hl => (nw hi hw hl).elim⟩
  · intro r w _ _ _ _ hw hwl
    by_cases hi : G.IsInit w
    · obtain ⟨z, v, hz⟩ := id hi
      obtain rfl : l = z := by simpa [Exec.In, Exec.fp, hz] using hwl
      exact .inl (num.imp fun n hn => by rw [Exec.wv, hz, W.he.initial_value hz]; exact hn)
    · exact (nw hi hw hwl).elim
  · intro hf a hi hm hl op hop
    obtain ⟨t, i, k', v, he⟩ := at_ hi hm hl
    have := hf.value W.ha (r := a) (by simp [Exec.Reads, Exec.acc?, he, Op.reads]) (by simp [Exec.obj, Exec.acc?, he, Op.obj])
    simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hop
    subst hop
    obtain ⟨n, hn⟩ := this
    obtain rfl : v = .num n := by simpa [Exec.rv, Exec.acc?, he, Op.rv?] using hn
    rfl
  · intro _ a hi hm hl _ hsp
    rw [W.he.space, hh] at hsp; cases hsp
  · intro _ a remote
    obtain ⟨-, -, hsp, -⟩ := remote
    rw [W.he.space, hh] at hsp
    rcases hsp with h | h <;> cases h

theorem protect_byte {p} (hb : l.ByteAt p) : G.Protected l ((k.prog d).Complete runs) := by
  by_cases hlv : Arr.live.addr k ≠ 0 ∧ l ∈ word k .live 0
  · exact W.protect_live hlv.1 hlv.2
  have at_ {a : E} (hi : ¬G.IsInit a) (hm : G.IsMemOp a) (hl : G.In a l) := W.use hi hm hl (.inl hlv) hb
  have initial {w : E} (hi : G.IsInit w) (hl : G.In w l) : G.wv w = k.init d l := by
    obtain ⟨z, v, hz⟩ := hi
    obtain rfl : l = z := by simpa [Exec.In, Exec.fp, hz] using hl
    rw [Exec.wv, hz, W.he.initial_value hz]; rfl
  have ho := KLaunch.init_byte_obj k d hb
  have num {w : E} (hi : ¬G.IsInit w) (hw : G.Writes w) (hl : G.In w l) : ∃ n, G.wv w = .num n := by
    obtain ⟨t, i, s, fp, o, he, -, -, ha, hu⟩ := at_ hi (.inr hw) hl
    exact W.writes_num hu he ha hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hne hw hm hi hi' hl hl' _
    obtain ⟨t, i, s, fp, o, he, hf, hs, ha, hu⟩ := at_ hi (.inr hw) hl
    obtain ⟨t', i', s', fp', o', he', hf', hs', ha', hu'⟩ := at_ hi' hm hl'
    obtain rfl := Spot.eq W.set (hs l hf) (hs' l hf')
    exact (W.in_order hu he ha hu' he' ha' (by simpa [Exec.Writes, Exec.acc?, he] using hw)).imp_right (.imp_right .inl)
  · intro r w hread hi _ hl hw hwl
    by_cases hw0 : G.IsInit w
    · obtain ⟨t, i, s, fp, o, he, hf, hs, ha, hu⟩ := at_ hi (.inl hread) hl
      rcases W.source hu he ha (by simpa [Exec.Reads, Exec.acc?, he] using hread) hf (hs l hf) with ⟨n, hn⟩ | ⟨x, hx, hxl, hix, hne, hca⟩
      · exact .inl ⟨n, by rw [initial hw0 hwl, hn]⟩
      · exact .inr (.inr ⟨x, hx, hxl, W.ha.wf.co_init _ _ hw0 hx ⟨l, hwl, hxl⟩ (by rintro rfl; exact hix hw0), hne, hca⟩)
    · exact .inl (num hw0 hw hwl)
  · intro hf a hi hm hl op hop
    obtain ⟨t, i, s, fp, o, he, -, -, ha, hu⟩ := at_ hi hm hl
    rcases W.kinds hu with ⟨v, rfl⟩ | ⟨n, rfl⟩ | ⟨n, v, rfl⟩
    · obtain ⟨h1, -, h2⟩ := Exec.Data.read he
      exact h2 op hop fun hr => hf.value W.ha hr h1
    · obtain ⟨h1, -, h2⟩ := Exec.Data.write he
      exact h2 op hop fun hr => hf.value W.ha hr h1
    · obtain ⟨m, rfl⟩ := W.atom_num hu he ha rfl
      simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hop
      subst hop
      rfl
  · intro a b hco _ hobj _ _ hl _
    by_cases hi : G.IsInit a
    · rw [initial hi hl, ho] at hobj; cases hobj
    · obtain ⟨_, hv⟩ := num hi (W.ha.wf.co_wf _ _ hco).1 hl
      rw [hv] at hobj; cases hobj
  · intro _ a hi hm hl _ hsp
    obtain ⟨t, i, s, fp, o, he, hf, hs, ha, hu⟩ := at_ hi hm hl
    rw [W.he.space] at hsp
    change d.V.spaceOf l = .local at hsp
    have := hs l hf
    cases s with
    | par => obtain ⟨_, rfl⟩ := this; rcases d.V.spaceOf_gridByte (l := .byte parameter.name none _) rfl with h | h <;> rw [h] at hsp <;> cases hsp
    | sh => obtain ⟨_, _, rfl⟩ := mem_sh.1 this; cases hsp
    | gl =>
      obtain ⟨j, -, hl⟩ := mem_gl this.2.2
      obtain ⟨_, _, -, -, -, rfl⟩ := allocLoc_byte hl
      cases hsp
  · intro _ a remote
    have hi := remote.not_init
    obtain ⟨hm, hl, hsp, hne⟩ := remote
    obtain ⟨t, i, s, fp, o, he, hf, hs, ha, hu⟩ := at_ hi hm hl
    rw [W.he.space] at hsp
    change d.V.spaceOf l = .shared ∨ d.V.spaceOf l = .tmem at hsp
    have := hs l hf
    cases s with
    | par => obtain ⟨_, rfl⟩ := this; rcases d.V.spaceOf_gridByte (l := .byte parameter.name none _) rfl with h | h <;> rw [h] at hsp <;> rcases hsp with h | h <;> cases h
    | sh v c j =>
      obtain ⟨_, _, rfl⟩ := mem_sh.1 this
      have hc : c = t.1.val := by
        cases v
        · exact (at_offset hu).1
        · exact (at_count hu).1
        · exact (at_tile hu).1
        · exact (at_temp hu).elim (·.1) (·.1)
      have home : G.originCta a = t.1.val := by rw [Exec.originCta, he]; exact W.he.own_cta he
      have hh := W.he
      obtain ⟨_, _, _, _, _, _, _, _, hhome, -⟩ := hh
      refine (hne ?_).elim
      rw [hhome, home, ← hc]; rfl
    | gl =>
      obtain ⟨j, -, hl⟩ := mem_gl this.2.2
      obtain ⟨_, _, -, -, -, rfl⟩ := allocLoc_byte hl
      rcases hsp with h | h <;> cases h
  · intro _ _ a hw hi hl _
    obtain ⟨_, hv⟩ := num hi hw hl
    rw [hv]; rfl

/-- **Every admitted execution is right**, and leaves no fault when it is over. -/
theorem right : ¬G.Wrong ∧ ((k.prog d).Complete runs → ¬G.Faulty) := by
  have hm (a : E) : ¬G.mbUpdate a := by
    by_cases hi : G.IsInit a
    · obtain ⟨_, _, hev⟩ := hi
      simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, hev]
    obtain ⟨t, i, k', y, he, ⟨rfl, fp, o, rfl, ha⟩ | hy | ⟨h0, v, rfl⟩⟩ := W.every hi
    · cases ha <;> simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, he]
    · cases hy with
      | none h => cases y <;> first | exact absurd rfl (h _) | simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, he]
      | _ => simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, he]
    · simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, he]
  have hnc := noCancel W.set
  have cells {e l} (hi : ¬G.IsInit e) (hm : G.IsMemOp e) (hl : G.In e l) : G.Protected l ((k.prog d).Complete runs) := by
    obtain ⟨t, i, k', y, he, ⟨rfl, fp, o, rfl, ha⟩ | hy | ⟨h0, v, rfl⟩⟩ := W.every hi
    · obtain ⟨s, ⟨hs, -⟩, -⟩ := W.acc_use ha
      obtain ⟨p, hp⟩ := W.byteAt (hs l (by simpa [Exec.In, Exec.fp, he, Ev.fp] using hl))
      exact W.protect_byte hp
    · cases hy with
      | none h => cases y <;> first | exact absurd rfl (h _) | simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he] at hm
      | arrive | reached => simp [Exec.In, Exec.fp, he, Ev.fp] at hl; subst hl; exact Warp.protect_meet (.unpaired W.set.dec.paired) W.isRuns W.he W.ha _ _ _ _
      | @come c | @past c =>
        have hl' : G.In e (.bar c 0) := by simp [Exec.In, Exec.fp, he, Ev.fp]
        simp [Exec.In, Exec.fp, he, Ev.fp] at hl; subst hl
        obtain ⟨t', _, _, _, _, _, _, _, _, rfl, -⟩ := bar_events W.set W.isRuns.1 W.he hi hl'
        exact protect_bar W.set W.isRuns W.he W.ha _
    · exact W.protect_live h0 (by simpa [Exec.In, Exec.fp, he, Ev.fp] using hl)
  have checked := W.he.checked W.ha (k.init_owed d) (W.he.noCancelIn hnc W.isRuns.1)
    (fun _ e hi hm hfp => by
      obtain ⟨t, i, k', y, he, ⟨rfl, fp, o, rfl, ha⟩ | hy | ⟨h0, v, rfl⟩⟩ := W.every hi
      · obtain ⟨s, ⟨-, hne⟩, -⟩ := W.acc_use ha
        exact (hne (by simpa [Exec.fp, he, Ev.fp] using hfp)).elim
      · cases hy with
        | none h => cases y <;> first | exact absurd rfl (h _) | simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he] at hm
        | _ => simp [Exec.fp, he, Ev.fp] at hfp
      · obtain ⟨f, hf, -⟩ := word_spec W.set h0 (i := 0) (show 0 < Arr.live.len k from Nat.one_pos)
        simp [Exec.fp, he, Ev.fp, hf] at hfp) cells
  obtain ⟨hR, hF, hI, hC⟩ := checked
  have ok : ¬G.Wrong := by
    rintro (h | ⟨r, hobj, w, l, hrf, hleft⟩ | ⟨a, hmb, -⟩ | h | h | h)
    · exact hR h
    · obtain ⟨_, hv⟩ := hF.source W.ha hobj hrf
      rw [hv] at hleft; cases hleft.1
    · exact hm a hmb
    · exact hI h
    · exact W.he.noRetryCancel hnc W.isRuns.1 h
    · exact W.isRuns.issued.not_failed (defined W.set) W.he W.ha h
  exact ⟨ok, fun hdone h => h.elim ok fun h => h.elim (hC hdone).1 (hC hdone).2⟩
end World
#print axioms World.right
end Lachesis.Llama4RoutingNext
