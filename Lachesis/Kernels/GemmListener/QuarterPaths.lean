import Kernels.GemmListener.QuarterList
import Proofs.Kit.Commit
import Proofs.Kit.Matrix.Data

/-! # Order inside a thread, and through the block's barrier 1

The first half holds for every thread of a `World`; the second, `lapped`, is what the storing warps' meetings give.
-/

namespace Lachesis.GemmListener.Quarter
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' : Nat} {x x' : Entry} {y y' : Ev Loc} {e e' a b : E} {r r' : Rec}

/-! ## A thread's events -/

/-- A fence, a commit or a wait for the copies' reads that is over has its one event. -/
theorem over_one (o : W.Over t i x r) (h : (∃ f, x.act = .fence f ∧ y = .fence f) ∨ x.act = .commitG ∧ y = .commitGroup true ∨ x.act = .waitRead ∧ y = .asyncWait (.groupRead 1)) : ∃ e, W.Do t i x 0 y e := by
  obtain ⟨_, hd⟩ := o.did
  generalize W.told t i = q at hd; generalize W.told t (i + 1) = q' at hd
  have key (h : (r.own[0]?).bind (·[0]?) = some y) : ∃ e, W.Do t i x 0 y e := (o.all h).imp fun e he => ⟨o.tag, he⟩
  rcases h with ⟨f, h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h] at hd <;> cases hd <;>
    first | exact key rfl | (simp_all [Act.isMeet]; done)

/-- What stands before a thread's event, and is for all lanes, is over. -/
theorem before (R : W.Right) (D : W.Do t i x j y e) (hx : x' ∈ W.prog t) (hl : x'.lead = false) (h : x'.lt x) : ∃ i' r, i' < i ∧ W.Over t i' x' r :=
  R.past D hx (fun h' => by rw [hl] at h'; cases h') h

/-! ## Through barrier 1 -/

abbrev barA (c : Nat) (u : Val) : Ev Loc := .acc ⟨[.bar c 1], .rmw (.strong (.relaxed, .release) .cta) (.bar (128, none) 0 128 1) none u⟩
abbrev barW (c n : Nat) (v : Val) : Ev Loc := .acc ⟨[.bar c 1], .read (.strong .acquire .cta) (.wait (.past n)) v⟩

/-- A storing thread's number among them. -/
abbrev seat (t : Thread k) : Nat := 32 * (wp t - 4) + ln t
theorem seat_lt (W : World k d E) (t : Thread k) : seat t < 128 := by have := W.set.wp_lt t; have := ln_lt t; unfold seat; omega
theorem seat_ext (h1 : t.1 = u.1) (hw : 4 ≤ wp t) (hw' : 4 ≤ wp u) (h : seat t = seat u) : t = u := by
  have := ln_lt t; have := ln_lt u; unfold seat at h; exact thread_ext (congrArg Fin.val h1) (by omega) (by omega)

/-- **Before what a storing thread does behind a meeting of the block's storing warps, each of their threads has come there.** -/
theorem heard (R : W.Right) (D' : W.Do u i' x' j' y' e') (hc : t.1 = u.1) (hw : 4 ≤ wp t) (hw' : 4 ≤ wp u) {z : Entry} (hz : z ∈ W.prog u) (ha : z.act = .barSync 1 128) (h' : z.lt x') (hy' : tcEv y' = false := by rfl) :
    ∃ i2 x2 v2 a, x2.v = z.v ∧ x2.j = z.j ∧ x2.i = z.i ∧ W.Do t i2 x2 2 (barA t.1 v2) a ∧ W.H.BasePath a e' := by
  have zS := stands hz
  unfold Stands at zS; rw [ha] at zS
  obtain ⟨hl, zS⟩ := zS
  obtain ⟨-, v, -, hv, hj, hi⟩ := zS rfl
  obtain ⟨ib, rb, hib, o⟩ := before R D' hz hl h'
  obtain ⟨n, w, b, Db⟩ : ∃ n w b, W.Do u ib z 3 (barW u.1 n w) b := by
    obtain ⟨_, hd⟩ := o.did
    have hf := o.fine
    rw [ha] at hd
    generalize W.told u ib = q at hd; generalize W.told u (ib + 1) = q' at hd
    cases hd with
    | barSync => obtain ⟨e, he⟩ := o.all (j := 3) (n := 0) rfl; exact ⟨_, _, e, o.tag, he⟩
    | bad => simp [StepOut.fails] at hf
    | loose _ ha => simp at ha
  have hOk : (Wd.bar u.1 1).Ok k := ⟨u.1.isLt, .inl rfl⟩
  have hq : W.bars.wait (.bar u.1 1) (Wd.lap k z + 1) b := ⟨hOk, u, ib, z, 3, _, _, _, Db, rfl, .inr ⟨rfl, hw', ha, rfl⟩⟩
  obtain ⟨a, ⟨-, -, t', i2, x2, i0, hs, hh⟩, -, hobs⟩ := (((W.rules R).good W.ha b).wait hq).reached _ (Nat.lt_succ_self _) (seat t) (seat_lt W t)
  obtain ⟨hc2, ⟨h6, -⟩ | ⟨-, hw2, hp, ha2, hlap⟩⟩ := hs
  · cases h6
  obtain rfl : t = t' := seat_ext (hc.trans (Fin.ext hc2.symm)) hw hw2 hp
  obtain ⟨v2, D2⟩ : ∃ v2, W.Do t i2 x2 2 (barA t.1 v2) a := by
    have key {j0 : Nat} {y0 : Ev Loc} {e0 : E} (D0 : W.Do t i2 x2 j0 y0 e0) (hm : ∀ m, Loc.meet t.1 (wp t) full m ∉ y0.fp) (hn : (∃ c, y0 = .issue c) ∨ ∃ fp s up b v, y0 = .acc ⟨fp, .rmw s up b v⟩) : j0 = 2 ∧ ∃ v2, y0 = barA t.1 v2 := by
      obtain ⟨r0, n0, hr0, h0⟩ := D0.rcd R fun _ h => hm _ (h ▸ List.mem_singleton.2 rfl)
      obtain ⟨_, hd⟩ := hr0.did
      rw [ha2] at hd
      generalize W.told t i2 = q at hd; generalize W.told t (i2 + 1) = q' at hd
      cases hd with
      | loose _ ha => simp at ha
      | _ =>
        rcases j0 with _ | _ | _ | _ | j0 <;> rcases n0 with _ | _ | n0 <;> simp [met] at h0 <;> subst h0 <;>
          first | exact ⟨rfl, _, rfl⟩ | (simp [Ev.fp] at hm; done) | (exfalso; rcases hn with ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> cases h; done)
    cases hh with
    | own D0 => obtain ⟨rfl, v2, h⟩ := key D0 (by simp [Ev.fp, Wd.place]) (.inr ⟨_, _, _, _, _, rfl⟩); exact ⟨v2, h ▸ D0⟩
    | unit D0 => obtain ⟨h, -⟩ := key D0 (by simp [Ev.fp]) (.inl ⟨_, rfl⟩); cases h
  have h2S := stands (R.mem D2).1
  unfold Stands at h2S; rw [ha2] at h2S
  obtain ⟨-, v', -, hv', hj', hi'⟩ := h2S.2 rfl
  obtain ⟨e1, e2⟩ := lap_inj ⟨by omega, hi'⟩ ⟨by omega, hi⟩ hlap
  have hcta : W.H.ctaOf a = W.H.ctaOf b := by rw [W.cta_own D2.ev, W.cta_own Db.ev, hc]
  have hA : W.H.ev a = .own t (t, i2) 2 (barA u.1 v2) := by rw [D2.ev, hc]
  have ms := MorallyStrong.of_cta hA Db.ev hcta rfl rfl
  have hS : W.H.Sync a b := .of_obs (hobs ms) (by simp [Exec.rel, acc?, D2.ev, Op.rel, Op.mapR]) ⟨_, by simp [acc?, Db.ev]; rfl, rfl, fun _ => rfl⟩ (by simp [Exec.acq, acc?, Db.ev, Op.acq, Op.mapR]) ms (fun h => by subst h; have := D2.ev.symm.trans Db.ev; simp at this)
  exact ⟨i2, x2, v2, a, e1, hj'.trans hj.symm, e2, D2, (hS.base (not_restrictedFence_acc D2.ev) (not_restrictedFence_acc Db.ev)).trans (W.path Db.ev D'.ev (.inl hib) rfl hy')⟩

/-- **What a storing thread did before such a meeting comes before what any of them does behind it.** -/
theorem lapped (R : W.Right) (D : W.Do t i x j y e) (D' : W.Do u i' x' j' y' e') (hc : t.1 = u.1) (hw : 4 ≤ wp t) (hw' : 4 ≤ wp u) {z : Entry} (hz : z ∈ W.prog u) (ha : z.act = .barSync 1 128) (h : x.lt z) (h' : z.lt x')
    (hy : tcEv y = false := by rfl) (hy' : tcEv y' = false := by rfl) : W.H.BasePath e e' := by
  obtain ⟨i2, x2, v2, a, h1, h2, h3, D2, hp⟩ := heard R D' hc hw hw' hz ha h' hy'
  exact (W.path D.ev D2.ev (.inl ((R.order D D2).2 (by unfold Entry.lt at h ⊢; rwa [h1, h2, h3]))) hy rfl).trans hp

/-! ## Block shared memory -/

/-- An access of block `c`'s shared memory alone. -/
structure Lc (G : Exec (ids (Thread k) Nat Nat Loc) E) (c : Nat) (e : E) : Prop where
  ne : G.fp e ≠ []
  home : ∀ l, G.In e l → G.space l = .shared ∧ G.home l = c
  prox : G.proxy e = .generic ∨ G.proxy e = .async

theorem Lc.cta {G : Exec (ids (Thread k) Nat Nat Loc) E} {c : Nat} (h : Lc G c e) (ha : G.proxy e = .async) : G.ctaOf e = c := ctaOf_shared ha h.home h.ne

/-- A fence of the block's shared memory orders what comes before it and what comes after. -/
theorem Lc.cross {G : Exec (ids (Thread k) Nat Nat Loc) E} {c : Nat} {x y f : E} (hx : Lc G c x) (hy : Lc G c y) (ne : x ≠ y) {t r j} (hf : G.ev f = .own t r j (.fence (.proxy (.sp .shared)))) (hc : G.ctaOf f = c) (h1 : G.BaseCause x f) (h2 : G.BasePath f y) : G.Cause x y := by
  have fence {z : E} (hz : Lc G c z) (ha : G.proxy z = .async) : G.ProxyFence f f z :=
    .shared hf ha ((hz.cta ha).trans hc.symm) fun l hl => by rw [hc]; exact hz.home l hl
  exact .inl (.cross ne h1 (hx.prox.elim .inl fun h => .inr (.inl (fence hx h))) (hy.prox.imp_right (fence hy)) h2)

theorem lc_own {b : Access Loc Empty .thread} {c o n : Nat} (D : W.Do t i x j (.acc b) e) (hf : b.fp = by_ c o n) (hn : 0 < n) (hop : ∀ v, b.op ≠ .nc v) : Lc W.H c e := by
  have hfp : W.H.fp e = by_ c o n := by simp [Exec.fp, D.ev, Ev.fp, hf]
  refine ⟨?_, fun l hl => ?_, .inl (proxy_own D.ev fun fp v h => ?_)⟩
  · rw [hfp]; intro h
    have : sm c o ∈ by_ c o n := mem_by.2 ⟨o, rfl, by omega, by omega⟩
    rw [h] at this; cases this
  · rw [Exec.In, hfp] at hl
    obtain ⟨p, rfl, -⟩ := mem_by.1 hl; exact W.sp_sm c p
  · cases h; exact hop v rfl

theorem lc_unit {b : Access Loc E .unit} {a : AsyncOp} {i0 : E} {c : Nat} (hi : W.H.ev i0 = .own t (t, i) j (.issue a)) (ha : a.asyncProxy = true) (he : W.H.ev e = .unit i0 b) (hne : b.fp ≠ []) (hf : ∀ l ∈ b.fp, ∃ p, l = sm c p) (hop : b.op.obj = false ∧ ∀ v, b.op.operand? ≠ some (.map v)) : Lc W.H c e := by
  have home l (hl : l ∈ b.fp) : W.H.space l = .shared ∧ W.H.home l = c := by obtain ⟨p, rfl⟩ := hf l hl; exact W.sp_sm c p
  exact ⟨by simpa [Exec.fp, he] using hne, fun l hl => home l (by simpa [Exec.In, Exec.fp, he] using hl), .inr (proxy_async he hop.1 (c := a) (by simp [asyncOp, hi]) ha (fun l hl => by rw [(home l hl).1]; exact nofun) hop.2)⟩

end Lachesis.GemmListener.Quarter
