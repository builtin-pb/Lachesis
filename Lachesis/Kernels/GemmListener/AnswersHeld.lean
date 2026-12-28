import Kernels.GemmListener.AnswersTouch

/-! # The answers' bytes are used in order -/

namespace Lachesis.GemmListener
open Front Exec Ans

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t u : Thread k} {i i' j v v' s c p n : Nat} {x : Entry} {y : Ev Loc} {e e' i0 : E}

namespace Ans

theorem ask_same (R : W.Right) {i1 : E} {n' : Nat} (D : W.Do t i (askE v) 0 (.issue (.tryCancel n)) i0) (D' : W.Do u i' (askE v') 0 (.issue (.tryCancel n')) i1) (hc : t.1 = u.1) : t = u := by
  obtain ⟨hm, hd⟩ := R.mem D
  obtain ⟨hm', hd'⟩ := R.mem D'
  have h1 : wp t = 1 := (only hm).1
  have h2 : wp u = 1 := (only hm').1
  exact thread_ext (congrArg _ hc) (h1.trans h2.symm) (by rw [hd rfl, hd' rfl, el, el, hc, h1, h2])

/-- The write of a request into a block is its signal's companion there. -/
theorem ask_done {w sg : E} {z : Val} (D : W.Do t i x 0 (.issue (.tryCancel n)) i0) (hw : W.H.ev w = .unit i0 ⟨by_ c (respAt s) 16, .write .weak n⟩) (hs : W.H.ev sg = .unit i0 (.signal (mb c (ansAt s)) (.mb 0 (-16)) z)) :
    W.H.BaseCause w sg ∧ W.H.Surfaces w sg := by
  have h1 : W.H.CompletedBy w sg := ⟨(obj_unit hw).trans rfl, .inl ⟨⟨i0, by simp [issueOf, hw], by simp [issueOf, hs]⟩, (obj_unit hs).trans rfl⟩⟩
  exact ⟨h1.reach, .inr (.inr (.inr ⟨⟨i0, by simp [issueOf, hw], by simp [asyncOp, D.ev, AsyncOp.bulk]⟩, h1, .inr fun _ _ _ _ h => by rw [hs] at h; cases h⟩))⟩

theorem ask_async {w : E} (D : W.Do t i x 0 (.issue (.tryCancel n)) i0) (hw : W.H.ev w = .unit i0 ⟨by_ c (respAt s) 16, .write .weak n⟩) : W.H.proxy w = .async ∧ W.H.ctaOf w = c ∧ ∀ l, W.H.In w l → W.H.space l = .shared ∧ W.H.home l = c := by
  have h1 : ∀ l ∈ by_ c (respAt s) 16, W.H.space l = .shared ∧ W.H.home l = c := fun l hl => by obtain ⟨p, rfl, -⟩ := mem_by.1 hl; exact W.sp_sm c p
  have h2 : W.H.proxy w = .async := proxy_async (c := .tryCancel n) hw rfl (by simp [asyncOp, D.ev]) rfl fun l hl => by rw [(h1 l hl).1]; decide
  have h3 : ∀ l, W.H.In w l → W.H.space l = .shared ∧ W.H.home l = c := fun l hl => h1 l (by simpa [Exec.In, Exec.fp, hw] using hl)
  refine ⟨h2, ctaOf_shared h2 h3 fun h => ?_, h3⟩
  have h : by_ c (respAt s) 16 = [] := by simpa [Exec.fp, hw] using h
  have h4 : sm c (respAt s) ∈ by_ c (respAt s) 16 := mem_by.2 ⟨_, rfl, le_rfl, by omega⟩
  rw [h] at h4; cases h4

/-- The wait before a load of an answer, and before what follows that. -/
theorem waited (R : W.Right) {m : Fin 5} {a : Act} (D : W.Do u i (readE k u.1 (wp u) v m a) j y e) (hm : m ≠ 0) (hr : Reads k u.1 (wp u) (ln u) (el u)) (hv : v < W.sq (World.clu u)) :
    ∃ (i' : Nat) (z : Val) (q : E), i' < i ∧ W.Do u i' (readE k u.1 (wp u) v 0 (.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta)) 1 (.acc ⟨mb u.1 (ansAt (v % 2)), .read (.strong .acquire .cta) (.wait (.parity (odd (v / 2 + 1)))) z⟩) q := by
  have hrd : ∀ x ∈ _, x ∈ W.prog u := reads_mem (l := ln u) (W := el u) (a := W.ans (World.clu u)) hr hv
  obtain ⟨i', r, hi, O⟩ := R.past D (hrd _ (.head _)) nofun (.inr ⟨rfl, .inr ⟨rfl, line5_lt hm⟩⟩)
  obtain ⟨z, q, Dq⟩ := O.wait rfl
  exact ⟨i', z, q, hi, Dq⟩

theorem got_lt (R : W.Right) (D : W.Do u i (readE k u.1 (wp u) v 1 (.answer (v % 2) v)) j y e) : v < W.sq (World.clu u) := by
  obtain ⟨-, v', h, he⟩ : Reads k u.1 (wp u) (ln u) (el u) ∧ ∃ v' < W.sq (World.clu u), readE k u.1 (wp u) v 1 (.answer (v % 2) v) = readE k u.1 (wp u) v' 1 (.answer (v' % 2) v') := only (R.mem D).1
  obtain rfl : v = v' := by simpa [readE] using congrArg Entry.v he
  exact h

/-- Whoever has waited for answer `v'` has the write of each request before it that filled the same slot of its block behind it. -/
theorem write_seen (R : W.Right) {w : E} {q : E} {b : Cond} {z : Val} (D : W.Do t i (askE v) 0 (.issue (.tryCancel n)) i0) (hc : bl k t.1 (rk k u.1) = u.1) (hi : W.name i0 = .own t i 0 (rk k u.1))
    (hw : W.H.ev w = .unit i0 ⟨by_ u.1 (respAt (v % 2)) 16, .write .weak n⟩) (Dq : W.Do u i' x j (.acc ⟨mb u.1 (ansAt (v % 2)), .read (.strong .acquire .cta) (.wait b) z⟩) q) (hx : x.v = v' + 1) (hv : v ≤ v') (hp : v % 2 = v' % 2) :
    ∃ sg, W.H.BaseCause w sg ∧ W.H.Surfaces w sg ∧ W.H.BasePath sg q := by
  obtain ⟨t', i1, n', i0', sg, z', D', hw1, ht', hi', hs, hb, -⟩ := heard_ans R Dq hx hv hp
  have hr : rk k t.1 = 0 := (only (R.mem D).1).2.1
  have e1 : t.1.val = t'.1.val := by rw [ht', ← hc, W.set.bl_bl t.1.isLt (W.set.rk_lt _) (by decide), ← hr, W.set.bl_rk t.1.isLt]
  obtain rfl := ask_same R D D' (Fin.ext e1)
  obtain rfl := R.same D D'
  obtain rfl := World.name_inj (hi.trans hi'.symm)
  exact ⟨sg, (ask_done D hw hs).1, (ask_done D hw hs).2, hb⟩

/-- A write comes before the loads of its own answer and of later ones. -/
theorem write_read (R : W.Right) {w l : E} {t u : Thread k} {i i' j v v' n s : Nat} {i0 : E} {z : Val} (D : W.Do t i (askE v) 0 (.issue (.tryCancel n)) i0) (hc : bl k t.1 (rk k c) = c) (hi : W.name i0 = .own t i 0 (rk k c)) (hs : v % 2 = s) (he : W.H.ev w = .unit i0 ⟨by_ c (respAt s) 16, .write .weak n⟩)
    (D' : W.Do u i' (readE k u.1 (wp u) v' 1 (.answer (v' % 2) v')) j (.acc ⟨by_ c (respAt s) 16, .read .weak .ret z⟩) l) (hc' : u.1.val = c) (hr : Reads k u.1 (wp u) (ln u) (el u)) (hs' : v' % 2 = s) (hv : v ≤ v') : W.H.Cause w l := by
  subst hc' hs
  obtain ⟨iq, z', q, hq, Dq⟩ := waited R D' (by decide) hr (got_lt R D')
  rw [hs'] at Dq
  obtain ⟨sg, h1, h2, h3⟩ := write_seen R D hc hi he Dq rfl hv hs'.symm
  exact .inl (.cross (by rintro rfl; rw [D'.ev] at he; cases he) h1 h2 (.inl (proxy_own D'.ev)) (h3.trans (W.path Dq.ev D'.ev (.inl hq))))
/-- A load comes before the later requests for its slot. -/
theorem read_write (R : W.Right) {w l : E} {t u : Thread k} {i i' j v v' n s : Nat} {i0 : E} {z : Val} (D : W.Do t i (askE v') 0 (.issue (.tryCancel n)) i0) (hc : bl k t.1 (rk k c) = c) (hs : v' % 2 = s) (he : W.H.ev w = .unit i0 ⟨by_ c (respAt s) 16, .write .weak n⟩)
    (D' : W.Do u i' (readE k u.1 (wp u) v 1 (.answer (v % 2) v)) j (.acc ⟨by_ c (respAt s) 16, .read .weak .ret z⟩) l) (hc' : u.1.val = c) (hr : Reads k u.1 (wp u) (ln u) (el u)) (hs' : v % 2 = s) (hv : v < v') : W.H.Cause l w := by
  subst hc' hs
  obtain ⟨h1, h2, h3⟩ := ask_async D he
  have hu : World.clu u = World.clu t := by unfold World.clu; rw [← hc]; exact W.set.bl_bl t.1.isLt (W.set.rk_lt _) (by decide)
  obtain ⟨ig, g, Dg, hg⟩ := turn R D hu hr (by omega) hs'
  have hlt : i' < ig := (R.order D' Dg).2 (.inr ⟨rfl, .inr ⟨rfl, by change line5 (wp u) 1 < line5 (wp u) 2; unfold line5; split <;> [skip; split <;> [skip; split <;> [skip; split]]] <;> decide⟩⟩)
  refine .into (f := l) (g := g) (by rintro rfl; rw [D'.ev] at he; cases he) ⟨l, .refl, .refl⟩ (.inl (proxy_own D'.ev)) (.shared Dg.ev h1 (h2.trans (W.cta_own Dg.ev).symm) fun l hl => by rw [W.cta_own Dg.ev]; exact h3 l hl)
    ((W.path D'.ev Dg.ev (.inl hlt)).along _) ((hg l (.inl (by simp [Exec.Reads, acc?, D'.ev, Op.mapR, Op.reads])) fun l hl => ?_).trans ((IssueEdge.base ⟨(obj_unit he).trans rfl, by simp [issueOf, he]⟩).along _))
  obtain ⟨p, rfl, -⟩ := mem_by.1 (show l ∈ by_ u.1 _ 16 by simpa [Exec.In, Exec.fp, D'.ev, Ev.fp] using hl)
  exact W.sp_sm _ _
/-- And so does a request, by way of any reader of the block. -/
theorem write_write (R : W.Right) (hc : c < k.nctas) {w w' : E} {t t' : Thread k} {i i' v v' n n' s : Nat} {i0 i1 : E} (D : W.Do t i (askE v) 0 (.issue (.tryCancel n)) i0) (hc1 : bl k t.1 (rk k c) = c) (hi : W.name i0 = .own t i 0 (rk k c)) (hs : v % 2 = s) (he : W.H.ev w = .unit i0 ⟨by_ c (respAt s) 16, .write .weak n⟩)
    (D' : W.Do t' i' (askE v') 0 (.issue (.tryCancel n')) i1) (hc' : bl k t'.1 (rk k c) = c) (hs' : v' % 2 = s) (he' : W.H.ev w' = .unit i1 ⟨by_ c (respAt s) 16, .write .weak n'⟩) (hv : v < v') : W.H.Cause w w' := by
  subst hs
  let u : Thread k := (⟨c, hc⟩, ⟨0, by rw [W.set.nthreads]; decide⟩)
  have hr : Reads k u.1 (wp u) (ln u) (el u) := ⟨fun h : 0 / 32 = 1 => (nomatch h), fun h : 0 / 32 = 3 => (nomatch h)⟩
  obtain ⟨h1, h2, h3⟩ := ask_async D' he'
  have hu : World.clu u = World.clu t' := by unfold World.clu; rw [show u.1.val = bl k t'.1 (rk k c) from hc'.symm]; exact W.set.bl_bl t'.1.isLt (W.set.rk_lt _) (by decide)
  obtain ⟨ig, g, Dg, hg⟩ := turn R D' hu hr (v := v) (by omega) hs'.symm
  have hlt : v < W.sq (World.clu u) := by
    obtain ⟨-, -, v1, h, h'⟩ : wp t' = 1 ∧ rk k t'.1 = 0 ∧ ∃ v < W.sq (World.clu t'), askE v' = askE v := only (R.mem D').1
    have : v' = v1 := by simpa [askE] using congrArg Entry.v h'
    rw [hu]; omega
  obtain ⟨iq, z', q, hq, Dq⟩ := waited R Dg (by decide) hr hlt
  obtain ⟨sg, h4, h5, h6⟩ := write_seen R (u := u) D hc1 hi he Dq rfl le_rfl rfl
  have hne : w ≠ w' := by
    rintro rfl
    obtain ⟨rfl, -⟩ := Event.unit.inj (he.symm.trans he')
    obtain ⟨rfl, h, -⟩ := Event.own.inj (D.ev.symm.trans D'.ev)
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    have := congrArg Entry.v (Option.some.inj (D.tag.symm.trans D'.tag))
    simp only [askE] at this; omega
  refine .into (f := sg) (g := g) hne h4 h5 (.shared Dg.ev h1 (h2.trans (W.cta_own Dg.ev).symm) fun l hl => by rw [W.cta_own Dg.ev]; exact h3 l hl)
    (BasePath.along (h6.trans (W.path Dq.ev Dg.ev (.inl hq))) _) ((hg w (.inr (by simp [Exec.Writes, acc?, he, Op.writes])) (ask_async D he).2.2).trans ((IssueEdge.base ⟨(obj_unit he').trans rfl, by simp [issueOf, he']⟩).along _))

end Ans

/-- **The 32 bytes of the two answers' slots**: request after request. -/
theorem held_answers (R : W.Right) (hc : c < k.nctas) (hp : 352 ≤ p ∧ p < 384) : Held W.H (sm c p) W.Done := by
  have mem {e : E} (hi : ¬W.H.IsInit e) (hl : W.H.In e (sm c p)) := touch R hi hl hp
  refine held_of_plain (T := Touch W c ((p - 352) / 16)) W.ha mem ?_ ?_ ?_ ?_ ?_ ?_
  · have hin : sm c p ∈ by_ c (respAt ((p - 352) / 16)) 16 := sm_mem.2 ⟨rfl, by unfold respAt; omega, by unfold respAt; omega⟩
    rintro e (⟨-, -, -, -, he⟩ | ⟨D, -⟩)
    · simpa [Exec.In, Exec.fp, he] using hin
    · simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hin
  · intro w hi hl; rw [W.init_sm hi hl]; rfl
  · rintro e (⟨-, -, -, -, he⟩ | ⟨D, -⟩)
    · simp [Exec.Data, obj, strong, acc?, scope?, he, Op.obj, Op.scope?, Op.defined]
    · exact .read D.ev
  · rintro e (⟨-, -, -, -, he⟩ | ⟨D, -⟩) hw
    · exact ⟨_, by simp [Exec.wv, acc?, he]; rfl⟩
    · simp [Exec.Writes, acc?, D.ev, Op.mapR, Op.writes] at hw
  · rintro a b (@⟨t, i, v, n, i0, _, D, hc1, hi, hs, he⟩ | ⟨D, -⟩) hb hw hne hu
    swap; · simp [Exec.Writes, acc?, D.ev, Op.mapR, Op.writes] at hw
    rcases hb with @⟨t', i', v', n', i1, _, D', hc', hi', hs', he'⟩ | @⟨u, i', j, v', z, _, D', hc', hr, hs'⟩
    · rcases Nat.lt_trichotomy v v' with h | rfl | h
      · exact .inl (write_write R hc D hc1 hi hs he D' hc' hs' he' h)
      · have e1 : t.1.val = t'.1.val := by
          rw [← W.set.bl_rk t.1.isLt, ← W.set.bl_rk t'.1.isLt, (only (R.mem D).1).2.1, (only (R.mem D').1).2.1, ← W.set.bl_bl t.1.isLt (W.set.rk_lt c) (by decide), ← W.set.bl_bl t'.1.isLt (W.set.rk_lt c) (by decide), hc1, hc']
        obtain rfl := ask_same R D D' (Fin.ext e1)
        obtain rfl := R.same D D'
        obtain rfl := World.name_inj (hi.trans hi'.symm)
        exact (hu ⟨_, by simp [issueOf, he]; rfl, by simp [issueOf, he']⟩).elim
      · exact .inr (write_write R hc D' hc' hi' hs' he' D hc1 hs he h)
    · rcases Nat.lt_or_ge v' v with h | h
      · exact .inr (read_write R D hc1 hs he D' hc' hr hs' h)
      · exact .inl (write_read R D hc1 hi hs he D' hc' hr hs' h)
  · rintro e (⟨-, -, -, -, he⟩ | @⟨u, i', j, v, z, _, D, hc', hr, hs⟩) hrd
    · simp [Exec.Reads, acc?, he, Op.reads] at hrd
    obtain ⟨iq, z', q, hq, Dq⟩ := waited R D (by decide) hr (got_lt R D)
    obtain ⟨t, i1, n, i0, sg, z1, D1, -, ht, hi, -, -, -⟩ := heard_ans R Dq rfl le_rfl rfl
    have hc1 : bl k t.1 (rk k u.1) = u.1 := by rw [ht, W.set.bl_bl u.1.isLt (by decide) (W.set.rk_lt _), W.set.bl_rk u.1.isLt]
    obtain ⟨w, hw⟩ := ask_write R D1 rfl (W.set.rk_lt u.1) hi
    rw [hc1, hs] at hw
    rw [hc'] at hw hi hc1
    exact ⟨w, .ask D1 hc1 hi hs hw, by simp [Exec.Writes, acc?, hw, Op.writes], (by rintro rfl; rw [D.ev] at hw; cases hw), write_read R D1 hc1 hi hs hw D hc' hr hs le_rfl⟩

end Lachesis.GemmListener
