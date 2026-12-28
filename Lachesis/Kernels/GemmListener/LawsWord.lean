import Kernels.GemmListener.LawsPast
import Proofs.Kit.Protocol.Prefix

/-! # Each barrier's word: what sets it up, and that all else done there is of the plan -/

namespace Lachesis.GemmListener
open Front Ring

variable {k : KLaunch} {d : KDecoded}

/-- A barrier's bytes, whole. -/
def Whole (fp : Fp) : Prop := (∃ c o, o < 352 ∧ o % 8 = 0 ∧ fp = mb c o) ∨ ∃ c i, fp = [.bar c i]

theorem Whole.eq {fp fp' : Fp} {l : Loc} (h : Whole fp) (h' : Whole fp') (hl : l ∈ fp) (hl' : l ∈ fp') : fp = fp' := by
  rcases h with ⟨c, o, -, h, rfl⟩ | ⟨c, i, rfl⟩ <;> rcases h' with ⟨c', o', -, h', rfl⟩ | ⟨c', i', rfl⟩
  · obtain ⟨p, rfl, h1, h2⟩ := mem_by.1 hl
    obtain ⟨rfl, h3, h4⟩ := sm_mem.1 hl'
    obtain rfl : o = o' := by omega
    rfl
  · obtain ⟨p, rfl, h1, h2⟩ := mem_by.1 hl
    rw [sm_eq] at hl'; exact nomatch List.mem_singleton.1 hl'
  · obtain ⟨p, rfl, h1, h2⟩ := mem_by.1 hl'
    rw [sm_eq] at hl; exact nomatch List.mem_singleton.1 hl
  · cases List.mem_singleton.1 hl; cases List.mem_singleton.1 hl'; rfl
theorem Whole.word {fp : Fp} {l : Loc} (h : Whole fp) (hl : l ∈ fp) : InWord l := by
  rcases h with ⟨c, o, h1, h, rfl⟩ | ⟨c, i, rfl⟩
  · obtain ⟨p, rfl, h2, h3⟩ := mem_by.1 hl; exact .inl ⟨_, _, by omega, rfl⟩
  · cases List.mem_singleton.1 hl; exact .inr ⟨_, _, rfl⟩
theorem Whole.some {fp : Fp} (h : Whole fp) : ∃ l, l ∈ fp := by
  rcases h with ⟨c, o, -, -, rfl⟩ | ⟨c, i, rfl⟩
  · exact ⟨_, mb_self c o⟩
  · exact ⟨_, .head _⟩

theorem Wd.whole {w : Wd} (h : w.Ok k) : Whole w.place := by
  cases w <;> simp only [Wd.Ok, Wd.place] at h ⊢ <;> first | exact .inr ⟨_, _, rfl⟩ | (refine .inl ⟨_, _, ?_, ?_, rfl⟩ <;> spots <;> omega)

theorem Own.whole {c w l W V : Nat} {x : Entry} (hx : Stand k c w l W V x) {j : Nat} {b : Access Loc Empty .thread} (h : Own k c x.act j b) : Whole b.fp := by
  unfold Stand at hx
  generalize x.act = a at *
  have hs : setAt.length = 43 := rfl
  cases h
  case init => have := (List.getElem?_eq_some_iff.1 hx.2.2.2.2).1; exact .inl ⟨_, _, by omega, hx.2.2.2.1, rfl⟩
  case barArr | barSync | barWait => exact .inr ⟨_, _, rfl⟩
  case query => exact .inl ⟨_, _, by omega, hx.2.1, rfl⟩
  all_goals
    dsimp only at hx
    refine .inl ⟨_, _, ?_, ?_, rfl⟩ <;> spots <;> omega

theorem Reaches.whole {c w l W V : Nat} {x : Entry} (hx : Stand k c w l W V x) {fp : Fp} {up : Upd} (h : Reaches k c x.act fp up) : Whole fp := by
  unfold Stand at hx
  generalize x.act = a at *
  cases h
  case barArr | barSync => exact .inr ⟨_, _, rfl⟩
  all_goals
    dsimp only at hx
    refine .inl ⟨_, _, ?_, ?_, rfl⟩ <;> spots <;> omega

/-- What reaches an `mbarrier` is in a square, or behind the last. -/
theorem Reaches.late {c w l W V : Nat} {x : Entry} (hx : Stand k c w l W V x) {c' o : Nat} {up : Upd} (h : Reaches k c x.act (mb c' o) up) : 0 < x.v := by
  unfold Stand at hx
  generalize x.act = a at *
  generalize hf : mb c' o = fp at h
  cases h
  case barArr | barSync => exact (by_bar hf).elim
  all_goals dsimp only at hx; simp only [Entry.InSq, Entry.InStep] at hx; omega

theorem seat_near {w : Wd} {t : Thread k} {x : Entry} {m p : Nat} (h : w.Seat m p t x) : bl k t.1 0 = bl k w.blk 0 := by
  cases w <;> simp only [Wd.Seat] at h <;> first | exact h.1 | rw [h.1]

theorem Wd.fresh {w : Wd} (h : ∀ c i, w ≠ .bar c i) : (w.mode k).state 0 ∅ = .mbar (MbState.fresh (w.count k)) := by
  cases w <;> first | exact (h _ _ rfl).elim | simp [Wd.mode, Mode.state, Mode.came, Mode.debt, Mode.brought, MbState.fresh, Wd.count]

/-- What is not the beginning's at a barrier: its setting up, a read of its state, or an arrival. -/
inductive World.At {E : Type} (W : World k d E) (fp : Fp) (e : E) : Prop
  | set {t : Thread k} {i : Nat} {x : Entry} {n : MbCount} (D : W.Do t i x 0 (.acc ⟨fp, .fresh n⟩) e) (h : ∃ o, fp = mb t.1 o)
  | read {t : Thread k} {i j : Nat} {x : Entry} {s : Strength Rd} {u : Use .thread} {v : Val} (D : W.Do t i x j (.acc ⟨fp, .read s u v⟩) e) (hu : ∃ c, c.obj = true ∧ (u = .test c ∨ u = .wait c)) (h : ∀ c o, fp = mb c o → t.1.val = c ∧ 0 < x.v)
  | hit {t : Thread k} {i : Nat} {x : Entry} {up : Upd} {i0 : E} (h : W.Hit t i x fp up e i0)

theorem Did.meets {c w l p m m' : Nat} {a : Act} {q q' : St} {r : Rec} (h : Did k d c w l p m a q r m' q') (h0 : q.ptr = 0) {j n : Nat} {lo : Loc} {o : Offer} {ins : Offers} (hb : (r.own[j]?).bind (·[n]?) = some (.meet lo o ins)) : lo = .meet c w full m := by
  obtain ⟨st, h1, h2⟩ := bind_mem hb
  have h3 := List.mem_flatten.2 ⟨st, h1, h2⟩
  clear hb h1 h2
  cases h
  case loose h _ _ _ => exact (h h0).elim
  case relinquish | dealloc => split at h3 <;> split at h3 <;> simp [met] at h3 <;> exact h3.1
  case allocLane | allocEven | allocOdd => (try split at h3) <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h3 <;> exact h3.1
  all_goals first | (simp [met] at h3; done) | (simp [met] at h3; exact h3.1)

namespace World
variable {E : Type} {W : World k d E} {t : Thread k} {i j : Nat} {x : Entry} {e i0 : E} {fp : Fp} {up : Upd} {l : Loc} {y : Ev Loc} {w : Wd}

theorem Right.at_barrier (R : W.Right) (hi : ¬W.H.IsInit e) (hl : W.H.In e l) (hf : l ∈ fp) (hw : Whole fp) : W.At fp e := by
  have hW := hw.word hf
  cases hev : W.H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r j y =>
    have hl' : l ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      obtain ⟨i, x, rfl, D, ho, -⟩ := R.own_at hev hl' hW
      have hs := R.stand D
      have he := (ho.whole hs).eq hw hl' hf
      obtain ⟨fp', op⟩ := b
      obtain rfl : fp' = fp := he
      have ho' := ho
      unfold Stand at hs
      generalize x.act = a at ho hs
      cases ho with
      | init n => exact .set D ⟨_, rfl⟩
      | test | query => exact .read D ⟨_, rfl, .inl rfl⟩ fun c o h => ⟨(mb_inj h).1, by simp only [Entry.InSq, Entry.InStep] at hs; omega⟩
      | wait => exact .read D ⟨_, rfl, .inr rfl⟩ fun c o h => ⟨(mb_inj h).1, by simp only [Entry.InSq, Entry.InStep] at hs; omega⟩
      | barWait => exact .read D ⟨_, rfl, .inr rfl⟩ fun c o h => (by_bar h.symm).elim
      | arrive | barArr | barSync => exact .hit (.own D)
    | meet m o ins =>
      exfalso
      obtain rfl : l = m := by simpa [Ev.fp] using hl'
      obtain ⟨i, rc, n, rfl, h1, h2, h3⟩ := R.own hev
      rcases h3 with ⟨-, -, h | ⟨st, h, hq⟩⟩ | ⟨x, h⟩ | ⟨x, -, -, -, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
      · rw [h] at h2; cases h2
      · obtain ⟨st', h4, h5⟩ := bind_mem h2
        rw [h] at h4; obtain rfl := List.mem_singleton.1 h4
        exact hq _ h5
      · obtain ⟨_, hd⟩ := h.did
        exact meet_word (hd.meets h.ptr h2 ▸ hW)
      · cases h; exact meet_word hW
      · cases h
    | _ => simp [Ev.fp] at hl'
  | unit i0 b =>
    have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    obtain ⟨name, -, -, hn, -⟩ := id W.he
    obtain ⟨t, i, x, a, u, n, b0, D, -, hs, hb⟩ := R.unit_at hev hl' hW hn
    obtain ⟨up, v, h0⟩ : ∃ up v, b = .signal b.fp up v := by
      obtain ⟨fp', op⟩ := b
      clear D
      generalize x.act = c at hs
      cases hs <;> (simp only [Access.signal, Access.mk.injEq] at hb; obtain ⟨-, hb⟩ := hb; cases op <;> simp [Op.mapR] at hb; obtain ⟨rfl, rfl, rfl, rfl⟩ := hb; exact ⟨_, _, rfl⟩)
    have h : W.Hit t i x b.fp up e i0 := .unit D (h0 ▸ hev)
    have he := ((R.hit h hl' hW).1.whole (R.stand D)).eq hw hl' hf
    exact .hit (he ▸ h)

/-- **Every update of a barrier in use is of the plan.** -/
theorem Right.arr_of (R : W.Right) (hw : w.Ok k) (h : W.Hit t i x w.place up e i0) : ∃ m p, W.bars.arr w m p e ∧ w.Seat m p t x := by
  obtain ⟨l, hl⟩ := (Wd.whole hw).some
  obtain ⟨hr, -, -, ⟨j, y, D⟩, -⟩ := R.hit h hl ((Wd.whole hw).word hl)
  obtain ⟨m, p, hs, rfl, hp⟩ := seat_of W.set hw (R.stand D) hr
  exact ⟨m, p, ⟨hw, hp, t, i, x, i0, hs, h⟩, hs⟩
end World
end Lachesis.GemmListener
