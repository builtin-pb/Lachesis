import Kernels.MoeGemmSecond.CellProt

/-! # The words of the barriers and of the meetings -/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g g' β κ κ' q r : Nat} {x x' : Entry} {e e' a b f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- What an access at a barrier's bytes is, the barrier being one that threads use: what set it up, a test, a wait or an arrival. -/
inductive Kind (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (w : Wd) (z e : E) : Prop
  | set_ (h : e = z)
  | test {t x i q s v} (D : Do k d runs P ts H t x i 0 (.acc ⟨mb w.blk w.off, .read (.strong .relaxed s) (.test (.parity q)) v⟩) e) (hc : t.1.val = w.blk)
  | wait {t x i m s v} (hw : (bars k d runs P ts H).wait w m e) (D : Do k d runs P ts H t x i 1 (.acc ⟨mb w.blk w.off, .read (.strong .acquire s) (.wait (.parity (odd m))) v⟩) e) (hc : t.1.val = w.blk)
  | arr {t x up i0 m p} (h : (bars k d runs P ts H).arr w m p e) (hh : Hit k d runs P ts H t x w.blk w.off up e i0) (hf : H.fp e = mb w.blk w.off)

/-- The bytes of a barrier that no thread uses hold what set it up; those of another, its word. -/
theorem at_word (hp : 212992 ≤ p ∧ p < 213232) (hi : ¬H.IsInit e) (hl : H.In e (sm c p)) :
    (∃ (u : Thread k) (i : Nat) (n : MbCount) (o : Nat), u.1.val = c ∧ H.ev e = .own u (u, i) 0 (.acc ⟨mb c o, .fresh n⟩) ∧ ∀ e', ¬H.IsInit e' → H.In e' (sm c p) → e' = e) ∨
    ∃ w z, w.Ok ∧ w.blk = c ∧ (w.off ≤ p ∧ p < w.off + 8) ∧ (bars k d runs P ts H).Word H w z ∧ (∃ (u : Thread k) (i : Nat) (n : MbCount), u.1.val = w.blk ∧ H.ev z = .own u (u, i) 0 (.acc ⟨mb w.blk w.off, .fresh n⟩)) ∧ ∀ e', ¬H.IsInit e' → H.In e' (sm c p) → Kind k d runs P ts H w z e' := by
  -- a barrier that is used
  have used {w : Wd} {t : Thread k} {x : Entry} {i j : Nat} {r : Rec} {y : Ev Loc} {a : E} (hw : w.Ok) (hb : w.blk = c) (ho : w.off ≤ p ∧ p < w.off + 8) (hs : Seen k d runs P ts t i x r) (hev : H.ev a = .own t (t, i) j y) (hx : x.ph = 1) (hc : ld t.1 = ld w.blk) :
      ∃ w z, w.Ok ∧ w.blk = c ∧ (w.off ≤ p ∧ p < w.off + 8) ∧ (bars k d runs P ts H).Word H w z ∧ (∃ (u : Thread k) (i : Nat) (n : MbCount), u.1.val = w.blk ∧ H.ev z = .own u (u, i) 0 (.acc ⟨mb w.blk w.off, .fresh n⟩)) ∧ ∀ e', ¬H.IsInit e' → H.In e' (sm c p) → Kind k d runs P ts H w z e' := by
    obtain ⟨z, hz, u, iz, n, hez⟩ := W.word_ hw hs hev hx hc
    have huc : u.1.val = w.blk := by
      have hlz : H.In z (sm c p) := by simp only [Exec.In, Exec.fp, hez, Ev.fp, hb]; exact mem_by.2 ⟨p, rfl, ho.1, ho.2⟩
      cases W.at_bar hp (not_init_own hez) hlz with
      | init hs' ha hc' hp' he => have := (Event.own.inj (he.symm.trans hez)).1; subst this; rw [hb]; exact hc'
      | test hs' ha hc' hp' he' => rw [hez] at he'; simp at he'
      | stay hc' hp' h => obtain ⟨i, r, v, hs', ha, he'⟩ := h; rw [hez] at he'; simp at he'
      | hit hp' h =>
        obtain ⟨q, s, b, v, h1, -⟩ := h.acc
        simp [acc?, hez, Op.mapR] at h1; obtain ⟨rfl, h1⟩ := h1; cases h1
    refine ⟨w, z, hw, hb, ho, hz, ⟨u, iz, n, huc, hez⟩, fun e' hi' hl' => ?_⟩
    have hb0 := Wd.bar hw
    cases W.at_bar hp hi' hl' with
    | @init t' i' x' r' o' n' hs' ha hc' hp' he =>
      refine .set_ ?_
      have hlz : H.In z (sm c p) := by simp only [Exec.In, Exec.fp, hez, Ev.fp, hb]; exact mem_by.2 ⟨p, rfl, ho.1, ho.2⟩
      rcases hz.cover e' (by simp [Exec.Writes, acc?, he, Op.writes]) ⟨_, hl', hlz⟩ with ⟨h, -⟩ | h | ⟨m, p, h⟩
      · exact (hi' h).elim
      · exact h
      · obtain ⟨t, x, i0, -, -, hh, -⟩ := W.arr_upd h
        obtain ⟨q, s, b, v, h1, -⟩ := hh.acc
        simp [acc?, he, Op.mapR] at h1; obtain ⟨rfl, h1⟩ := h1; cases h1
    | @test t' i' x' r' o' q s v hs' ha hc' hp' he =>
      have ho' := W.off hs'; unfold Off at ho'; rw [ha] at ho'
      obtain rfl := W.bar_eq hb0 ho' ho hp'
      rw [← hb] at he hc'
      exact .test ⟨⟨_, hs'⟩, he⟩ hc'
    | @stay t' x' o' q s hc' hp' h =>
      obtain ⟨i, r, v, hs', ha, he⟩ := id h
      obtain ⟨w', m, hw', hwt, rfl, rfl, -⟩ := W.stay_seat hs' ha
      obtain rfl := Wd.ext hw hw' (by rw [hb, ← hc', hwt.2.1]) (W.bar_eq hb0 (Wd.bar hw') ho hp')
      have he' := he
      rw [show t'.1.val = w.blk from hwt.2.1] at he
      exact .wait (s := s) (v := v) ⟨hw, t', x', s, hwt, i, r, v, hs', ha, he'⟩ ⟨⟨_, hs'⟩, he⟩ hwt.2.1
    | @hit t' x' o' up i0 hp' h =>
      obtain ⟨w', _, _, hw', -, hb', ho'', -⟩ := W.seat h
      obtain rfl := Wd.ext hw hw' (by rw [hb, hb']) (W.bar_eq hb0 (Wd.bar hw') ho (ho'' ▸ hp'))
      rw [hb', ho''] at h
      obtain ⟨m, p1, harr, -⟩ := W.arr_of hw h
      obtain ⟨_, _, _, _, -, -, hf, -⟩ := h.acc
      exact .arr harr h hf
  by_cases h : ∃ e', ¬H.IsInit e' ∧ H.In e' (sm c p) ∧ ∀ (u : Thread k) (i : Nat) (n : MbCount) (o : Nat), H.ev e' ≠ .own u (u, i) 0 (.acc ⟨mb c o, .fresh n⟩)
  · right
    obtain ⟨e', hi', hl', hn⟩ := h
    cases W.at_bar hp hi' hl' with
    | init hs' ha hc' hp' he => exact (hn _ _ _ _ he).elim
    | @test t' i' x' r' o' q s v hs' ha hc' hp' he =>
      obtain ⟨w', m, hw', hwt, rfl, rfl, -⟩ := W.stay_seat hs' ha
      exact used hw' (by rw [← hc', hwt.2.1]) hp' hs' he hwt.1 (by rw [hwt.2.1])
    | @stay t' x' o' q s hc' hp' h =>
      obtain ⟨i, r, v, hs', ha, he⟩ := id h
      obtain ⟨w', m, hw', hwt, rfl, rfl, -⟩ := W.stay_seat hs' ha
      exact used hw' (by rw [← hc', hwt.2.1]) hp' hs' he hwt.1 (by rw [hwt.2.1])
    | @hit t' x' o' up i0 hp' h =>
      obtain ⟨w', _, _, hw', hat, hb', ho'', -⟩ := W.seat h
      obtain ⟨i, r, y, hs', hev⟩ := h.src
      exact used hw' hb'.symm (ho'' ▸ hp') hs' hev hat.1 (Wd.At.ld hw' hat)
  · left
    push Not at h
    obtain ⟨u, i, n, o, he⟩ := h e hi hl
    have key {e : E} (hi : ¬H.IsInit e) (hl : H.In e (sm c p)) : ∃ (t : Thread k) (i : Nat) (x : Entry) (r : Rec) (o : Nat) (n : MbCount), Seen k d runs P ts t i x r ∧ x.act = .init o n.1 ∧ t.1.val = c ∧ (o ≤ p ∧ p < o + 8) ∧ o % 8 = 0 ∧ H.ev e = .own t (t, i) 0 (.acc ⟨mb c o, .fresh n⟩) := by
      obtain ⟨u, i, n, o, he⟩ := h e hi hl
      cases W.at_bar hp hi hl with
      | @init t' i' x' r' o' n' hs' ha hc' hp' he' =>
        have ho := W.off hs'; unfold Off at ho; rw [ha] at ho
        exact ⟨t', i', x', r', o', n', hs', ha, hc', hp', (show ∀ p ∈ inits, p.1 % 8 = 0 from by decide) _ ho, he'⟩
      | test hs' ha hc' hp' he' => rw [he] at he'; simp at he'
      | stay hc' hp' h => obtain ⟨i, r, v, hs', ha, he'⟩ := h; rw [he] at he'; simp at he'
      | hit hp' h =>
        obtain ⟨q, s, b, v, h1, -⟩ := h.acc
        simp [acc?, he, Op.mapR] at h1; obtain ⟨rfl, h1⟩ := h1; cases h1
    obtain ⟨t1, i1, x1, r1, o1, n1, hs1, ha1, hc1, hp1, h81, he1⟩ := key hi hl
    refine ⟨t1, i1, n1, o1, hc1, he1, fun e' hi' hl' => ?_⟩
    obtain ⟨t2, i2, x2, r2, o2, n2, hs2, ha2, hc2, hp2, h82, he2⟩ := key hi' hl'
    obtain rfl : o1 = o2 := by omega
    subst hc1
    exact (W.init_once (c1 := 0) hs1 hs2 ha1 ha2 (Fin.ext hc2.symm) he1 he2).symm

/-- What a read of a barrier returns is a state of it. -/
theorem state_of {w : Wd} {z : E} (hw : (bars k d runs P ts H).Word H w z) (hr : Plan.Reading H z e) : ∃ s, H.rv e = .mbar s := by
  obtain ⟨s, hs⟩ := hw.source W.rules W.ha hr
  have ih : (bars k d runs P ts H).EarlierGood H e := fun _ _ => W.rules.good W.ha _
  obtain ⟨m, S, hh⟩ := ih.history W.rules W.ha hw hr hs
  have := hh.read W.ha hw hr hs
  rw [this]
  change ∃ s, w.mode.state m S = .mbar s
  cases w <;> simp only [Wd.mode] <;> (try split) <;> exact ⟨_, rfl⟩

variable (hX : (k.prog d).Executes runs H) {done : Prop} (hL : done → Done k d runs F' z)
include hX hL

/-- **A barrier's bytes are used well.** -/
theorem protect_mb (hp : 212992 ≤ p ∧ p < 213232) (hc : c < 148) (hi : ¬H.IsInit e) (hl : H.In e (sm c p)) : H.Protected (sm c p) done := by
  have hsp := (W.sp_sm c p)
  have fresh {a : E} {u : Thread k} {i o : Nat} {n : MbCount} (h : H.ev a = .own u (u, i) 0 (.acc ⟨mb c o, .fresh n⟩)) : ¬H.Reads a ∧ (∀ op ∈ H.acc? a, op.2.defined) ∧ (H.wv a).owed = false ∧ (u.1.val = c → H.originCta a = c) :=
    ⟨by simp [Exec.Reads, acc?, h, Op.reads], by intro op hop; simp [acc?, h, Op.mapR] at hop; subst hop; rfl, by simp [Exec.wv, acc?, h, Op.mapR]; rfl, fun hu => by rw [originCta, h]; exact (W.cta_own h).trans hu⟩
  have left0 {a : E} (hi : H.IsInit a) (hl : H.In a (sm c p)) : (H.wv a).obj = false := by rw [W.init_val hi hl, sm_eq]; rfl
  rcases W.at_word hp hi hl with ⟨u, i, n, o, hu, he, all⟩ | ⟨w, z0, hw, rfl, ho, hz, ⟨u, iz, n, huc, hez⟩, kinds⟩
  · obtain ⟨h1, h2, h3, h4⟩ := fresh he
    refine ⟨fun {a b} hne _ _ ha hb hla hlb _ => (hne ((all a ha hla).trans (all b hb hlb).symm)).elim, fun {r w} hr hi _ hl _ _ => ?_, fun _ {a} hi _ hl op hop => ?_, fun {a b} hco _ hobj _ hi hl hl' => ?_, fun _ _ _ _ _ _ => by rw [hsp.1]; exact nofun, fun _ a hr => ?_, fun _ _ {a} _ hi hl _ => ?_⟩
    · rw [all r hi hl] at hr; exact (h1 hr).elim
    · rw [all a hi hl] at hop; exact h2 op hop
    · by_cases hia : H.IsInit a
      · rw [left0 hia hl] at hobj; cases hobj
      · have := (all a hia hl).trans (all b hi hl').symm
        exact (W.ha.wf.co_irrefl _ (this ▸ hco)).elim
    · have := all a hr.not_init hr.2.1
      subst this
      exact (hr.2.2.2 (by rw [h4 hu, hsp.2])).elim
    · rw [all a hi hl]; exact h3
  · obtain ⟨h1, h2, h3, h4⟩ := fresh hez
    have hfz : H.fp z0 = mb w.blk w.off := by simp [Exec.fp, hez, Ev.fp]
    have hiz : ¬H.IsInit z0 := not_init_own hez
    have samef {a : E} (h : H.fp a = mb w.blk w.off) : H.SameFp a z0 := fun l => by rw [Exec.In, Exec.In, h, hfz]
    -- all but what set it up read the barrier's state
    have rd {a : E} (ha : ¬H.IsInit a) (hla : H.In a (sm w.blk p)) : a = z0 ∨ Plan.Reading H z0 a ∧ H.obj a = true := by
      cases kinds a ha hla with
      | set_ h => exact .inl h
      | test D => exact .inr ⟨⟨by simp [Exec.Reads, acc?, D.ev, Op.reads], ha, .inl (by simp [Exec.obj, acc?, D.ev, Op.obj, Cond.obj]), samef (by simp [Exec.fp, D.ev, Ev.fp])⟩, by simp [Exec.obj, acc?, D.ev, Op.obj, Cond.obj]⟩
      | wait hw D => exact .inr ⟨⟨by simp [Exec.Reads, acc?, D.ev, Op.reads], ha, .inl (by simp [Exec.obj, acc?, D.ev, Op.obj, Cond.obj]), samef (by simp [Exec.fp, D.ev, Ev.fp])⟩, by simp [Exec.obj, acc?, D.ev, Op.obj, Cond.obj]⟩
      | arr h hh hf =>
        have := (W.rules.update h).modifies (Mode.upd_obj ..)
        exact .inr ⟨⟨this.reads, ha, .inl this.obj, samef hf⟩, this.obj⟩
    have writes {a : E} (ha : ¬H.IsInit a) (hla : H.In a (sm w.blk p)) (hwr : H.Writes a) : a = z0 ∨ (bars k d runs P ts H).Arr w a := by
      cases kinds a ha hla with
      | set_ h => exact .inl h
      | test D => simp [Exec.Writes, acc?, D.ev, Op.writes] at hwr
      | wait hw D => simp [Exec.Writes, acc?, D.ev, Op.writes] at hwr
      | arr h => exact .inr ⟨_, _, h⟩
    have zc {b : E} (hb : ¬H.IsInit b) (hlb : H.In b (sm w.blk p)) (hne : z0 ≠ b) : H.Cause z0 b := by
      obtain ⟨h, -⟩ := (rd hb hlb).resolve_left (Ne.symm hne)
      exact (hz.first b h.reads h.fp hb).resolve_left hiz
    refine ⟨fun {a b} hne hwr _ ha hb hla hlb _ => ?_, fun {r w} hr hi ho _ _ _ => ?_, fun _ {a} hi _ hl op hop => ?_, fun {a b} hco _ hobj hwo hi hl hl' => ?_, fun _ _ _ _ _ _ => by rw [hsp.1]; exact nofun, fun hd a hr => ?_, fun _ _ {a} hwr hi hl _ => ?_⟩
    · rcases writes ha hla hwr with rfl | harr
      · exact .inr (.inl (zc hb hlb hne))
      · rcases rd hb hlb with rfl | ⟨h, -⟩
        · exact .inr (.inr (.inl (zc ha hla hne.symm)))
        · exact .inl (hz.atomic a harr b h.reads h.fp hb)
    · rcases rd hi ‹_› with rfl | ⟨-, h⟩
      · exact (h1 hr).elim
      · rw [h] at ho; cases ho
    · cases kinds a hi hl with
      | set_ h => subst h; exact h2 op hop
      | test D => exact W.rules.test_defined W.ha hz (Wd.named _) (samef (by simp [Exec.fp, D.ev, Ev.fp])) D.ev op hop
      | wait hw D =>
        obtain ⟨s, hs⟩ := W.state_of hz ((rd hi hl).resolve_left (by rintro rfl; have := hez.symm.trans D.ev; simp at this)).1
        simp [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] at hs
        subst hs
        simp [acc?, D.ev, Op.mapR] at hop; subst hop
        simp [Op.defined, Cond.eval]
      | arr h => exact ((W.rules.good W.ha a).arr h).defined op hop
    · by_cases hia : H.IsInit a
      · rw [left0 hia hl] at hobj; cases hobj
      have hbz : b = z0 := (rd hi hl').resolve_right fun h => hwo.2 h.1.reads
      subst hbz
      rcases writes hia hl (W.ha.wf.co_wf _ _ hco).1 with rfl | harr
      · exact W.ha.wf.co_irrefl _ hco
      · exact W.ha.co_cycle hco (hz.init_co W.rules W.ha harr)
    · rw [hsp.2]
      have loc {t : Thread k} {x : Entry} {i j : Nat} {y : Ev Loc} (D : Doo t x i j y a) (h : t.1.val = w.blk) : H.InLifetime w.blk a := (hr.2.2.2 (by rw [hsp.2, originCta, D.ev]; exact (W.cta_own D.ev).trans h)).elim
      cases kinds a hr.not_init hr.2.1 with
      | set_ h => subst h; exact (hr.2.2.2 (by rw [hsp.2]; exact h4 huc)).elim
      | test D h => exact loc D h
      | wait _ D h => exact loc D h
      | @arr t x up i0 m p1 h hh hf =>
        obtain ⟨-, -, hat, -⟩ : ∃ q : Nat, w.Ok ∧ w.At m p1 t x ∧ True := by
          obtain ⟨m', p', harr', -, -, hat', -⟩ := W.arr_of hw hh
          have := W.rules.seat h harr'
          obtain ⟨rfl, rfl⟩ := this
          exact ⟨0, hw, hat', trivial⟩
        have hld := Wd.At.ld hw hat
        have hbig : 1 < x.at_ k t.1 := by have := W.past_big (k := k) (d := d) t.1; unfold Entry.at_ Entry.key; rw [hat.1]; omega
        obtain ⟨i, y, D⟩ := hh.do_
        have hne : t.1.val ≠ w.blk := fun h => hr.2.2.2 (by
          rw [hsp.2, originCta]
          cases hh with
          | own hs ha he => rw [he]; exact (W.cta_own he).trans h
          | sig hs ha hi he => rw [he]; exact (W.cta_own hi).trans h
          | com hs ha hc' hi he => rw [he]; exact (W.cta_own hi).trans h)
        refine W.life (hL hd) hX hld.symm hc D hbig ?_ fun u x' i' w' b hu Db => W.last_sig Db hh hne (by rw [hld, hu])
        cases hh with
        | own => exact .inl rfl
        | sig hs ha hi he => exact .inr (by simp [issueOf, he])
        | com hs ha hc' hi he => exact .inr (by simp [issueOf, he])
    · rcases writes hi hl hwr with rfl | ⟨m, p1, h⟩
      · exact h3
      · obtain ⟨m', S, hh⟩ := ((W.rules.good W.ha a).arr h).history
        rw [hh.value]
        change (w.mode.state m' S).owed = false
        cases w <;> simp only [Wd.mode] <;> (try split) <;> rfl
end Play
end Lachesis.MoeGemmSecond
