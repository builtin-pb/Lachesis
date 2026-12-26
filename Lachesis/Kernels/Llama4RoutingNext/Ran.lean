import Kernels.Llama4RoutingNext.Use
import Proofs.Kit.LemLast

/-! # What a thread did has its events, and a load of a shared word returns its last store -/

namespace Lachesis.Llama4RoutingNext
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E}
  {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {F' : Thread k → List Entry}

namespace World
variable (W : World k d runs G A ts F') {t t' : Thread k} {i i' σ : Nat} {e e' : E} {l : Loc} {fp fp' : Fp} {o o' : Op Empty .thread} {s : Spot} {x : Entry} {as : List Nat}
include W

theorem once (h : (ts t)[i]? = some (.did σ)) (h' : (ts t)[i']? = some (.did σ)) : i = i' := by
  rcases Nat.lt_trichotomy i i' with hl | hl | hl
  · exact absurd ((W.path t).order trace_up h h' rfl hl) (Nat.lt_irrefl _)
  · exact hl
  · exact absurd ((W.path t).order trace_up h' h rfl hl) (Nat.lt_irrefl _)

theorem rec_of (hx : x ∈ trace k (active k) t (A t)) {a : Act} (hi : x.item = .act a as) (hg : (ts t)[i]? = some (.did x.label)) : ∃ r, (runs t)[i]? = some r ∧ Did (env k d t) x.mt a as r := by
  obtain ⟨r, hr, y, hy, b, bs, h, h1, -, h2⟩ := W.tells hg
  obtain rfl := trace_up.eq hy hx h
  cases hi.symm.trans h1
  exact ⟨r, hr, h2⟩

theorem ev_of {r : Rec} (hr : (runs t)[i]? = some r) {j : Nat} {y : Ev Loc} (h : (r.own[0]?).bind (·[j]?) = some y) : ∃ e, G.ev e = .own t (t, i) 0 y :=
  W.he.own_event (j := j) (by simp [ownAt, hr, h])

theorem ran_st (hx : x ∈ trace k (active k) t (A t)) {n} (hi : x.item = .act (.st fp n) as) (hg : (ts t)[i]? = some (.did x.label)) : ∃ e, G.ev e = .own t (t, i) 0 (.acc ⟨fp, .write .weak n⟩) := by
  obtain ⟨r, hr, hd⟩ := W.rec_of hx hi hg
  cases hd; exact W.ev_of hr (j := 0) rfl

theorem ran_atom (hx : x ∈ trace k (active k) t (A t)) {n} (hi : x.item = .act (.atom fp n) as) (hg : (ts t)[i]? = some (.did x.label)) :
    ∃ e v, G.ev e = .own t (t, i) 0 (.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [n] 4) (some .ret) v⟩) ∧ Loaded 4 v (as.headD 0) ∧
      Acc k A ts t i fp (.rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [n] 4) (some .ret) v) := by
  obtain ⟨r, hr, hd⟩ := W.rec_of hx hi hg
  cases hd
  obtain ⟨e, he⟩ := W.ev_of hr (j := 0) rfl
  exact ⟨e, _, he, by assumption, .atom hx hi hg (by assumption)⟩

theorem ran_ld (hx : x ∈ trace k (active k) t (A t)) {w fps} (hi : x.item = .act (.ld w fps) as) (hg : (ts t)[i]? = some (.did x.label)) {j : Nat} (hf : fps[j]? = some fp) :
    ∃ e v, G.ev e = .own t (t, i) 0 (.acc ⟨fp, .read .weak .ret v⟩) ∧ Loaded w v (as.getD j 0) ∧ Acc k A ts t i fp (.read .weak .ret v) := by
  obtain ⟨r, hr, hd⟩ := W.rec_of hx hi hg
  cases hd with
  | @ld _ _ cs hl hc =>
    obtain ⟨c, hcj⟩ : ∃ c, cs[j]? = some c := ⟨_, List.getElem?_eq_getElem (by rw [hl]; exact (List.getElem?_eq_some_iff.1 hf).1)⟩
    have hz : (fps.zip cs)[j]? = some (fp, c) := List.getElem?_zip_eq_some.2 ⟨hf, hcj⟩
    obtain ⟨e, he⟩ := W.ev_of hr (j := j) (y := .acc ⟨fp, .read .weak .ret c.1⟩) (by simp [hz])
    have ha : (cs.map (·.2))[j]? = some ((cs.map (·.2)).getD j 0) := by simp [List.getD_eq_getElem?_getD, hcj]
    have hld : Loaded w c.1 ((cs.map (·.2)).getD j 0) := by simpa [List.getD_eq_getElem?_getD, hcj] using hc c (List.mem_of_getElem? hcj)
    exact ⟨e, _, he, hld, .ld hx hi hg hf ha hld⟩

/-- An act with one access has one event. -/
theorem same_ev (hx : x ∈ trace k (active k) t (A t)) {a : Act} (hi : x.item = .act a as) (hg : (ts t)[i]? = some (.did x.label)) (ha : (∃ fp n, a = .st fp n) ∨ (∃ fp n, a = .atom fp n) ∨ ∃ w fp, a = .ld w [fp])
    {y y' : Ev Loc} (he : G.ev e = .own t (t, i) 0 y) (he' : G.ev e' = .own t (t, i) 0 y') : e = e' := by
  obtain ⟨pl, hpl⟩ := ev_place W.set W.isRuns.1 W.he
  obtain ⟨i1, h1, h2, h3⟩ := hpl _ _ _ _ _ he
  obtain ⟨i2, h1', h2', -⟩ := hpl _ _ _ _ _ he'
  cases h1; cases h1'
  obtain ⟨r, hr, hd⟩ := W.rec_of hx hi hg
  have one {xs : Ev Loc} (ho : r.own = [[xs]]) : pl e = pl e' := by
    simp only [ownAt, hr, ho, Option.bind_some, List.getElem?_cons_zero] at h2 h2'
    rcases hp : pl e with _ | n <;> rcases hp' : pl e' with _ | n' <;> simp [hp, hp'] at h2 h2' ⊢
  refine h3 e' _ he' ?_
  rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · cases hd; exact one rfl
  · cases hd; exact one rfl
  · cases hd with
    | @ld _ _ cs hl hc =>
      match cs, hl with
      | [c], _ => exact one rfl

theorem bits (l : Loc) (h : s.Has k l) : (G.space l).bits = 8 := by
  rw [W.he.space]
  change (d.V.spaceOf l).bits = 8
  cases s with
  | par => obtain ⟨_, rfl⟩ := h; exact spaceOf_byte_bits d.V _ _ _
  | sh => obtain ⟨_, _, rfl⟩ := mem_sh.1 h; exact spaceOf_byte_bits d.V _ _ _
  | gl =>
    obtain ⟨-, -, h⟩ := h
    obtain ⟨j, -, hl⟩ := mem_gl h
    obtain ⟨_, _, -, -, -, rfl⟩ := allocLoc_byte hl
    rfl

theorem byteAt {l : Loc} (h : s.Has k l) : ∃ p, l.ByteAt p := by
  cases s with
  | par => obtain ⟨_, rfl⟩ := h; exact ⟨_, rfl⟩
  | sh => obtain ⟨_, _, rfl⟩ := mem_sh.1 h; exact ⟨_, rfl⟩
  | gl =>
    obtain ⟨-, -, h⟩ := h
    obtain ⟨j, -, hl⟩ := mem_gl h
    obtain ⟨_, _, -, -, -, rfl⟩ := allocLoc_byte hl
    exact ⟨_, rfl⟩

/-- Who else is at an access's place. -/
theorem use_at (hs : s.Has k l) (hi : ¬G.IsInit e) (hm : G.Writes e) (hl : G.In e l) :
    ∃ t i fp o, G.ev e = .own t (t, i) 0 (.acc ⟨fp, o⟩) ∧ l ∈ fp ∧ Acc k A ts t i fp o ∧ Use k runs A ts t i s fp o := by
  obtain ⟨_, hp⟩ := W.byteAt hs
  obtain ⟨t, i, s', fp, o, hev, hl, hs', hacc, hu⟩ := W.use hi (.inr hm) hl (.inr hm) hp
  obtain rfl := Spot.eq W.set (hs' l hl) hs
  exact ⟨t, i, fp, o, hev, hl, hacc, hu⟩

/-- **A load of a shared word returns the last store of it**: every other write is of an earlier round than that, or of a later one than the load. -/
theorem last {v : Val} {a n i' : Nat} (hr : G.ev e = .own t (t, i) 0 (.acc ⟨fp, .read .weak .ret v⟩)) (ha : Acc k A ts t i fp (.read .weak .ret v)) (hv : Loaded 4 v a)
    (hx : x ∈ trace k (active k) t' (A t')) (hi : x.item = .act (.st fp n) as) (hg : (ts t')[i']? = some (.did x.label)) (hn : n < 2 ^ 32) (hc : t'.1 = t.1) (hlt : x.ph < rnd (runs t) i)
    (hs : ∀ l ∈ fp, s.Has k l) (hlen : fp.length = 4)
    (only : ∀ t2 i2 fp2 o2, Use k runs A ts t2 i2 s fp2 o2 → o2.writes = true → t2.1 = t.1 ∧ (rnd (runs t2) i2 < x.ph ∨ rnd (runs t) i < rnd (runs t2) i2 ∨ t2 = t' ∧ (ts t2)[i2]? = some (.did x.label))) : a = n := by
  obtain ⟨w, hw⟩ := W.ran_st hx hi hg
  have hrnd := W.round_of hx (.inl hg)
  have haw : Acc k A ts t' i' fp (.write .weak n) := .st hx hi hg
  have hc1 := W.cause_round hw hr hc (by rw [hrnd]; exact hlt) haw ha
  have hwv : G.wv w = .num n := by simp [Exec.wv, hw, Exec.acc?]
  have hrv : G.rv e = v := by simp [Exec.rv, hr, Exec.acc?, Op.rv?]
  have : G.rv e = G.wv w := by
    refine LemLast.rv_last W.ha (by simp [Exec.Reads, Exec.acc?, hr, Op.reads]) (by rintro ⟨_, _, h⟩; rw [hr] at h; cases h) (by simp [Exec.Writes, Exec.acc?, hw, Op.writes])
      (by simp [Exec.fp, hw, hr, Ev.fp]) (by rintro ⟨_, _, h⟩; rw [hw] at h; cases h) (by rintro rfl; rw [hw] at hr; cases hr) hc1 ?_ (.inr ⟨n, 8, hwv, ?_, ?_⟩)
    · intro w' hw' ⟨l, hl', hl⟩ hi' hne hne'
      have hl : l ∈ fp := by simpa [Exec.In, Exec.fp, hr, Ev.fp] using hl
      obtain ⟨t2, i2, fp2, o2, hev, hl2, hacc, hu⟩ := W.use_at (hs l hl) hi' hw' hl'
      obtain ⟨hc2, h | h | ⟨rfl, h⟩⟩ := only _ _ _ _ hu (by simpa [Exec.Writes, Exec.acc?, hev] using hw')
      · exact .inl (W.cause_round hev hw (hc2.trans hc.symm) (by rw [hrnd]; exact h) hacc haw)
      · exact .inr (W.cause_round hr hev hc2.symm h ha hacc)
      · obtain rfl := W.once h hg
        exact (hne (W.same_ev hx hi hg (.inl ⟨_, _, rfl⟩) hev hw)).elim
    · intro l hl; exact W.bits l (hs l (by simpa [Exec.fp, hr, Ev.fp] using hl))
    · rw [show G.fp e = fp by simp [Exec.fp, hr, Ev.fp], hlen]; exact hn
  rw [hrv, hwv] at this
  subst this
  rw [hv]; exact Nat.mod_eq_of_lt hn

/-- **A load that no store could reach returns the initial value.** -/
theorem first {v : Val} {w a n : Nat} (hr : G.ev e = .own t (t, i) 0 (.acc ⟨fp, .read .weak .ret v⟩)) (hv : Loaded w v a)
    (hs : ∀ l ∈ fp, s.Has k l) (hlen : fp.length = w) (hinit : ∀ j l, fp[j]? = some l → k.init d l = .num (n / 256 ^ j % 256)) (hn : n < 256 ^ w)
    (only : ∀ t2 i2 fp2 o2, Use k runs A ts t2 i2 s fp2 o2 → o2.writes = false) : a = n := by
  obtain ⟨y, rfl, h⟩ := load_of_inits W.he.upTo W.ha hr hinit fun w l hrf => by
    by_contra hi
    obtain ⟨hw, -, hl', hl⟩ := W.ha.wf.rf_wf w l e hrf
    have hl : l ∈ fp := by simpa [Exec.In, Exec.fp, hr, Ev.fp] using hl
    obtain ⟨t2, i2, fp2, o2, hev, hl2, hacc, hu⟩ := W.use_at (hs l hl) hi hw hl'
    have : o2.writes = true := by simpa [Exec.Writes, Exec.acc?, hev] using hw
    rw [only _ _ _ _ hu] at this; cases this
  rw [hlen, Nat.mod_eq_of_lt hn] at h
  rw [hv, ← h, show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul]

end World
#print axioms World.first
end Lachesis.Llama4RoutingNext
