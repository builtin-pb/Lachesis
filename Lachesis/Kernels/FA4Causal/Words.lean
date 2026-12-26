import Kernels.FA4Causal.Ans
import Kernels.FA4Causal.Alloc

/-! # The words that threads wait on are used well -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' m n p c : Nat} {x x' : Item} {e e' i0 e0 a b : E} {y y' : Ev Loc} {l : Loc} {wd : Wd}
include W

theorem origin (h : Live k q runs P ts F' H c wd e) : H.originCta e = c := by
  obtain ⟨t, x, i, j, y, e0, hc, D, -, hs, -⟩ := h.src
  have h0 := (W.V.cta_own D.ev).trans hc
  rcases hs with ⟨rfl, -⟩ | hs
  · simp only [originCta, D.ev]; exact h0
  · cases hev : H.ev e <;> simp [issueOf, hev] at hs
    subst hs; simp only [originCta, hev]; exact h0

/-- What is read of a live barrier is one of its states, and that defines what is done with it. -/
theorem word_defined (hO : wd.Ok) (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hlw : l ∈ wd.fp c) (hl : H.In e l) : ∀ op ∈ H.acc? e, op.2.defined := by
  have R := W.rules c
  cases W.at_word hO hi hm hlw hl with
  | init _ _ _ D => intro op hop; simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
  | @hit t x i n p e0 hc h => exact ((R.good W.ha e).arr (w := wd) (m := n) (p := p) ⟨hO, t, x, i, e0, hc, h⟩).defined
  | @test t x i b v m hw hc hx D =>
    have hV := (W.live hO hi hm ⟨l, hlw, hl⟩).resolve_left (by rintro ⟨_, _, _, _, -, -, -, D'⟩; have := D.ev.symm.trans D'.ev; simp at this)
    obtain ⟨z0, hz, hin, -⟩ := W.word hO hV
    exact R.test_defined (fun _ => trivial) W.ha hz (by cases wd <;> first | rfl | cases hw) (fun l => by rw [hin, Exec.In, hV.fp]) D.ev
  | @wait t x i m cd v hc hx D hcd ho =>
    exact (R.returns W.ha (w := wd) ⟨m, hO, t, x, i, _, hc, hx, D⟩).choose_spec.defined

/-- **A barrier's place is used well.** -/
theorem protect_word {done : Prop} (hO : wd.Ok) (hlw : l ∈ wd.fp c) : H.Protected l done := by
  have hsp : H.space l ≠ .local ∧ H.home l = c := by
    cases wd
    case bar z => rw [(W.space_ _).1, (W.space_ _).2, List.mem_singleton.1 hlw]; exact ⟨nofun, rfl⟩
    all_goals
      obtain ⟨p, rfl, -⟩ := mem_by.1 hlw
      rw [(W.home_sm c p).1, (W.home_sm c p).2]; exact ⟨nofun, rfl⟩
  have R := W.rules c
  -- the state is not one to be left behind
  have owed {a : E} (hw : H.Writes a) (hi : ¬H.IsInit a) (hl : H.In a l) : (H.wv a).owed = false := by
    rcases W.live hO hi (.inr hw) ⟨l, hlw, hl⟩ with ⟨_, _, _, _, -, -, -, D⟩ | h
    · simp [Exec.wv, acc?, D.ev, Op.mapR]; rfl
    · obtain ⟨n, p, h⟩ := h.arr hw
      obtain ⟨m', S, hh⟩ := ((R.good W.ha a).arr h).history
      rw [hh.value]
      change ((wd.mode).state m' S).owed = false
      cases wd <;> simp only [Wd.mode] <;> (try split) <;> rfl
  have orig {a : E} (hi : ¬H.IsInit a) (hm : H.IsMemOp a) (hl : H.In a l) : H.originCta a = c := by
    rcases W.live hO hi hm ⟨l, hlw, hl⟩ with ⟨_, _, _, _, -, hc, -, D⟩ | h
    · simp only [originCta, D.ev]; exact (W.V.cta_own D.ev).trans hc
    · exact W.origin h
  have one {a b : E} {t u : Thread k} {x x' : Item} {i i' : Nat} {n n' : MbCount} (hc : t.1.val = c) (hc' : u.1.val = c) (hx : x.act = .init wd.off n.1) (hx' : x'.act = .init wd.off n'.1) (D : Do k q runs P ts F' H t x i 0 (.acc ⟨mb t.1 wd.off, .fresh n⟩) a) (D' : Do k q runs P ts F' H u x' i' 0 (.acc ⟨mb u.1 wd.off, .fresh n'⟩) b) : a = b :=
    W.init_one hc hc' hx hx' D D'
  -- what sets a barrier up comes before all else
  have first {a b : E} {t : Thread k} {x : Item} {i : Nat} {n : MbCount} (hb : wd.isBar = false) (hc : t.1.val = c) (hx : x.act = .init wd.off n.1) (D : Do k q runs P ts F' H t x i 0 (.acc ⟨mb t.1 wd.off, .fresh n⟩) a) (h : Live k q runs P ts F' H c wd b) (hi : ¬H.IsInit b) : (bars k q runs P ts F' H c).Word H wd a ∧ H.Cause a b := by
    obtain ⟨z0, hz, hin, hset⟩ := W.word hO h
    obtain ⟨u, x', i', n', hc', hx', D'⟩ := hset hb
    obtain rfl := one hc hc' hx hx' D D'
    exact ⟨hz, (hz.first b trivial h.reads (.inl h.obj) (fun l => by rw [hin, Exec.In, h.fp]) hi).resolve_left (not_init_own D.ev)⟩
  refine ⟨fun {a b} hne hw hm hi hi' hl hl' _ => ?_, fun {r w} hr hi ho hl _ _ => ?_, fun _ {e} hi hm hl => W.word_defined hO hi hm hlw hl, fun {a b} hco _ hobj hwo hi hl hl' => ?_, fun _ _ _ _ _ _ => hsp.1, fun _ {e} hr => (hr.2.2.2 ((orig hr.not_init hr.1 hr.2.1).trans hsp.2.symm)).elim, fun _ _ {a} hw hi hl _ => owed hw hi hl⟩
  · rcases W.live hO hi (.inr hw) ⟨l, hlw, hl⟩ with ⟨t, x, i, n, hb, hc, hx, D⟩ | h <;> rcases W.live hO hi' hm ⟨l, hlw, hl'⟩ with ⟨t', x', i', n', hb', hc', hx', D'⟩ | h'
    · exact (hne (one hc hc' hx hx' D D')).elim
    · exact .inr (.inl (first hb hc hx D h' hi').2)
    · exact .inr (.inr (.inl (first hb' hc' hx' D' h hi).2))
    · obtain ⟨z0, hz, hin, -⟩ := W.word hO h
      exact .inl (hz.atomic a (h.arr hw) b trivial h'.reads (.inl h'.obj) (fun l => by rw [hin, Exec.In, h'.fp]) hi')
  · rcases W.live hO hi (.inl hr) ⟨l, hlw, hl⟩ with ⟨t, x, i, n, hb, hc, hx, D⟩ | h
    · simp [Exec.Reads, acc?, D.ev, Op.reads] at hr
    · have := h.obj; rw [ho] at this; cases this
  · rcases W.live hO hi (.inr hwo.1) ⟨l, hlw, hl'⟩ with ⟨t, x, i, n, hb, hc, hx, D⟩ | h
    swap; · exact hwo.2 h.reads
    by_cases hia : H.IsInit a
    · obtain ⟨p, rfl, -⟩ : ∃ p, l = sm c p ∧ True := by
        cases wd
        case bar => cases hb
        all_goals obtain ⟨p, rfl, -⟩ := mem_by.1 hlw; exact ⟨p, rfl, trivial⟩
      rw [W.init_val hia hl, sm_eq] at hobj; cases hobj
    · rcases W.live hO hia (.inr (W.ha.wf.co_wf _ _ hco).1) ⟨l, hlw, hl⟩ with ⟨t', x', i', n', hb', hc', hx', D'⟩ | h
      · obtain rfl := one hc hc' hx hx' D D'
        exact W.ha.wf.co_irrefl _ hco
      · exact W.ha.co_cycle hco ((first hb hc hx D h hia).1.init_co R W.ha (h.arr (W.ha.wf.co_wf _ _ hco).1))

/-! ## Every byte of the shared array -/

/-- The barriers that the kernel sets up and never uses. -/
def Idle (p : Nat) : Prop := 128 ≤ p ∧ p < 144 ∨ 160 ≤ p ∧ p < 192
omit W in
theorem Wd.busy {wd : Wd} (hO : wd.Ok) : wd.isBar = true ∨ ∀ p, Idle p → ¬(wd.off ≤ p ∧ p < wd.off + 8) := by
  unfold Idle
  cases wd <;> first | exact .inl rfl | (refine .inr fun p hp h => ?_; simp only [Wd.Ok] at hO; simp only [Wd.off, qFull, qUsed, kFull, kUsed, scored, ready, tail_, summed, heeded, laid, sent, noted, answered] at h; omega)

/-- An unused barrier is only set up. -/
theorem idle_at (hp : Idle p) (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hl : H.In e (sm c p)) : ∃ (t : Thread k) (x : Item) (i o : Nat) (n : MbCount), t.1.val = c ∧ x.act = .init o n.1 ∧ (o ≤ p ∧ p < o + 8) ∧ Do k q runs P ts F' H t x i 0 (.acc ⟨mb t.1 o, .fresh n⟩) e := by
  have by_in {c' o n : Nat} (h : sm c p ∈ by_ c' o n) : c' = c ∧ o ≤ p ∧ p < o + n := by
    obtain ⟨p', h, h1, h2⟩ := mem_by.1 h; rw [sm_eq, sm_eq] at h; cases h; exact ⟨rfl, h1, h2⟩
  have hp' : 128 ≤ p ∧ p < 192 := by unfold Idle at hp; omega
  -- what waits or arrives does so at a barrier in use
  have wt {t : Thread k} {x : Item} {i o : Nat} {b : Bool} (h : Came P ts F' t i x) (hx : x.act = .wait o b) (ho : o ≤ p ∧ p < o + 8) : False := by
    have hE := W.ent_waits h
    unfold WaitsAll at hE; rw [hx] at hE
    obtain ⟨wd, m, hb, h3⟩ := hE
    have h4 := h3.act hb; rw [hx] at h4; injection h4 with h4 _
    subst h4
    rcases Wd.busy (h3.ok (W.wp_lt t)) with h | h
    · rw [hb] at h; cases h
    · exact h p hp ho
  have ar {t : Thread k} {x : Item} {i o : Nat} (h : Came P ts F' t i x) (hc : comes x.act = true) (hd : ∀ (wd : Wd) p, wd.Does p x.act → p < wd.mode.slots → wd.isBar = false ∧ o = wd.off) (ho : o ≤ p ∧ p < o + 8) : False := by
    obtain ⟨wd, m, p', h3, h4⟩ := (W.ent_arrives h).all hc
    have h5 := h3.ok (W.wp_lt t) (lane_lt _) fun w => W.lead_lt _ w
    obtain ⟨h6, rfl⟩ := hd wd p' h4 h5.2
    rcases Wd.busy h5.1 with h | h
    · rw [h6] at h; cases h
    · exact h p hp ho
  cases hev : H.ev e with
  | init l v => exact (hi ⟨_, _, hev⟩).elim
  | own t rr j y =>
    obtain ⟨b, rfl⟩ : ∃ b, y = .acc b := by cases y <;> simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hm ⊢
    have hl' : sm c p ∈ b.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
    rcases W.evo hev with ⟨x, i, rfl, D, hA⟩ | ⟨-, -, h⟩ | h | h
    · have hs := D.seen.choose_spec
      have hF := W.ent_far hs.came
      have hw := fun {o b} => wt (o := o) (b := b) hs.came
      have ha := fun {o} => ar (o := o) hs.came
      unfold Far at hF
      generalize hx : x.act = a at hA hF hw ha
      cases hA with
      | meetA | meetW | barA | barW | wg | room | relinq | free => simp [sm_eq] at hl'
      | grant | freeCells => obtain ⟨_, _, h⟩ := mem_cells hl'; rw [sm_eq] at h; cases h
      | handleW | handle => obtain ⟨-, h1⟩ := by_in hl'; simp only [handleAt] at h1; omega
      | init n => obtain ⟨hc, h1⟩ := by_in hl'; exact ⟨t, x, i, _, n, hc, hx, h1, D⟩
      | test | wait => obtain ⟨-, h1⟩ := by_in hl'; exact (hw rfl h1).elim
      | arrive => obtain ⟨-, h1⟩ := by_in hl'; exact (ha rfl (fun wd p h hp => ⟨(h.arrive hp).1, (h.arrive hp).2.1⟩) h1).elim
      | told ho => obtain ⟨-, h1⟩ := by_in hl'; rcases ho with rfl | rfl <;> simp only [answerAt] at h1 <;> omega
      | ld | st | stv => obtain ⟨-, h1⟩ := by_in hl'; simp only at hF; omega
      | stl hg =>
        obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hl'
        obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte (hg.2 j' _ hj'); rw [sm_eq] at h; cases h
    · obtain ⟨v, -, j', -, h⟩ := h _ hl'; simp [sm_eq] at h
    · rw [h] at hl'; cases hl'
    · obtain ⟨_, _, _, h⟩ := h _ hl'; simp [sm_eq] at h
  | unit i0 b' =>
    exfalso
    have hl' : sm c p ∈ b'.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, x, i, j, op, b, hK⟩ | ⟨h, -⟩
    swap; · obtain ⟨_, _, _, h⟩ := h _ hl'; simp [sm_eq] at h
    have hlb : sm c p ∈ b.fp := hK.fp ▸ hl'
    have hs := hK.issue.seen.choose_spec
    have hF := W.ent_far hs.came
    have ha := fun {o} => ar (o := o) hs.came
    unfold Far at hF
    have hA := hK.acc
    generalize hx : x.act = a at hA hF ha
    cases hA with
    | loadR hm =>
      obtain ⟨_, _, _, h⟩ := hm.source _ hlb
      obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte h.2.2.2.2; rw [sm_eq] at h; cases h
    | loadW hm => obtain ⟨-, h1⟩ := by_in ((hm.whole _).1 (.inl hlb)); simp only at hF; omega
    | loadZ hm => obtain ⟨-, h1⟩ := by_in ((hm.whole _).1 (.inr hlb)); simp only at hF; omega
    | loadS => obtain ⟨-, h1⟩ := by_in hlb; exact ha rfl (fun wd p h hp => ⟨(h.load hp).1, (h.load hp).2.1⟩) h1
    | commit => obtain ⟨-, h1⟩ := by_in hlb; exact ha rfl (fun wd p h hp => ⟨(h.commit hp).1, (h.commit hp).2.1⟩) h1
    | askS => obtain ⟨-, h1⟩ := by_in hlb; simp only [answered] at h1; omega
    | askW => obtain ⟨-, h1⟩ := by_in hlb; simp only [answerAt] at h1; omega
    | storeR hm => obtain ⟨-, h1⟩ := by_in (hm.source _ hlb); simp only at hF; omega
    | storeW hm =>
      obtain ⟨r0, e0, y0, -, -, -, -, -, -, h⟩ := (hm.place _).1 hlb
      obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte h; rw [sm_eq] at h; cases h
    | tcld | tcst => simp [sm_eq] at hlb
    | @scores u s n j U a hU ha =>
      rcases hU.cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨-, _, rfl⟩ | ⟨_, rfl⟩
      · unfold rowsOf at hlb; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hlb
        obtain ⟨r, -, e, -, y, -, h⟩ := hlb; rw [sm_eq, sm_eq] at h; cases h; unfold spot2 qAt at hp'; omega
      · unfold rowsOf at hlb; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hlb
        obtain ⟨r, -, e, -, y, -, h⟩ := hlb; rw [sm_eq, sm_eq] at h; cases h; unfold spot2 kAt at hp'; omega
      all_goals obtain ⟨_, _, -, -, h⟩ := mem_plate hlb; rw [sm_eq] at h; cases h
    | @sums u s n acc j U a hU ha =>
      rcases hU.cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨-, _, rfl⟩ | ⟨_, rfl⟩
      · unfold probOf at hlb; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hlb
        obtain ⟨r, hr, e, he, h⟩ := hlb; rw [sm_eq] at h; cases h
      · unfold colsOf at hlb; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hlb
        obtain ⟨r, -, e, -, y, -, h⟩ := hlb; rw [sm_eq, sm_eq] at h; cases h; unfold spot2 kAt at hp'; omega
      all_goals obtain ⟨_, _, -, -, h⟩ := mem_plate hlb; rw [sm_eq] at h; cases h

theorem protect_idle {done : Prop} (hp : Idle p) : H.Protected (sm c p) done := by
  have hsp := W.home_sm c p
  have one {a b : E} (hi : ¬H.IsInit a) (hm : H.IsMemOp a) (hl : H.In a (sm c p)) (hi' : ¬H.IsInit b) (hm' : H.IsMemOp b) (hl' : H.In b (sm c p)) : a = b := by
    obtain ⟨t, x, i, o, n, hc, hx, ho, D⟩ := W.idle_at hp hi hm hl
    obtain ⟨t', x', i', o', n', hc', hx', ho', D'⟩ := W.idle_at hp hi' hm' hl'
    have hF := W.ent_far D.seen.choose_spec.came; have hF' := W.ent_far D'.seen.choose_spec.came
    unfold Far at hF hF'; rw [hx] at hF; rw [hx'] at hF'
    have h1 := ini_off _ hF.2.2; have h2 := ini_off _ hF'.2.2
    simp only at h1 h2
    obtain rfl : o = o' := by omega
    exact W.init_one hc hc' hx hx' D D'
  have acc {a : E} (hi : ¬H.IsInit a) (hm : H.IsMemOp a) (hl : H.In a (sm c p)) : ¬H.Reads a ∧ (∀ op ∈ H.acc? a, op.2.defined) ∧ (H.wv a).owed = false ∧ H.originCta a = c := by
    obtain ⟨t, x, i, o, n, hc, hx, ho, D⟩ := W.idle_at hp hi hm hl
    exact ⟨by simp [Exec.Reads, acc?, D.ev, Op.reads], by intro op hop; simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl, by simp [Exec.wv, acc?, D.ev, Op.mapR]; rfl, by rw [originCta, D.ev]; exact (W.V.cta_own D.ev).trans hc⟩
  refine ⟨fun {a b} hne hw hm hi hi' hl hl' _ => (hne (one hi (.inr hw) hl hi' hm hl')).elim, fun {r w} hr hi _ hl _ _ => ((acc hi (.inl hr) hl).1 hr).elim, fun _ {e} hi hm hl => (acc hi hm hl).2.1, fun {a b} hco _ hobj hwo hi hl hl' => ?_, fun _ _ _ _ _ _ => by rw [hsp.1]; exact nofun, fun _ {e} hr => (hr.2.2.2 ((acc hr.not_init hr.1 hr.2.1).2.2.2.trans hsp.2.symm)).elim, fun _ _ {a} hw hi hl _ => (acc hi (.inr hw) hl).2.2.1⟩
  by_cases hia : H.IsInit a
  · rw [W.init_val hia hl, sm_eq] at hobj; cases hobj
  · have h := one hia (.inr (W.ha.wf.co_wf _ _ hco).1) hl hi (.inr hwo.1) hl'
    subst h; exact W.ha.wf.co_irrefl _ hco

/-- **Each byte of the shared array is used well.** -/
theorem protect_shared {done : Prop} (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hl : H.In e (sm c p)) : H.Protected (sm c p) done := by
  have hh : H.home = Loc.home := by funext l; exact (W.space_ l).2
  have hv : ∀ w, H.IsInit w → H.In w (sm c p) → (H.wv w).obj = false := fun w hi hl => by rw [W.init_val hi hl, sm_eq]; rfl
  by_cases h1 : p < 240 ∨ 2336 ≤ p ∧ p < 2352
  · by_cases h0 : Idle p
    · exact W.protect_idle h0
    unfold Idle at h0
    obtain ⟨wd, hO, hlw⟩ : ∃ wd : Wd, wd.Ok ∧ sm c p ∈ wd.fp c := by
      have go (wd : Wd) (hO : wd.Ok) (hf : wd.fp c = mb c wd.off) (h : wd.off ≤ p ∧ p < wd.off + 8) : ∃ wd : Wd, wd.Ok ∧ sm c p ∈ wd.fp c := ⟨wd, hO, by rw [hf]; exact mem_mb.2 h⟩
      rcases show p < 16 ∨ (16 ≤ p ∧ p < 32) ∨ (32 ≤ p ∧ p < 56) ∨ (56 ≤ p ∧ p < 80) ∨ (80 ≤ p ∧ p < 96) ∨ (96 ≤ p ∧ p < 112) ∨ (112 ≤ p ∧ p < 128) ∨ (144 ≤ p ∧ p < 160) ∨ (192 ≤ p ∧ p < 208) ∨ (208 ≤ p ∧ p < 224) ∨ (224 ≤ p ∧ p < 240) ∨ (2336 ≤ p ∧ p < 2344) ∨ (2344 ≤ p ∧ p < 2352) by omega with h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact go (.qF (p / 8)) (show p / 8 < 2 by omega) rfl (show 8 * (p / 8) ≤ p ∧ p < 8 * (p / 8) + 8 by omega)
      · exact go (.qU ((p - 16) / 8)) (show (p - 16) / 8 < 2 by omega) rfl (show 16 + 8 * ((p - 16) / 8) ≤ p ∧ p < 16 + 8 * ((p - 16) / 8) + 8 by omega)
      · exact go (.kF ((p - 32) / 8)) (show (p - 32) / 8 < 3 by omega) rfl (show 32 + 8 * ((p - 32) / 8) ≤ p ∧ p < 32 + 8 * ((p - 32) / 8) + 8 by omega)
      · exact go (.kU ((p - 56) / 8)) (show (p - 56) / 8 < 3 by omega) rfl (show 56 + 8 * ((p - 56) / 8) ≤ p ∧ p < 56 + 8 * ((p - 56) / 8) + 8 by omega)
      · exact go (.sc ((p - 80) / 8)) (show (p - 80) / 8 < 2 by omega) rfl (show 80 + 8 * ((p - 80) / 8) ≤ p ∧ p < 80 + 8 * ((p - 80) / 8) + 8 by omega)
      · exact go (.rd ((p - 96) / 8)) (show (p - 96) / 8 < 2 by omega) rfl (show 96 + 8 * ((p - 96) / 8) ≤ p ∧ p < 96 + 8 * ((p - 96) / 8) + 8 by omega)
      · exact go (.tl ((p - 112) / 8)) (show (p - 112) / 8 < 2 by omega) rfl (show 112 + 8 * ((p - 112) / 8) ≤ p ∧ p < 112 + 8 * ((p - 112) / 8) + 8 by omega)
      · exact go (.sd ((p - 144) / 8)) (show (p - 144) / 8 < 2 by omega) rfl (show 144 + 8 * ((p - 144) / 8) ≤ p ∧ p < 144 + 8 * ((p - 144) / 8) + 8 by omega)
      · exact go (.hd ((p - 192) / 8)) (show (p - 192) / 8 < 2 by omega) rfl (show 192 + 8 * ((p - 192) / 8) ≤ p ∧ p < 192 + 8 * ((p - 192) / 8) + 8 by omega)
      · exact go (.ly ((p - 208) / 8)) (show (p - 208) / 8 < 2 by omega) rfl (show 208 + 8 * ((p - 208) / 8) ≤ p ∧ p < 208 + 8 * ((p - 208) / 8) + 8 by omega)
      · exact go (.sn ((p - 224) / 8)) (show (p - 224) / 8 < 2 by omega) rfl (show 224 + 8 * ((p - 224) / 8) ≤ p ∧ p < 224 + 8 * ((p - 224) / 8) + 8 by omega)
      · exact go .an trivial rfl h
      · exact go .nt trivial rfl h
    exact W.protect_word hO hlw
  by_cases h2 : 280 ≤ p ∧ p < 284
  · exact (W.han_turns (by unfold handleAt; omega)).protect W.ha hh hv
  by_cases h3 : 284 ≤ p ∧ p < 1308
  · exact (W.scale_turns (top := false) (u := (p - 284) / 512) (r := (p - 284) % 512 / 4) (by omega) (by omega) (by simp only [wordAt, scaleAt, Bool.false_eq_true, ↓reduceIte]; omega)).protect W.ha hh hv
  by_cases h4 : 1308 ≤ p ∧ p < 2332
  · exact (W.scale_turns (top := true) (u := (p - 1308) / 512) (r := (p - 1308) % 512 / 4) (by omega) (by omega) (by simp only [wordAt, maxAt, ↓reduceIte]; omega)).protect W.ha hh hv
  by_cases h5 : 2352 ≤ p ∧ p < 2368
  · exact (W.ans_turns (by unfold answerAt; omega)).protect W.ha hh hv
  by_cases h6 : 3072 ≤ p ∧ p < 68608
  · exact (W.out_turns (u := (p - 3072) / 32768) (by omega) (by unfold outAt_; omega)).protect W.ha hh hv
  by_cases h7 : 68608 ≤ p ∧ p < 134144
  · have hu : (p - 68608) / 32768 < 2 := by omega
    exact (W.in_turns (stgQ hu) rfl (by unfold qAt; omega) (by unfold qAt; omega)).protect W.ha hh hv
  by_cases h8 : 134144 ≤ p ∧ p < 232448
  · have hs : (p - 134144) / 32768 < 3 := by omega
    exact (W.in_turns (stgK hs) rfl (by unfold kAt; omega) (by unfold kAt; omega)).protect W.ha hh hv
  -- nothing else is touched
  exfalso
  cases W.at_ hi hm hl (by omega) (by omega) with
  | handle _ h => simp only [handleAt] at h; omega
  | told _ _ ho h => rcases ho with rfl | rfl <;> simp only [answerAt] at h <;> omega
  | ask _ _ h => simp only [answerAt] at h; omega
  | @stv t x i o i' v hc hx hd hi' h D =>
    have hl := lane_lt t
    generalize x.place = pl at hd
    cases hd with | @piece t0 u i hw ht hu hi => have := outAt_rng hu (show rowOf (wp t) (ln t) < 128 by unfold rowOf; omega) hi; unfold outAt_ at this; dsimp only at h; omega
  | @fill t x i j op b b' i0 o o' y col row h' b0 hc hx hd h =>
    rw [hx] at hd; generalize x.place = pl at hd
    cases hd <;> simp only [qAt, kAt] at h <;> omega
  | @send t x i op b' i0 o col row h' b0 s v hc hx hd h =>
    rw [hx] at hd; generalize x.place = pl at hd
    cases hd; simp only [outAt_] at h; omega
  | @keys t x i j op b b' i0 u s n o v hc hx hd ho h =>
    rw [hx] at hd; generalize x.place = pl at hd
    cases hd; rcases ho with rfl | rfl <;> simp only [qAt, kAt] at h <;> omega
  | @vals t x i j op b b' i0 u s n acc v hc hx hd h =>
    rw [hx] at hd; generalize x.place = pl at hd
    cases hd; simp only [kAt] at h; omega
  | @ld t x i o v hc hd h D | @st t x i o v hc _ hd h D =>
    have hl := lane_lt t
    generalize x.place = pl at hd
    cases hd <;> simp only [scaleAt, maxAt, rowOf] at h <;> omega
end Play
end Lachesis.FA4Causal
