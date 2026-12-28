import Kernels.GemmListener.BuildBar
import Proofs.Kit.Loops

/-! # The base of Tensor Memory is 0

The first lane of each multiplying warp puts it into the block's shared memory, once, and whoever loads it does so behind that. The second block of a pair has it from the first, through a byte.
-/

namespace Lachesis.GemmListener
open Front Flow Exec Ans

section
variable {k : KLaunch} {d : KDecoded} {c w l p m m' : Nat} {q q' : St} {r : Rec}

/-- The record of the allocation by the lane that leads: one stage puts the base. -/
theorem Did.basePut (h : Did k d c w l p m .alloc q r m' q') (hl : l = 0) (hf : r.fails = false) : ∃ jp b, 2 < jp ∧ r.own[jp]? = some [.acc ⟨by_ c ptrAt 4, .write .weak (32 * b)⟩] ∧
    (32 * b % 2 ^ 32 = 0 ∨ jp = 3 ∧ ∃ c' y, r.own[2]? = some [.acc ⟨[.hand c'], .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) y⟩] ∧ b = y.loaded 1 0 - 1) := by
  cases h
  case allocLane hl' => exact (hl' hl).elim
  case allocEven => exact ⟨6, _, by decide, rfl, .inl ‹_›⟩
  case allocOdd => exact ⟨3, _, by decide, rfl, .inr ⟨rfl, _, _, rfl, ‹_›⟩⟩
  case bad => simp [StepOut.fails] at hf
  case loose => rcases ‹_ ∨ (∃ _, _) ∨ _› with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h

/-- What it writes to shared memory is the base, in that stage; and what it puts into the byte. -/
theorem Did.basePuts (h : Did k d c w l p m .alloc q r m' q') {j n : Nat} {fp : Fp} {s : Strength Wr} {v : Nat} (hz : (r.own[j]?).bind (·[n]?) = some (.acc ⟨fp, .write s v⟩)) :
    l = 0 ∧ (fp = by_ c ptrAt 4 ∧ (∃ z, r.own[j]? = some [z]) ∧ j = (if rk k c % 2 = 0 then 6 else 3) ∨ (∃ c', fp = [.hand c']) ∧ (v = 0 ∨ ∃ b, v = b + 1 ∧ 32 * b % 2 ^ 32 = 0)) := by
  cases h
  case allocLane => rcases j with _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, allocLast] at hz
  case allocEven u x v' y y' b' blk hl hc hb hf =>
    refine ⟨hl, ?_⟩
    cases blk <;> rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at hz ⊢
    all_goals rcases hz with ⟨rfl, -, rfl⟩; first | exact .inl ⟨rfl, hc⟩ | exact .inr ⟨⟨_, rfl⟩, .inr ⟨_, rfl, by omega⟩⟩ | exact .inr ⟨⟨_, rfl⟩, .inl rfl⟩
  case allocOdd hl hc _ =>
    refine ⟨hl, ?_⟩
    rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at hz ⊢
    all_goals rcases hz with ⟨rfl, -, rfl⟩; first | exact .inl ⟨rfl, hc⟩ | exact .inr ⟨⟨_, rfl⟩, .inr ⟨_, rfl, by omega⟩⟩ | exact .inr ⟨⟨_, rfl⟩, .inl rfl⟩
  case bad => rcases j with _ | _ | j <;> rcases n with _ | n <;> simp at hz
  case loose => rcases ‹_ ∨ (∃ _, _) ∨ _› with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
/-- Of the byte it makes no other use than to wait and to write. -/
theorem Did.hand_op (h : Did k d c w l p m .alloc q r m' q') {j n c' : Nat} {b : Access Loc Empty .thread} (hz : (r.own[j]?).bind (·[n]?) = some (.acc b)) (hl : Loc.hand c' ∈ b.fp) (hw : b.op.writes = true) : ∃ s v, b.op = .write s v := by
  cases h
  case allocLane => rcases j with _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, allocLast] at hz <;> subst hz <;> simp at hl
  case allocEven blk _ _ _ _ =>
    cases blk <;> rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at hz <;> subst hz
    all_goals first | exact ⟨_, _, rfl⟩ | (simp [Op.writes] at hw; done) | (simp [pool] at hl; done) | skip
    all_goals (rcases List.mem_append.1 hl with h | h <;> obtain ⟨_, -, _, -, h⟩ := mem_cells.1 h <;> cases h)
  case allocOdd =>
    rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at hz <;> subst hz
    all_goals first | exact ⟨_, _, rfl⟩ | (simp [Op.writes] at hw; done) | (simp at hl; done)
  case bad => rcases j with _ | _ | j <;> rcases n with _ | n <;> simp at hz
  case loose => rcases ‹_ ∨ (∃ _, _) ∨ _› with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
end

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {a : Thread k → Nat → Nat} {N : Thread k → Nat}

section
variable {T : Track k d runs st a N} (V : View k d runs st H) (hh : Heeded runs st H a) {t u : Thread k} {i i' j n c : Nat} {x y : Entry} {r : Rec} {e e' : E}
include V hh

/-- The entry of the allocation. -/
abbrev grant0 : Entry := op 818 (m0 0) .alloc
theorem grant_mem (hw : wp u = 0) : grant0 ∈ plan a N u := by unfold plan acts before; rw [hw]; simp

/-- **Who writes the base, or the byte that it goes through.** -/
theorem put_at {l : Loc} (hl' : (∃ p, 384 ≤ p ∧ p < 388 ∧ l = sm c p) ∨ ∃ c, l = .hand c) (hi : ¬H.IsInit e) (hw : H.Writes e) (hl : H.In e l) : ∃ (u : Thread k) (i j v n : Nat) (fp : Fp) (s : Strength Wr) (r : Rec), l ∈ fp ∧
    H.ev e = .own u (u, i) j (.acc ⟨fp, .write s v⟩) ∧ T.tag u i = some grant0 ∧ wp u = 0 ∧ (runs u)[i]? = some r ∧ (r.own[j]?).bind (·[n]?) = some (.acc ⟨fp, .write s v⟩) ∧ ∃ q m' q', Did k d u.1 (wp u) (ln u) 818 (m0 0) .alloc q r m' q' := by
  have nsm {c' o n : Nat} (h : l ∈ by_ c' o n) (hr : o + n ≤ 384 ∨ 388 ≤ o) : False := by
    obtain ⟨p, h, h1, h2⟩ := mem_by.1 h
    rcases hl' with ⟨p', h3, h4, rfl⟩ | ⟨_, rfl⟩
    · rw [sm_eq, sm_eq] at h; simp only [Loc.byte.injEq] at h; omega
    · rw [sm_eq] at h; cases h
  have nel (h : Else l) : False := by
    rcases hl' with ⟨p', h3, h4, rfl⟩ | ⟨_, rfl⟩ <;> (try rw [sm_eq] at h) <;> rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> first | cases h | (injection h with _ h; cases h)
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own u r j y =>
    obtain ⟨i, n, r, rfl, hr, hz⟩ := V.he.own_at hev
    cases y with
    | acc b =>
      have hl2 : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
      have hw2 : b.op.writes = true := by simpa [Exec.Writes, acc?, hev] using hw
      rcases touch (T := T) V hh hev with ⟨x, m, ht, -, hA⟩ | h
      swap; · exact (nel (h _ hl2)).elim
      have hF := (stands (Track.mem ht)).2
      have hO := off (Track.mem ht)
      -- the record is the allocation's
      have fin (hx : x.act = .alloc) (hop : ∃ s v, b.op = .write s v) : ∃ (u' : Thread k) (i' j' v n : Nat) (fp : Fp) (s : Strength Wr) (r : Rec), l ∈ fp ∧
          (.own u (u, i) j (.acc b) : Event (ids (Thread k) Nat Nat Loc) E) = .own u' (u', i') j' (.acc ⟨fp, .write s v⟩) ∧ T.tag u' i' = some grant0 ∧ wp u' = 0 ∧ (runs u')[i']? = some r ∧ (r.own[j']?).bind (·[n]?) = some (.acc ⟨fp, .write s v⟩) ∧ ∃ q m' q', Did k d u'.1 (wp u') (ln u') 818 (m0 0) .alloc q r m' q' := by
        rw [hx] at hF
        obtain ⟨hF, h0⟩ := hF
        rw [h0] at hF; subst hF
        obtain ⟨s, v, hop⟩ := hop
        obtain ⟨fp, op⟩ := b
        cases hop
        obtain ⟨-, -, hm⟩ := Track.made ht hr
        have hz0 := Track.Came.zero V (.inl ht) rfl
        cases hm with
        | stray h _ _ => exact absurd h.1 (by simp [op])
        | did hmm hd _ _ =>
          rw [hz0.2, Nat.add_zero] at hmm
          exact ⟨u, i, j, v, n, fp, s, r, hl2, rfl, ht, h0, hr, hz, _, _, _, hmm ▸ hd⟩
      generalize hx : x.act = y at hA hF hO
      cases hA
      case hand =>
        refine fin hx ?_
        obtain ⟨-, -, hm⟩ := Track.made ht hr
        cases hm with
        | stray _ _ h => rw [hx] at h; rcases h.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
        | did hmm hd _ _ =>
          rw [hx] at hd
          rcases hl' with ⟨p', h3, h4, rfl⟩ | ⟨c', rfl⟩
          · rw [sm_eq] at hl2; cases List.mem_singleton.1 hl2
          · exact hd.hand_op hz hl2 hw2
      case ptrPut => exact fin hx ⟨_, _, rfl⟩
      case cells => obtain ⟨_, _, _, -, h⟩ := (‹∀ l ∈ _, ∃ c' r q, Pair k _ c' ∧ l = .cell c' r q›) _ hl2; exact (nel (.inr (.inl ⟨_, _, _, h⟩))).elim
      case scale => simp [Op.writes] at hw2
      case test | query | wait | answer | ptr | cols | meetW | cluW | barW => simp [Op.writes] at hw2
      case meetA => exact (nel (.inl ⟨_, _, _, List.mem_singleton.1 hl2⟩)).elim
      case tmem => exact (nel (.inr (.inr (.inl ⟨_, _, List.mem_singleton.1 hl2⟩)))).elim
      case cluA | barA => have h := List.mem_singleton.1 hl2; rcases hl' with ⟨p', h3, h4, rfl⟩ | ⟨_, rfl⟩ <;> (try rw [sm_eq] at h) <;> cases h
      case init => unfold Off at hO; exact (nsm hl2 (by omega)).elim
      case arrive => unfold Off at hO; exact (nsm hl2 (by omega)).elim
      case stage => exact (nsm hl2 (by unfold scaleAt; omega)).elim
      case put => unfold Off at hO; exact (nsm hl2 (by omega)).elim
    | _ => simp [Exec.Writes, acc?, hev] at hw
  | unit i0 b =>
    exfalso
    have hl2 : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    have hw2 : b.op.writes = true := by simpa [Exec.Writes, acc?, hev] using hw
    obtain ⟨-, u, i, x, y, -, ht, ⟨o, r, u', n, b0, name, -, -, -, -, h5, -, -, -, -, hU⟩ | ⟨-, h⟩⟩ := touch_unit (T := T) V hh hev
    · have hO := off (Track.mem ht)
      have h6 := congrArg Access.fp h5
      have h7 := congrArg (fun a => Op.writes a.op) h5
      simp only [Warp.writes_mapR] at h6 h7
      rw [h6] at hl2; rw [h7] at hw2
      clear h5 h6 h7
      generalize hx : x.act = y at hU hO
      cases hU
      case askW => unfold Off at hO; exact nsm hl2 (by unfold respAt; omega)
      case askE => unfold Off at hO; exact nsm hl2 (by unfold ansAt; omega)
      case loadW _ h => unfold Off at hO; exact nsm (h _ hl2) (by omega)
      case loadZ _ h => unfold Off at hO; exact nsm (h _ hl2) (by omega)
      case loadE => unfold Off at hO; exact nsm hl2 (by omega)
      case commit => unfold Off at hO; exact nsm hl2 (by omega)
      case storeW h =>
        obtain ⟨_, -, _, -, _, -, h⟩ := h _ hl2
        unfold Arr.at at h; split at h <;> [skip; cases h]
        obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h
        exact nel (.inr (.inr (.inr (.inl ⟨_, _, h⟩))))
      case mmaW => obtain ⟨_, -, _, -, h⟩ := mem_acc.1 hl2; exact nel (.inr (.inl ⟨_, _, _, h⟩))
      all_goals simp [Op.writes] at hw2
    · exact nel (.inr (.inl (h hw2 _ hl2)))

/-- The base is put once in a block. -/
theorem put_one (T : Track k d runs st a N) {p p' : Nat} (hp : 384 ≤ p ∧ p < 388) (hp' : 384 ≤ p' ∧ p' < 388) (hi : ¬H.IsInit e) (hw : H.Writes e) (hl : H.In e (sm c p)) (hi' : ¬H.IsInit e') (hw' : H.Writes e') (hl' : H.In e' (sm c p')) : e = e' := by
  obtain ⟨u, i, j, v, n, fp, s, r, h1, h2, h3, h4, h5, h6, q, m, q1, hd⟩ := put_at V hh (T := T) (.inl ⟨p, hp.1, hp.2, rfl⟩) hi hw hl
  obtain ⟨u', i', j', v', n', fp', s', r', h1', h2', h3', h4', h5', h6', q', m', q1', hd'⟩ := put_at V hh (T := T) (.inl ⟨p', hp'.1, hp'.2, rfl⟩) hi' hw' hl'
  have nh {c' p : Nat} : sm c p ∉ [Loc.hand c'] := fun h => by rw [sm_eq] at h; cases List.mem_singleton.1 h
  obtain ⟨hl0, ⟨rfl, ⟨z, hz⟩, hj⟩ | ⟨⟨_, rfl⟩, -⟩⟩ := hd.basePuts h6
  swap; · exact (nh h1).elim
  obtain ⟨hl0', ⟨rfl, -, hj'⟩ | ⟨⟨_, rfl⟩, -⟩⟩ := hd'.basePuts h6'
  swap; · exact (nh h1').elim
  have hc : ∀ {u : Thread k} {p : Nat}, sm c p ∈ by_ u.1 ptrAt 4 → u.1.val = c := fun h => by obtain ⟨_, h, -⟩ := mem_by.1 h; rw [sm_eq, sm_eq] at h; simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.1.1.symm
  obtain rfl : u = u' := thread_ext ((hc h1).trans (hc h1').symm) (h4.trans h4'.symm) (hl0.trans hl0'.symm)
  obtain rfl := Track.tag_eq V h3 h3'
  obtain rfl : j = j' := by rw [hj, hj']
  exact V.only h5 hz h2 h2'

/-- What the byte hands on is 0, or one more than an address that is 0. -/
theorem hand_val (T : Track k d runs st a N) (hw : H.Writes e) (hl : H.In e (.hand c)) : ∃ v, H.wv e = .num v ∧ (v = 0 ∨ v % 256 = 1) := by
  by_cases hi : H.IsInit e
  · exact ⟨0, by rw [V.init_val hi hl]; rfl, .inl rfl⟩
  obtain ⟨u, i, j, v, n, fp, s, r, h1, h2, -, -, -, h6, q, m, q1, hd⟩ := put_at V hh (T := T) (c := 0) (.inr ⟨c, rfl⟩) hi hw hl
  refine ⟨v, by simp [Exec.wv, acc?, h2], ?_⟩
  obtain ⟨-, ⟨rfl, -⟩ | ⟨-, h | ⟨b, rfl, h⟩⟩⟩ := hd.basePuts h6
  · obtain ⟨_, h, -⟩ := mem_by.1 h1; rw [sm_eq] at h; cases h
  · exact .inl h
  · exact .inr (by omega)

/-- **What the leading lane puts is 0.** -/
theorem put_zero (ht : T.tag u i = some grant0) (hw : wp u = 0) (h0 : ln u = 0) (hf : Nears runs H u (i + 1)) : ∃ a j b, H.ev a = .own u (u, i) j (.acc ⟨by_ u.1 ptrAt 4, .write .weak (32 * b)⟩) ∧ 32 * b % 2 ^ 32 = 0 := by
  obtain ⟨r, hr⟩ := Track.tag_rec ht
  have hfl := fine_at V hh (same_none T) ht rfl (.inl rfl) hr hf
  obtain ⟨-, -, hm⟩ := Track.made ht hr
  cases hm with
  | stray h _ _ => exact absurd h.1 (by simp [op])
  | did hmm hd _ _ =>
    obtain ⟨jp, b, hj, h1, h2⟩ := hd.basePut h0 hfl
    obtain ⟨a, ha⟩ := V.there hf (Nat.lt_succ_self _) hr (j := jp) (n := 0) (by rw [h1]; rfl)
    refine ⟨a, jp, b, ha, ?_⟩
    rcases h2 with h2 | ⟨rfl, c', y, h3, rfl⟩
    · exact h2
    obtain ⟨rd, hrd⟩ := V.there hf (Nat.lt_succ_self _) hr (j := 2) (n := 0) (by rw [h3]; rfl)
    have hR : H.Reads rd := by simp [Exec.Reads, acc?, hrd, Op.reads]
    have hin : H.In rd (.hand c') := by simp [Exec.In, Exec.fp, hrd, Ev.fp]
    obtain ⟨w, hrf⟩ := V.ha.wf.rf_total rd _ hR hin
    obtain ⟨hw', -, hwl, -⟩ := V.ha.wf.rf_wf _ _ _ hrf
    obtain ⟨v, hv, hv'⟩ := hand_val V hh T hw' hwl
    have hs := V.ha.waitsSatisfied rd ⟨.thread, .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) y⟩ (by simp [acc?, hrd, Op.mapR]) rfl
    have hbits : (H.space (.hand c')).bits = 8 := by rw [(V.space _).1]; rfl
    have hrv : H.rv rd = y := by simp [Exec.rv, acc?, hrd, Op.mapR, Op.rv?]
    have ret := V.ha.wf.rv_wf rd hR
    have hfr : H.fp rd = [.hand c'] := by simp [Exec.fp, hrd, Ev.fp]
    rw [hrv, hfr] at ret
    rcases ret with ⟨h, w', l', h4, h5⟩ | ⟨⟨n', hn', hlt⟩, hpart⟩
    · obtain ⟨hw2, -, hwl2, hin2⟩ := V.ha.wf.rf_wf _ _ _ h4
      obtain rfl : l' = .hand c' := by simpa [Exec.In, hfr] using hin2
      obtain ⟨v2, hv2, -⟩ := hand_val V hh T hw2 hwl2
      rw [h5, hv2] at h; cases h
    · subst hn'
      have hfw : (H.fp w)[0]? = some (.hand c') := by
        by_cases hi : H.IsInit w
        · obtain ⟨l', v', hz⟩ := hi
          simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at hwl
          simp [Exec.fp, hz, hwl]
        · obtain ⟨u, i, j, v, n, fp, s, r, h1, h2, -, -, -, h6, q, m, q1, hd⟩ := put_at V hh (T := T) (c := 0) (.inr ⟨c', rfl⟩) hi hw' hwl
          obtain ⟨-, ⟨rfl, -⟩ | ⟨⟨c2, rfl⟩, -⟩⟩ := hd.basePuts h6
          · obtain ⟨_, h, -⟩ := mem_by.1 h1; rw [sm_eq] at h; cases h
          · obtain rfl : c' = c2 := by simpa using h1
            simp [Exec.fp, h2, Ev.fp]
      have := (hpart w _ hrf).2 0 0 (v % 256) rfl hfw (by rw [hv, hbits]; simp [Val.part, bits])
      rw [hbits] at this
      simp [Val.part, bits] at this
      simp only [Op.answers, Cond.eval_cmp, beq_iff_eq, Option.some.injEq] at hs
      have h256 : n' % 256 ≠ 0 := by simp [Cmp.on, Cmp.test] at hs; omega
      have h1 : Val.loaded 1 (.num n') 0 = 1 := by change n' % 256 = 1; omega
      rw [h1]; decide

/-- **What is loaded for the base of Tensor Memory is 0**, once the load is done. -/
theorem base_zero_of (ht : T.tag t i = some y) (hy : y.act = .ptr) (hd0 : ∀ {j n : Nat} {z : Ev Loc}, ownAt runs t i j n = some z → ∃ e, H.ev e = .own t (t, i) j z) : (T.told t (i + 1)).ptr = 0 := by
  obtain ⟨r, hr⟩ := Track.tag_rec ht
  have hF := (stands (Track.mem ht)).2
  rw [hy] at hF; simp only at hF
  have hv : y.v = 0 := by rcases hF with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have hz := Track.Came.zero V (.inl ht) hv
  obtain ⟨-, -, hm⟩ := Track.made ht hr
  cases hm with
  | stray _ _ h => rw [hy] at h; rcases h.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  | did hmm hd _ _ =>
    rw [hy] at hd
    generalize hq1 : T.told t (i + 1) = q1 at hd
    generalize T.told t i = q at hd hz
    cases hd with
    | bad h => cases h
    | loose h => exact absurd hz.1 h
    | @ptr _ v _ hq hv2 =>
    obtain ⟨e, he⟩ := hd0 (j := 0) (n := 0) (z := .acc ⟨by_ t.1 ptrAt 4, .read .weak .ret v⟩) (by simp [ownAt, hr])
    have hf : Nears runs H t i := .of he
    -- the lane that leads has put it before
    have hu := V.set.nthreads
    let u : Thread k := (t.1, ⟨0, by omega⟩)
    have hu0 : wp u = 0 := by simp [u]
    have hu1 : ln u = 0 := by simp [u]
    have key : ∃ a b', (∃ i0 j0, H.ev a = .own u (u, i0) j0 (.acc ⟨by_ t.1 ptrAt 4, .write .weak (32 * b')⟩)) ∧ 32 * b' % 2 ^ 32 = 0 ∧ H.BasePath a e := by
      have fin {i1 j1 : Nat} {x1 : Entry} {b1 : Access Loc Empty .thread} {a1 b2 : E} (hx1 : T.Came u i1 x1) (hl : grant0.lt x1) (ha1 : H.ev a1 = .own u (u, i1) j1 (.acc b1)) (htc : tcEv (.acc b1) = false) (hs : H.Sync a1 b2) (hb1 : ¬H.IsRestrictedFence a1) (hb2 : ¬H.IsRestrictedFence b2) (hp : H.BasePath b2 e) :
          ∃ a b', (∃ i0 j0, H.ev a = .own u (u, i0) j0 (.acc ⟨by_ t.1 ptrAt 4, .write .weak (32 * b')⟩)) ∧ 32 * b' % 2 ^ 32 = 0 ∧ H.BasePath a e := by
        obtain ⟨i0, hi0, ht0⟩ := hx1.all V (grant_mem V hh hu0) hl rfl
        obtain ⟨a, j0, b', ha, hb'⟩ := put_zero V hh ht0 hu0 hu1 ((Nears.of ha1).le (by omega))
        exact ⟨a, b', ⟨i0, j0, ha⟩, hb', ((V.path ha ha1 (.inl hi0) rfl htc).trans (hs.base hb1 hb2)).trans hp⟩
      rcases hF with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
      · -- through the warp's barrier
        have hmem : op 819 (m0 0 + 1) .wbar ∈ plan a N t := by unfold plan acts before; rw [hw]; simp
        obtain ⟨i1, hi1, ht1⟩ := Track.Came.all V (.inl ht) hmem (.inr ⟨rfl, .inr ⟨rfl, show 819 < 823 by decide⟩⟩) rfl
        obtain ⟨r1, hr1⟩ := Track.tag_rec ht1
        have hfl := fine_at V hh (same_none T) ht1 rfl (.inl rfl) hr1 (hf.le (by omega))
        have : ∃ v, r1.own[1]? = some [.acc ⟨[.meet t.1 (wp t) full (m0 0 + 1)], .read (.strong .acquire .cta) (.wait (.reached 32)) v⟩] := by
          have hz1 := Track.Came.zero V (.inl ht1) rfl
          obtain ⟨-, -, hm⟩ := Track.made ht1 hr1
          cases hm with
          | stray h _ _ => exact absurd h.1 (by simp [op])
          | did hmm hd _ _ =>
            rw [hz1.2, Nat.add_zero] at hmm; subst hmm
            have hd : Did k d t.1 (wp t) (ln t) 819 (m0 0 + 1) .wbar _ r1 _ _ := hd
            generalize T.told t i1 = q at hd; generalize T.told t (i1 + 1) = q' at hd
            cases hd with
            | wbar => exact ⟨_, rfl⟩
            | bad => simp [StepOut.fails] at hfl
            | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
        obtain ⟨v1, h1⟩ := this
        obtain ⟨b2, hb2⟩ := V.there hf (by omega) hr1 (j := 1) (n := 0) (by rw [h1]; rfl)
        obtain ⟨a1, i2, j2, s', v', ha1, hcm, -, hs⟩ := met_all V hh (same_none T) (u := u) (.inl ht1) rfl (.inl rfl) hb2 rfl (by rw [hu0, hw])
        exact fin hcm (.inr ⟨rfl, .inr ⟨rfl, show 818 < 819 by decide⟩⟩) ha1 rfl (hs rfl) (not_restrictedFence_acc ha1) (not_restrictedFence_acc hb2) (V.path hb2 he (.inl hi1))
      · -- through the block's barrier
        have hmem : op 1094 (m0 (wp t)) (.barSync 6 160) ∈ plan a N t := by unfold plan acts before; rw [ite_eq_right (show ¬wp t = 0 by omega), ite_eq_left hw]; simp
        obtain ⟨i1, hi1, ht1⟩ := Track.Came.all V (.inl ht) hmem (.inr ⟨rfl, .inr ⟨rfl, show 1094 < 1095 by decide⟩⟩) rfl
        obtain ⟨r1, hr1⟩ := Track.tag_rec ht1
        have hfl := fine_at V hh (same_none T) ht1 rfl (.inl rfl) hr1 (hf.le (by omega))
        obtain ⟨v0, -, h1⟩ := bar_rec V hh ht1 hr1 (.inl hfl) (.inr rfl)
        obtain ⟨v1, h1⟩ := h1 rfl
        obtain ⟨b2, hb2⟩ := V.there hf (by omega) hr1 (j := 3) (n := 0) (by rw [h1]; rfl)
        obtain ⟨a1, i2, x2, v', ha1, ht2, hx2, hs⟩ := bar_all V hh (T := T) (u := u) hb2 rfl (.inl hu0)
        refine fin (.inl ht2) ?_ ha1 rfl hs (not_restrictedFence_acc ha1) (not_restrictedFence_acc hb2) (V.path hb2 he (.inl hi1))
        have hF := (stands (Track.mem ht2)).2
        rcases hx2 with hx2 | hx2 <;> rw [hx2] at hF
        · rw [hF.1, hu0]; exact .inr ⟨rfl, .inr ⟨rfl, show 818 < 822 by decide⟩⟩
        · have := hF.1; rw [hu0] at this; omega
    obtain ⟨a, b', ⟨i0, j0, ha⟩, hb', hp⟩ := key
    have hne : a ≠ e := by rintro rfl; have := ha.symm.trans he; simp at this
    have hc := (BasePath.reach hp).cause hne (proxy_own ha) (proxy_own he)
    have haw : H.Writes a := by simp [Exec.Writes, acc?, ha, Op.writes]
    have hai : ¬H.IsInit a := not_init_own ha
    have hfa : H.fp a = by_ t.1 ptrAt 4 := by simp [Exec.fp, ha, Ev.fp]
    have hfe : H.fp e = by_ t.1 ptrAt 4 := by simp [Exec.fp, he, Ev.fp]
    have hrf : ∀ l, H.In e l → H.rf a l e := fun l hl => by
      obtain ⟨w, hw⟩ := V.ha.wf.rf_total e l (by simp [Exec.Reads, acc?, he, Op.reads]) hl
      obtain ⟨hww, -, hwl, -⟩ := V.ha.wf.rf_wf _ _ _ hw
      have hal : H.In a l := by rw [Exec.In, hfa, ← hfe]; exact hl
      by_cases hi : H.IsInit w
      · exact (V.ha.no_read_init hw hi haw hal hai hne hc).elim
      · have hl' := hl
        rw [Exec.In, hfe] at hl'
        obtain ⟨p, rfl, h1, h2⟩ := mem_by.1 hl'
        have hp4 : 384 ≤ p ∧ p < 388 := by unfold ptrAt at h1 h2; omega
        rwa [put_one V hh T hp4 hp4 hi hww hwl hai haw hal] at hw
    have ret := V.ha.wf.rv_wf e (by simp [Exec.Reads, acc?, he, Op.reads])
    have hrv : H.rv e = v := by simp [Exec.rv, acc?, he, Op.mapR, Op.rv?]
    have hwv : H.wv a = .num (32 * b') := by simp [Exec.wv, acc?, ha]
    rw [hrv, hfe] at ret
    rcases ret with ⟨h, w, l, h1, h2⟩ | ⟨⟨n, rfl, hlt⟩, hpart⟩
    · have := V.ha.wf.rf_unique _ _ _ _ h1 (hrf l (V.ha.wf.rf_wf _ _ _ h1).2.2.2)
      rw [h2, this, hwv] at h; cases h
    · rw [hv2 n rfl]
      have hb (p : Nat) : (H.space (sm t.1 p)).bits = 8 := by rw [(V.sp_sm _ _).1]; rfl
      have part (q : Nat) (hq : q < 4) : n / 2 ^ (8 * q) % 256 = 0 := by
        have hg : (by_ t.1 ptrAt 4)[q]? = some (sm t.1 (ptrAt + q)) := by simp [by_, List.getElem?_range hq]
        have hin : H.In e (sm t.1 (ptrAt + q)) := by rw [Exec.In, hfe]; exact List.mem_of_getElem? hg
        have := (hpart a _ (hrf _ hin)).2 q q (32 * b' / 2 ^ (8 * q) % 256) hg (by rw [hfa]; exact hg) (by rw [hwv, hb]; simp [Val.part, bits])
        rw [hb] at this
        simp only [Val.part, bits, Option.some.injEq] at this
        rw [show (2 : Nat) ^ 8 = 256 from rfl] at this
        rw [this]
        rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
      have h0 := part 0 (by decide); have h1 := part 1 (by decide); have h2 := part 2 (by decide); have h3 := part 3 (by decide)
      omega
theorem base_zero (ht : T.tag t i = some y) (hy : y.act = .ptr) (hf : Nears runs H t (i + 1)) : (T.told t (i + 1)).ptr = 0 := by
  obtain ⟨r, hr⟩ := Track.tag_rec ht
  exact base_zero_of V hh ht hy fun h => V.there hf (Nat.lt_succ_self _) hr (by simpa [ownAt, hr] using h)
end
end Lachesis.GemmListener
