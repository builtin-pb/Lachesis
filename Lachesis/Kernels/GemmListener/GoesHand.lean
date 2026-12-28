import Kernels.GemmListener.TmemAlloc
import Kernels.GemmListener.GoesPast

/-! # The waits of an allocation, of giving up the right to one, and of a free -/

namespace Lachesis.GemmListener
open Front Exec

variable {k : KLaunch} {d : KDecoded}

/-- A blocking wait at a word goes if each last write there lets it. -/
theorem one_goes {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hH : H.Admitted) (hfin : Set.Finite {e | ¬H.IsInit e}) {z : Loc} {w0 : {e // D e}} (h0 : H.IsInit w0) (hl0 : H.In w0 z)
    {t : Thread k} {r : Thread k × Nat} {j : Nat} {o : Op Empty .thread} {b : E} (hb : G.ev b = .own t r j (.acc ⟨[z], o⟩))
    (hval : ∀ w, H.Writes w → H.In w z → (∀ w', H.Writes w' → H.In w' z → ¬H.co w w') → (H.wv w).obj = true ∧ (o.withVal (H.wv w)).answers = true) : G.AnswersLast H b := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := last_write hH (A := hfin.toFinset.filter fun w => H.Writes w ∧ H.In w z) (l := z) (fun w hw hl => by
    by_cases hi : H.IsInit w
    · exact .inl hi
    · exact .inr (Finset.mem_filter.2 ⟨by simpa using hi, hw, hl⟩)) (fun a ha => (Finset.mem_filter.1 ha).2) h0 hl0
  obtain ⟨h4, h5⟩ := hval w h1 h2 h3
  refine ⟨H.wv w, h4, ⟨w, z, by simp [Exec.In, Exec.fp, hb, Ev.fp], h1, h2, h3⟩, fun w' l' hbl hw1 hw2 hw3 => ?_, ?_⟩
  swap
  · cases o with
    | read _ u => cases u <;> simpa [Exec.acc?, hb, Op.mapR, Op.withVal, Op.answers] using h5
    | rmw _ _ u => rcases u with _ | u <;> first | (simp [Exec.acc?, hb, Op.mapR, Op.withVal, Op.answers]; done) | (cases u <;> simpa [Exec.acc?, hb, Op.mapR, Op.withVal, Op.answers] using h5)
    | _ => simp [Exec.acc?, hb, Op.mapR, Op.withVal, Op.answers]
  obtain rfl : l' = z := by simpa [Exec.In, Exec.fp, hb, Ev.fp] using hbl
  by_contra hne
  have hne : w' ≠ w := fun e => hne (by rw [e])
  rcases hH.wf.co_total w' w hw1 h1 ⟨l', hw2, h2⟩ hne with h | h
  · exact hw3 w h1 h2 h
  · exact h3 w' hw1 hw2 h

/-- A record that has not failed, or that has a wait. -/
def Sound (r : Rec) : Prop := r.fails = false ∨ ∃ (j n : Nat) (a : Access Loc Empty .thread), (r.own[j]?).bind (·[n]?) = some (.acc a) ∧ a.op.blocks = true

theorem sound_bad {l : Loc} {o : Offer} {ins : Offers} {us : List (List (Access Loc Nat .unit))} (h : Sound (⟨[[.meet l o ins], [.fail]], us⟩ : Rec)) : False := by
  rcases h with h | ⟨j, n, a, h, -⟩
  · cases h
  · rcases j with _ | _ | j <;> rcases n with _ | n <;> simp at h

/-- What the lane does that leads an allocation, and which of its waits come behind. -/
theorem Did.alloc_lead {c w p m : Nat} {q : St} {r : Rec} {m' : Nat} {q' : St} (h : Did k d c w 0 p m .alloc q r m' q') (h0 : q.ptr = 0) (hf : Sound r) :
    (rk k c % 2 = 0 → ∃ b, 32 * b % 2 ^ 32 = 0 ∧ (r.own[5]?).bind (·[0]?) = some (.acc ⟨[.hand c], .write (.strong .relaxed .cluster) (b + 1 : Nat)⟩)) ∧
    (rk k c % 2 = 1 → (r.own[4]?).bind (·[0]?) = some (.acc ⟨[.hand (bl k c (rk k c - 1))], .write (.strong .relaxed .cluster) (0 : Nat)⟩) ∧ ∃ v, (r.own[2]?).bind (·[0]?) = some (.acc ⟨[.hand (bl k c (rk k c - 1))], .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) v⟩)) ∧
    (∃ j9 v, 1 < j9 ∧ (r.own[j9]?).bind (·[0]?) = some (.acc ⟨[.meet c w full m], .rmw .weak .rendezvousArrive none v⟩) ∧ ∀ {j n : Nat} {a : Access Loc Empty .thread}, (r.own[j]?).bind (·[n]?) = some (.acc a) → a.op.blocks = true → 5 ≤ sub j a.op → j9 < j) ∧
    ∀ {j n : Nat} {a : Access Loc Empty .thread}, (r.own[j]?).bind (·[n]?) = some (.acc a) → a.op.blocks = true → 3 ≤ sub j a.op → (rk k c % 2 = 0 → 5 < j) ∧ (rk k c % 2 = 1 → 4 ≤ sub j a.op → 4 < j) := by
  have s1 {j : Nat} {s : Strength Rd} {v : Val} : sub j (.read s (.wait (.reached 32)) v) = 0 := rfl
  have s2 {j : Nat} {s : Strength Rd} {v : Val} : sub j (.read s (.wait (.cmp .eq 8 false 0 false)) v) = if j = 4 then 2 else 4 := rfl
  have s3 {j : Nat} {s : Strength Rd} {v : Val} : sub j (.read s (.wait (.cmp .ne 8 false 0 false)) v) = 3 := rfl
  have s4 {j : Nat} {s : Strength Rd} {v : Val} : sub j (.read s (.wait (.reached 33)) v) = 5 := rfl
  have s5 {j b : Nat} {v : Val} : sub j (.rmw .weak (.alloc b 16) (some (.wait (.room 16))) v) = 1 := rfl
  cases h with
  | allocLane hl => exact absurd rfl hl
  | allocEven hl hc hb hfit =>
    rename_i blk
    refine ⟨fun _ => ⟨_, hb, rfl⟩, fun h => by omega, ?_, fun {j n a} ha hbl hs => ⟨fun _ => ?_, fun h => by omega⟩⟩
    · cases blk
      · refine ⟨7, _, by decide, rfl, fun {j n a} ha hbl hs => ?_⟩
        rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at ha <;> first | omega | (subst ha; first | (cases hbl; done) | (simp only [s1, s2, s3, s4, s5] at hs; first | omega | (simp at hs; done)))
      · refine ⟨8, _, by decide, rfl, fun {j n a} ha hbl hs => ?_⟩
        rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at ha <;> first | omega | (subst ha; first | (cases hbl; done) | (simp only [s1, s2, s3, s4, s5] at hs; first | omega | (simp at hs; done) | (split at hs <;> omega)))
    · cases blk <;> rcases j with _ | _ | _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at ha <;> first | omega | (subst ha; first | (cases hbl; done) | (simp only [s1, s2, s3, s4, s5] at hs; first | omega | (simp at hs; done)))
  | allocOdd hl hc hb =>
    refine ⟨fun h => by omega, fun _ => ⟨rfl, _, rfl⟩, ⟨5, _, by decide, rfl, fun {j n a} ha hbl hs => ?_⟩, fun {j n a} ha hbl hs => ⟨fun h => by omega, fun _ hs => ?_⟩⟩
    all_goals rcases j with _ | _ | _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at ha <;> first | omega | (subst ha; first | (cases hbl; done) | (simp only [s1, s2, s3, s4, s5] at hs; first | omega | (simp at hs; done)))
  | bad => exact (sound_bad hf).elim
  | loose hp => exact absurd h0 hp

theorem Did.give_lead {c w p m : Nat} {q : St} {r : Rec} {m' : Nat} {q' : St} (h : Did k d c w 0 p m .relinquish q r m' q') (h0 : q.ptr = 0) (hf : Sound r) :
    (∃ v, (r.own[2]?).bind (·[0]?) = some (.acc ⟨[pool k c], .rmw .weak (.relinquish (rk k c % 2)) none v⟩)) ∧ ∀ {j n : Nat} {a : Access Loc Empty .thread}, (r.own[j]?).bind (·[n]?) = some (.acc a) → a.op.blocks = true → 1 ≤ sub j a.op → 2 < j := by
  cases h with
  | relinquish =>
    rename_i blk
    refine ⟨⟨_, rfl⟩, fun {j n a} ha hbl hs => ?_⟩
    cases blk <;> rcases j with _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met] at ha <;> first | omega | (subst ha; first | (cases hbl; done) | (simp [sub] at hs; done))
  | bad => exact (sound_bad hf).elim
  | loose hp => exact absurd h0 hp

theorem Did.free_lead {c w p m : Nat} {q : St} {r : Rec} {m' : Nat} {q' : St} (h : Did k d c w 0 p m .dealloc q r m' q') (h0 : q.ptr = 0) (hf : Sound r) :
    (∃ v, (r.own[2]?).bind (·[0]?) = some (.acc ⟨[pool k c], .rmw .weak (.dealloc (rk k c % 2) 0 16) none v⟩)) ∧ ∀ {j n : Nat} {a : Access Loc Empty .thread}, (r.own[j]?).bind (·[n]?) = some (.acc a) → a.op.blocks = true → 1 ≤ sub j a.op → 2 < j := by
  cases h with
  | dealloc =>
    rename_i blk _
    refine ⟨⟨_, rfl⟩, fun {j n a} ha hbl hs => ?_⟩
    cases blk <;> rcases j with _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met] at ha <;> first | omega | (subst ha; first | (cases hbl; done) | (simp [sub] at hs; done))
  | bad => exact (sound_bad hf).elim
  | loose hp => exact absurd h0 hp

namespace World
variable {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {W : World k d {e // D e}} (R : W.Right) (S : W.Stall G)
  {t u : Thread k} {i j : Nat} {x y : Entry} {a : Access Loc Empty .thread} {b : E}
include S

/-- Who comes to an entry as early as the first wait has done there whatever stands before the waits that are not sooner. -/
theorem Least.done_at (h : W.Least G t i x j a b) (hs : 1 ≤ sub j a.op) (hu : clu u = clu t) (hy : y ∈ W.prog u) (hd : y.lead = false) (ht : tau k (rk k u.1) (wp u) y ≤ tau k (rk k t.1) (wp t) x) :
    ∃ i' r, W.Rcd u i' y r ∧ Sound r ∧ ∀ {j' n' : Nat} {y' : Ev Loc}, (r.own[j']?).bind (·[n']?) = some y' →
      (∀ {j2 n2 : Nat} {a2 : Access Loc Empty .thread}, (r.own[j2]?).bind (·[n2]?) = some (.acc a2) → a2.op.blocks = true → sub j a.op ≤ sub j2 a2.op → j' < j2) → ∃ e, W.Do u i' y j' y' e := by
  rcases h.reach S hu hy (fun h => by rw [hd] at h; cases h) (by unfold rank; omega) with ⟨i', r, O⟩ | ⟨i', j', a', b', H, hr⟩
  · exact ⟨i', r, O.toRcd, .inl O.fine, fun hy' _ => (O.all hy').imp fun _ he => ⟨O.tag, he⟩⟩
  · have hle : sub j a.op ≤ sub j' a'.op := by unfold rank at hr; omega
    have hbl := blocks_own H.ev H.waits.2.1
    rcases H.what with ⟨r, n, hc, hn⟩ | ⟨-, ⟨s, v, rfl⟩, -⟩
    · exact ⟨i', r, hc, .inr ⟨_, _, _, hn, hbl⟩, fun hy' hlt => (H.done hc.rec_ (hlt hn hbl hle) hy').imp fun _ he => ⟨hc.tag, he⟩⟩
    · have : sub j a.op ≤ 0 := hle
      omega

/-- The lane that allocates for block `r` of the cluster. -/
theorem alloc_thread (W : World k d {e // D e}) (t : Thread k) {r : Nat} (hr : r < 4) : ∃ u : Thread k, clu u = clu t ∧ rk k u.1 = r ∧ wp u = 0 ∧ ln u = 0 ∧ u.1.val = bl k t.1 r ∧ op 818 (m0 0) .alloc ∈ W.prog u := by
  obtain ⟨u, h1, h2, h3, h5, h6, -⟩ := W.thread_ t hr (w := 0) (by decide) (l := 0) (by decide)
  exact ⟨u, h1, h2, h3, h5, h6, mem_acts.2 (.inr (.inl (by rw [h3]; exact .head _)))⟩

include R in
/-- The end of an allocation: the lane that leads arrives once more. -/
theorem Least.last_goes {s : Strength Rd} {v : Val} (h : W.Least G t i x j ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 33)) v⟩ b) (ha : x.act = .alloc) : G.AnswersLast W.H b := by
  classical
  have hk := (kind h.mem).2; rw [ha] at hk; obtain ⟨hw, hx⟩ := hk
  obtain ⟨A, h1, h2, h3⟩ := h.all_come S (by rw [ha]; rfl)
  obtain ⟨u, g1, g2, g3, g4, g5, g6⟩ := alloc_thread S W t (W.set.rk_lt t.1)
  rw [own_bl W t] at g5
  rw [hw] at hx
  rw [← hx] at g6
  obtain ⟨i', r, hc, hf, hdo⟩ := h.done_at S (by change 1 ≤ 5; decide) g1 g6 (by rw [hx]; rfl) (by rw [Fin.ext g5, g3, hw])
  obtain ⟨m', hd⟩ := hc.did
  rw [ha, g4] at hd
  obtain ⟨j0, s0, v0, h4, h5, h6⟩ := (hd.comes hc.ptr rfl).resolve_right fun ⟨h7, h8⟩ => by
    rcases hf with hf | ⟨j, n, a, h9, h10⟩
    · rw [hf] at h7; cases h7
    · rw [h8 h9] at h10; cases h10
  obtain ⟨-, -, ⟨j9, v9, h7, h8, h9⟩, -⟩ := hd.alloc_lead hc.ptr hf
  obtain ⟨e1, D1⟩ := hdo h5 fun h hb _ => h6 h hb
  obtain ⟨e2, D2⟩ := hdo h8 fun h hb hs => h9 h hb hs
  rw [g5, g3, ← hw] at D1 D2
  have hne : e1 ≠ e2 := by rintro rfl; have := D1.ev.symm.trans D2.ev; have := (Event.own.inj this).2.2.1; omega
  have hth : W.H.thOf e1 = W.H.thOf e2 := by simp only [Exec.thOf, D1.ev, D2.ev]
  obtain ⟨e, he, hA⟩ : ∃ e, e ∉ A ∧ W.H.Arrival (.meet t.1 (wp t) full x.m) e := by
    by_cases he : e1 ∈ A
    · exact ⟨e2, fun h => hne (h3 _ he _ h hth), _, _, _, _, _, D2.ev⟩
    · exact ⟨e1, he, _, _, _, _, _, D1.ev⟩
  refine counted_goes R S (.inl ⟨_, _, _, rfl⟩) h.ev (A := insert e A) (fun a ha => ?_) (by rw [Finset.card_insert_of_notMem he, h1])
  rcases Finset.mem_insert.1 ha with rfl | ha
  · exact hA
  · exact h2 a ha

include R in
/-- A grant finds the pair's allocators empty: no other is made of them. -/
theorem Halt.grant_goes {b0 : Nat} {v : Val} (h : W.Halt G t i x j ⟨[pool k t.1], .rmw .weak (.alloc b0 16) (some (.wait (.room 16))) v⟩ b) (ha : x.act = .alloc) (h0 : ln t = 0) (hr : rk k t.1 % 2 = 0) (hj : j = 2) : G.AnswersLast W.H b := by
  subst hj
  obtain ⟨w0, hi0, hl0⟩ := init_ S (pool k t.1)
  refine one_goes W.ha W.he.finite_noninitial hi0 hl0 h.ev fun w hw hwl _ => (pool_room ?_ hwl).imp_right fun h => by simp [Op.withVal, Op.answers, h]
  by_contra hi
  obtain ⟨g, i', b1, v1, a, D, g1, g2, g3⟩ := pool_made R hw hwl hi
  have hk := (kind h.mem).2; rw [ha] at hk; obtain ⟨hwt, hx⟩ := hk
  obtain rfl : g = t := thread_ext (g1.trans (fst_even W.set t.1.isLt hr)) (g2.trans hwt.symm) (g3.trans h0.symm)
  obtain ⟨j0, y0, e0, D0⟩ := h.do_
  obtain rfl : i' = i := by
    rw [hx, hwt] at D0
    have : ¬(op 818 (m0 0) Act.alloc).lt (op 818 (m0 0) Act.alloc) := by unfold Entry.lt; omega
    have h1 := mt (R.order D D0).1 this; have h2 := mt (R.order D0 D).1 this
    omega
  obtain ⟨name, inj, -, hn, -⟩ := S.whole.upTo
  obtain ⟨n1, j1, a1, b1, c1⟩ := Prog.own_name hn (S.part.own_iff.1 D.ev)
  obtain ⟨n2, j2, a2, b2, c2⟩ := Prog.own_name hn h.ev
  cases a1; cases a2
  obtain ⟨r, n, hc, -⟩ : ∃ (r : Rec) (n : Nat), W.Rcd g i' x r ∧ (r.own[2]?).bind (·[n]?) = some (.acc ⟨[pool k g.1], .rmw .weak (.alloc b0 16) (some (.wait (.room 16))) v⟩) := by
    rcases h.what with h | ⟨-, ⟨_, _, h9⟩, -⟩
    · exact h
    · cases h9
  simp only [ownAt, hc.rec_, Option.bind_some] at c1 c2
  have only {n : Nat} {y : Ev Loc} (h : (r.own[2]?).bind (·[n]?) = some y) : n = 0 := by
    obtain ⟨m', hd⟩ := hc.did
    have hp := hc.ptr
    generalize W.told g i' = q0 at hd hp
    generalize W.told g (i' + 1) = q1 at hd
    rw [ha] at hd
    rcases n with _ | n
    · rfl
    cases hd with
    | allocLane hl => exact absurd h0 hl
    | allocEven => simp [met] at h
    | allocOdd _ hc => omega
    | bad => simp at h
    | loose hp' => exact absurd hp hp'
  obtain rfl := only c1; obtain rfl := only c2
  exact h.waits.1 (inj (b1.trans b2.symm) ▸ a.2)

omit S in
theorem last_or {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hH : H.Admitted) {e w : {e // D e}} {z : Loc} (he : H.Writes e) (hel : H.In e z) (hw : H.Writes w) (hwl : H.In w z) (hlast : ∀ w', H.Writes w' → H.In w' z → ¬H.co w w') : e = w ∨ H.co e w := by
  by_cases h : e = w
  · exact .inl h
  · exact .inr ((hH.wf.co_total w e hw he ⟨z, hwl, hel⟩ (Ne.symm h)).resolve_left (hlast e he hel))

/-- The pair's other block, and the lane that has its allocator. -/
theorem mate_thread (W : World k d {e // D e}) (t : Thread k) : ∃ u : Thread k, clu u = clu t ∧ rk k u.1 = mate (rk k t.1) ∧ wp u = 0 ∧ ln u = 0 ∧ u.1.val = bl k t.1 (mate (rk k t.1)) ∧
    ∃ m m', (⟨W.sq (clu t) + 1, 0, 1034, m, .relinquish, false⟩ : Entry) ∈ W.prog u ∧ ⟨W.sq (clu t) + 1, 0, 1088, m', .dealloc, false⟩ ∈ W.prog u := by
  have h4 := W.set.rk_lt t.1
  obtain ⟨u, h1, h2, h3, h5, h6, -⟩ := W.thread_ t (show mate (rk k t.1) < 4 by unfold mate; split <;> omega) (w := 0) (by decide) (l := 0) (by decide)
  obtain ⟨m, m', h7, h8⟩ := mem_end (k := k) (c := u.1) (V := W.sq (clu t)) h3
  exact ⟨u, h1, h2, h3, h5, h6, m, m', mem_acts.2 (.inr (.inr (.inr (by rw [h1]; exact h7)))), mem_acts.2 (.inr (.inr (.inr (by rw [h1]; exact h8))))⟩

/-- They share the word, and have a side of it each. -/
theorem mate_pool (W : World k d {e // D e}) {t u : Thread k} (h : u.1.val = bl k t.1 (mate (rk k t.1))) (hr : rk k u.1 = mate (rk k t.1)) : pool k u.1 = pool k t.1 ∧ rk k u.1 % 2 = 1 - rk k t.1 % 2 := by
  refine ⟨?_, by rw [hr]; unfold mate; split <;> omega⟩
  rw [pool_fst, pool_fst, h]; exact congrArg (Loc.alloc · 2) (fst_oth W.set t.1.isLt)

include R in
/-- **The wait until the other block has given up its right.** -/
theorem Least.give_goes {v : Val} (h : W.Least G t i x j ⟨[pool k t.1], .read .weak (.wait (.relinquished (1 - rk k t.1 % 2))) v⟩ b) (ha : x.act = .relinquish) : G.AnswersLast W.H b := by
  have hk := (kind h.mem).2; rw [ha] at hk; obtain ⟨hw, hv, hj, hi, -⟩ := hk
  obtain ⟨u, h1, h2, h3, h5, h6, m, -, h7, -⟩ := mate_thread S W t
  obtain ⟨i', r, hc', hf, hdo⟩ := h.done_at S (by change 1 ≤ 1; decide) h1 h7 rfl (by
    unfold tau phase local_; rw [hv, h3, hw, hi, hj]; simp [show ∀ r : Nat, (if r % 2 = 0 then 2 else 2) = 2 from fun r => ite_self _])
  obtain ⟨m', hd⟩ := hc'.did
  rw [h5] at hd
  obtain ⟨⟨v1, h8⟩, h9⟩ := hd.give_lead hc'.ptr hf
  obtain ⟨e, De⟩ := hdo h8 fun h hb hs => h9 h hb hs
  obtain ⟨g1, g2⟩ := mate_pool S W h6 h2
  rw [g1, g2] at De
  have hm : W.Makes (fst k t.1) (.relinquish (1 - rk k t.1 % 2)) e := ⟨_, _, _, _, _, De.ev⟩
  obtain ⟨w0, hi0, hl0⟩ := init_ S (pool k t.1)
  exact one_goes W.ha W.he.finite_noninitial hi0 hl0 h.ev fun w hw hwl hlast => (pool_left R hm (by omega) hw hwl (last_or W.ha hm.write.1 hm.write.2.1 hw hwl hlast)).imp_right fun h => by simp [Op.withVal, Op.answers, h]

include R in
/-- **The wait until the other block has freed its columns.** -/
theorem Least.free_goes {v : Val} (h : W.Least G t i x j ⟨[pool k t.1], .read .weak (.wait (.freed (1 - rk k t.1 % 2) 0 16)) v⟩ b) (ha : x.act = .dealloc) : G.AnswersLast W.H b := by
  have hk := (kind h.mem).2; rw [ha] at hk; obtain ⟨hw, hv, hj, hi, -⟩ := hk
  obtain ⟨u, h1, h2, h3, h5, h6, m, m1, h7, h7'⟩ := mate_thread S W t
  have ht : tau k (rk k u.1) (wp u) ⟨W.sq (clu t) + 1, 0, 1088, m1, .dealloc, false⟩ ≤ tau k (rk k t.1) (wp t) x := by
    unfold tau phase local_; rw [hv, h3, hw, hi, hj]; simp
  obtain ⟨i', r, hc', hf, hdo⟩ := h.done_at S (by change 1 ≤ 1; decide) h1 h7' rfl ht
  obtain ⟨m', hd⟩ := hc'.did
  rw [h5] at hd
  obtain ⟨⟨v1, h8⟩, h9⟩ := hd.free_lead hc'.ptr hf
  obtain ⟨e, De⟩ := hdo h8 fun h hb hs => h9 h hb hs
  obtain ⟨g1, g2⟩ := mate_pool S W h6 h2
  rw [g1, g2] at De
  have hm : W.Makes (fst k t.1) (.dealloc (1 - rk k t.1 % 2) 0 16) e := ⟨_, _, _, _, _, De.ev⟩
  obtain ⟨w0, hi0, hl0⟩ := init_ S (pool k t.1)
  exact one_goes W.ha W.he.finite_noninitial hi0 hl0 h.ev fun w hw hwl hlast => (pool_freed R hm (by omega) hw hwl (last_or W.ha hm.write.1 hm.write.2.1 hw hwl hlast)).imp_right fun h => by simp [Op.withVal, Op.answers, h]
end World
end Lachesis.GemmListener
