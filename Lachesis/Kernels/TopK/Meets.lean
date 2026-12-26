import Kernels.TopK.Warp

/-! # A warp's meetings in a phase -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

/-- **A done meeting has heard every lane, in a record that the lane has come to.** -/
theorem World.hears (W : World k d T0 runs G n) {t : Thread k} {j m : Nat} (hn : j < n t) {o : Offer} {ins : Offers} (h1 : ownAt runs t j 0 0 = some (.meet (.meet t.1 (t.2.val / 32) full m) o ins))
    (h2 : ∃ v, ownAt runs t j 1 0 = some (.acc ⟨[.meet t.1 (t.2.val / 32) full m], .read .weak (.wait (.reached 32)) v⟩)) (q : Fin 32) :
    ∃ i ≤ n (mate W.set t q), ∃ o' ins', ins q = some o' ∧ ownAt runs (mate W.set t q) i 0 0 = some (.meet (.meet t.1 (t.2.val / 32) full m) o' ins') := by
  obtain ⟨v, h2⟩ := h2
  obtain ⟨b, hb⟩ := W.event hn h2
  obtain ⟨_, _, _, u, hlu, a, ⟨i, k', s, u', hev, j', o', ins', h'⟩, _⟩ := Warp.lane_joined (.unpaired W.set.dec.paired) W.later W.up W.joined W.adm (t := t) (by rw [W.set.peers]; exact hb) (W.set.lanes t ▸ full_names q) (full_names q)
  obtain ⟨rfl, rfl, h3⟩ := W.meet_first h'
  simp only [Loc.meet.injEq] at h3
  have hu : u = mate W.set t q := by rw [← hlu]; exact mate_eq W.set (Fin.ext h3.1.symm) h3.2.1.symm
  subst hu
  exact ⟨i, W.lim hev, o', ins', (W.met _ _ _ _ _ _ _ h1 _ _).2 ⟨_, i, 0, 0, ins', h', hlu⟩, h'⟩

/-- Where a stall is looked at, the record of a meeting that a thread has come to has its arrival. -/
theorem World.came (W : World k d T0 runs G n) (hst : Stall runs n) {u : Thread k} {i m c : Nat} {a : Act} {r : Rec} (hi : i ≤ n u) (hr : (runs u)[i]? = some r) (hw : (∃ ans, Did (env k d u) m c a ans r ∧ a.meets = 1) ∨ Bad (env k d u) m a r) :
    ∃ e v', G.ev e = .own u (u, i) 0 (.acc ⟨[.meet u.1 (u.2.val / 32) full m], .rmw .weak .rendezvousArrive none v'⟩) := by
  -- the arrival is in the record
  have key : ∃ v', (r.own[0]?).bind (·[1]?) = some (.acc ⟨[.meet u.1 (u.2.val / 32) full m], .rmw .weak .rendezvousArrive none v'⟩) := by
    rcases hw with ⟨ans, hd, ha⟩ | hb
    · cases hd <;> simp [Act.meets] at ha <;> exact ⟨_, rfl⟩
    · rcases Nat.lt_or_eq_of_le hi with h | rfl
      · exact absurd (W.mode hst h hr) (by rw [hb.fails]; decide)
      · obtain ⟨k', q, fp, s, cd, v, h1, -⟩ := W.stuck hr
        cases hb with
        | lone => exact ⟨_, rfl⟩
        | _ => rcases k' with _ | _ | k' <;> rcases q with _ | q <;> simp [StepOut.fail] at h1
  obtain ⟨v', key⟩ := key
  rcases Nat.lt_or_eq_of_le hi with h | rfl
  · obtain ⟨e, he⟩ := W.event h (show ownAt runs u i 0 1 = some _ by simpa [ownAt, hr] using key)
    exact ⟨e, v', he⟩
  · obtain ⟨k', q, fp, s, cd, v, h1, -, h2, -⟩ := W.stuck hr
    have hk : 0 < k' := by
      rcases Nat.eq_zero_or_pos k' with rfl | h
      · exfalso
        rcases hw with ⟨ans, hd, ha⟩ | hb
        · cases hd <;> simp [Act.meets] at ha <;> rcases q with _ | _ | q <;> simp [meetRec, barRec, arrRec, awaitRec] at h1
        · cases hb <;> rcases q with _ | _ | q <;> simp [meetRec, StepOut.fail] at h1
      · exact h
    obtain ⟨e, he⟩ := h2 0 1 _ hk key
    exact ⟨e, v', he⟩

/-- **A thread whose warp has come does not wait for its warp**: it waits at a barrier. -/
theorem World.past_meet (W : World k d T0 runs G n) {t : Thread k} {m c : Nat} {a : Act} {r : Rec} (hr : (runs t)[n t]? = some r) (hw : (∃ ans, Did (env k d t) m c a ans r ∧ a.meets = 1) ∨ Bad (env k d t) m a r)
    (hall : ∀ q : Fin 32, ∃ e i v', G.ev e = .own (mate W.set t q) (mate W.set t q, i) 0 (.acc ⟨[.meet t.1 (t.2.val / 32) full m], .rmw .weak .rendezvousArrive none v'⟩)) :
    (∃ s ans, a = .bar s ∧ Did (env k d t) m c a ans r) ∨ ∃ s ans, a = .await s ∧ Did (env k d t) m c a ans r := by
  obtain ⟨k', q, fp, s, cd, v, h1, -, h2, h3⟩ := W.stuck hr
  have no1 : ¬(k' = 1) := by
    rintro rfl
    have : fp = [.meet t.1 (t.2.val / 32) full m] ∧ cd = .reached 32 := by
      rcases hw with ⟨ans, hd, ha⟩ | hb
      · cases hd <;> simp [Act.meets] at ha <;> rcases q with _ | q <;> simp [meetRec, barRec, arrRec, awaitRec, Warp.env_meet, W.set.peers] at h1 <;> exact ⟨h1.1.symm, h1.2.2.1.symm⟩
      · cases hb <;> rcases q with _ | q <;> simp [meetRec, StepOut.fail, Warp.env_meet, W.set.peers] at h1
        exact ⟨h1.1.symm, h1.2.2.1.symm⟩
    obtain ⟨rfl, rfl⟩ := this
    exact W.meet_answers hall h3
  rcases hw with ⟨ans, hd, ha⟩ | hb
  · have hd' := hd
    cases hd with
    | bar => exact .inl ⟨_, _, rfl, hd'⟩
    | await => exact .inr ⟨_, _, rfl, hd'⟩
    | coll | arr => exfalso; rcases k' with _ | _ | _ | k' <;> rcases q with _ | _ | q <;> simp [meetRec, arrRec] at h1 no1
    | _ => simp [Act.meets] at ha
  · exfalso
    cases hb <;> rcases k' with _ | _ | _ | k' <;> rcases q with _ | _ | q <;> simp [meetRec, StepOut.fail] at h1 no1

variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r w : Nat}

theorem mate_th (W : Setup k d) {c : Fin k.nctas} {w q0 : Nat} (hw : w < 32) (h0 : q0 < 32) (q : Fin 32) : mate W (th W c (32 * w + q0)) q = th W c (32 * w + q) := by
  have h1 := th_val W (c := c) (q := 32 * w + q0) (by omega)
  have h2 := q.isLt
  refine Prod.ext rfl (Fin.ext ?_)
  rw [th_val W (by omega)]
  change 32 * ((th W c (32 * w + q0)).2.val / 32) + q.val = _
  rw [h1]; omega

section
variable {c : Fin k.nctas} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r)
include H

omit H in
/-- A meeting's action has no failure of its own but the meeting's. -/
theorem no_stop {e : Env Reg Loc} {m c : Nat} {a : Act} {ans : List Nat} {o : Offer} (ho : a.offer = some o) : ¬Did e m c a ans failRec := fun h => by
  generalize hr : failRec = r at h
  cases h <;> first | (cases ho; done) | (simp [failRec, meetRec, barRec, arrRec, awaitRec] at hr)

/-- **A warp's meeting**: where its lanes stand at meetings `a q`, at one line, whoever's record of it is done has heard them all, and none has stopped. -/
theorem Hyp.meets {C : Nat} (hw : w < 32) {a : Nat → Act} {K : Nat → List Nat → Tree} {o : Nat → Offer} {m s : Nat} {es ex : Nat → List Eff}
    (hS : ∀ q < 32, H.LaneAt (th H.ru.world.set c (32 * w + q)) (.act (a q) (K q)) m (es q) (ex q) C) (ho : ∀ q < 32, (a q).offer = some (o q)) (hs : ∀ q < 32, (o q).site = s) (hout : ∀ q < 32, ¬Out (2 * σ) (a q)) {q0 : Nat} (h0 : q0 < 32)
    (hf : ∀ s g f, a q0 = .coll s g f → f (fun q => some (o q)) ≠ none) (hg : ∀ s, a q0 = .bar s → ∀ q < 32, (o q).arg = 0)
    {j : Nat} (hle0 : I (th H.ru.world.set c (32 * w + q0)) ≤ n (th H.ru.world.set c (32 * w + q0))) (hSt : Stood k d runs G n M Gx D c b σ I R A x H.Vs (th H.ru.world.set c (32 * w + q0)) (.act (a q0) (K q0)) m j (es q0) C) :
    (∀ i r, j ≤ i → i ≤ n (th H.ru.world.set c (32 * w + q0)) → (runs (th H.ru.world.set c (32 * w + q0)))[i]? = some r → isMeet r = false ∧ (i < n (th H.ru.world.set c (32 * w + q0)) → Quiet r)) ∧ ¬Stall runs n ∧ Few runs n (th H.ru.world.set c (32 * w + q0)) C ∨
      ∃ j1 r0, (j ≤ j1 ∧ j1 ≤ C) ∧ (runs (th H.ru.world.set c (32 * w + q0)))[j1]? = some r0 ∧ mc (runs (th H.ru.world.set c (32 * w + q0))) j1 = m ∧ isMeet r0 = true ∧ cc (runs (th H.ru.world.set c (32 * w + q0))) j1 = 2 * σ ∧
        (∀ i, j ≤ i → i < j1 → ∀ r', (runs (th H.ru.world.set c (32 * w + q0)))[i]? = some r' → Quiet r') ∧ (j1 = n (th H.ru.world.set c (32 * w + q0)) ∧ ((∃ ans, Did (env k d (th H.ru.world.set c (32 * w + q0))) m (2 * σ) (a q0) ans r0) ∨ Bad (env k d (th H.ru.world.set c (32 * w + q0))) m (a q0) r0) ∨ j1 < n (th H.ru.world.set c (32 * w + q0)) ∧
          (∀ q < 32, ∃ j, Stood k d runs G n M Gx D c b σ I R A x H.Vs (th H.ru.world.set c (32 * w + q)) (.act (a q) (K q)) m j (es q) C ∧ ex q = []) ∧
          ∃ ans, Did (env k d (th H.ru.world.set c (32 * w + q0))) m (2 * σ) (a q0) ans r0 ∧ Cur' k d runs n (th H.ru.world.set c (32 * w + q0)) (j1 + 1) (K q0 ans) (m + 1) (2 * σ + (a q0).clus) (C + (Qb + 1)) ∧
            ∀ o' ins, (r0.own[0]?).bind (·[0]?) = some (.meet ((env k d (th H.ru.world.set c (32 * w + q0))).meet full m) o' ins) → ∀ q : Fin 32, ins q = some (o q)) := by
  have W := H.ru.world
  set t := th H.ru.world.set c (32 * w + q0) with ht
  have htw : t.2.val / 32 = w := by rw [ht, th_val _ (by omega)]; omega
  have hle := hSt.log.lt
  rcases hSt.cur.step W.set with ⟨h1, hnx⟩ | ⟨j1, r0, h1, h2, h3, h4, h5, hwent⟩
  · refine .inl ⟨fun i r h2 _ h3 => ⟨(h1 i r h2 h3).shape.1, fun _ => h1 i r h2 h3⟩, fun hst => ?_, fun i _ h => by have := hnx.2; omega⟩
    have hlt : n t < (runs t).length := (hnx.1 hst).resolve_right fun h => h.elim (fun ⟨_, h⟩ => no_stop (ho q0 h0) h) (hout q0 h0)
    exact W.half_live (List.getElem?_eq_getElem hlt) (h1 _ _ (hSt.log.lt hle0) (List.getElem?_eq_getElem hlt))
  have hjC := hwent.le
  rcases Nat.lt_or_ge (n t) j1 with hlt | hle1
  · refine .inl ⟨fun i r h6 h7 h8 => ⟨(h3 i h6 (by omega) r h8).shape.1, fun _ => h3 i h6 (by omega) r h8⟩, fun hst => ?_, fun i h _ => by omega⟩
    have hlt' : n t < (runs t).length := by have := (List.getElem?_eq_some_iff.1 h2).1; omega
    exact W.half_live (List.getElem?_eq_getElem hlt') (h3 _ (hSt.log.lt hle0) hlt _ (List.getElem?_eq_getElem hlt'))
  right
  -- what the others say
  have say {q : Fin 32} {i : Nat} {o' : Offer} {ins' : Offers} (hi : i ≤ n (th H.ru.world.set c (32 * w + q))) (hu : ownAt runs (th H.ru.world.set c (32 * w + q)) i 0 0 = some (.meet (.meet t.1 (t.2.val / 32) full m) o' ins')) :
      o' = o q ∧ ∃ j, Stood k d runs G n M Gx D c b σ I R A x H.Vs (th H.ru.world.set c (32 * w + q)) (.act (a q) (K q)) m j (es q) C ∧ ex q = [] := by
    have hq2 := q.isLt
    have hv : (th H.ru.world.set c (32 * w + q)).2.val / 32 = w := by rw [th_val _ (by omega)]; omega
    cases hS q q.isLt with
    | live _ hSt' hx =>
      obtain ⟨rfl, -⟩ := W.offered hSt'.cur.toCur (ho q q.isLt) (hout q q.isLt) hu (by rw [htw, hv]; rfl)
      exact ⟨rfl, _, hSt', hx⟩
    | gone _ _ hd _ _ =>
      obtain ⟨r1, hr1, hm1⟩ := Option.bind_eq_some_iff.1 hu
      obtain ⟨-, -, h6⟩ := W.meet_first hu
      simp only [Loc.meet.injEq] at h6
      have := hd.met i r1 hi hr1 (meeting_isMeet hm1)
      omega
  have hmt : ∀ q : Fin 32, mate W.set t q = th H.ru.world.set c (32 * w + q) := fun q => mate_th W.set hw h0 q
  have hq0 : (a q0).meets = 1 := by have := ho q0 h0; cases h : a q0 <;> rw [h] at this <;> simp [Act.offer] at this <;> rfl
  cases hwent with
  | out h => exact (hout q0 h0 h).elim
  | @did ans hd hcu =>
    obtain ⟨ins, hm⟩ := hd.is_meet (ho q0 h0)
    refine ⟨j1, r0, ⟨h1, hjC⟩, h2, h4, meeting_isMeet hm, h5, h3, ?_⟩
    rcases Nat.eq_or_lt_of_le hle1 with h6 | h6
    · exact .inl ⟨h6, .inl ⟨ans, hd⟩⟩
    right
    obtain ⟨-, -, -, -, -, v', hv'⟩ := hd.meeting hm
    rw [W.set.peers] at hv'
    have own1 : ownAt runs t j1 0 0 = some (.meet (.meet t.1 (t.2.val / 32) full m) (o q0) ins) := by rw [← Warp.env_meet]; simpa [ownAt, h2] using hm
    have hh := W.hears h6 own1 ⟨v', by rw [← Warp.env_meet]; simpa [ownAt, h2] using hv'⟩
    refine ⟨h6, fun q hq => ?_, ans, hd, by rw [hq0] at hcu; exact hcu.mono (by omega), fun o' ins' hm' q => ?_⟩
    · obtain ⟨i, hi, o', ins', -, hu⟩ := hh ⟨q, hq⟩
      rw [hmt] at hi hu
      exact (say hi hu).2
    · rw [hm] at hm'; cases hm'
      obtain ⟨i, hi, o', ins', h7, hu⟩ := hh q
      rw [hmt] at hi hu
      rw [h7, (say hi hu).1]
  | bad hb _ _ =>
    obtain ⟨o1, ins, ho1, hm⟩ := hb.is_meet
    obtain rfl : o1 = o q0 := Option.some.inj (ho1.symm.trans (ho q0 h0))
    refine ⟨j1, r0, ⟨h1, hjC⟩, h2, h4, meeting_isMeet hm, h5, h3, ?_⟩
    rcases Nat.eq_or_lt_of_le hle1 with h6 | h6
    · exact .inl ⟨h6, .inr hb⟩
    exfalso
    have own1 : ownAt runs t j1 0 0 = some (.meet (.meet t.1 (t.2.val / 32) full m) (o q0) ins) := by rw [← Warp.env_meet]; simpa [ownAt, h2] using hm
    have ends : ∀ t, n t = (runs t).length := by
      by_contra hn
      have hst : Stall runs n := by push Not at hn; exact hn
      exact absurd (W.mode hst h6 h2) (by rw [hb.fails]; decide)
    have hall : ∀ (q : Fin 32) o', ins q = some o' → o' = o q := fun q o' hq => by
      obtain ⟨u, i, k', j', ins', hu, hlane⟩ := (W.met t j1 0 0 _ _ _ own1 q o').1 hq
      obtain ⟨rfl, rfl, h7⟩ := W.meet_first hu
      simp only [Loc.meet.injEq] at h7
      have hu' : u = th H.ru.world.set c (32 * w + q) := by rw [← hmt, ← hlane]; exact mate_eq W.set (Fin.ext h7.1.symm) h7.2.1.symm
      subst hu'
      obtain ⟨r1, hr1, -⟩ := Option.bind_eq_some_iff.1 hu
      exact (say (by rw [ends]; exact (List.getElem?_eq_some_iff.1 hr1).1.le) hu).1
    obtain ⟨-, -, -, -, hbad⟩ := hb.meeting hm
    have allT {p : Offer → Bool} (hp : ∀ q : Fin 32, p (o q) = true) : ins.all p = true := by
      refine List.all_eq_true.2 fun q _ => ?_
      cases h : ins q with
      | none => rfl
      | some o' => rw [hall q o' h]; exact hp q
    rcases hbad with h | ⟨h, s', h'⟩ | ⟨⟨s', g, f, h, h'⟩, v', hv'⟩
    · rw [allT fun q => by rw [hs q q.isLt, hs q0 h0]; simp] at h; cases h
    · rw [allT fun q => by rw [hg s' h' q q.isLt]; rfl] at h; cases h
    · rw [W.set.peers] at hv'
      have hh := W.hears h6 own1 ⟨v', by rw [← Warp.env_meet]; simpa [ownAt, h2] using hv'⟩
      refine hf _ _ _ h ?_
      have : ins = fun q : Fin 32 => some (o q) := by
        funext q; obtain ⟨_, _, o', _, h7, _⟩ := hh q; rw [h7, hall q o' h7]
      rw [← this]; exact h'

omit H in
theorem Thought.trans {V V' V'' : Fp → Nat} {ex ex' : Nat → List Eff} {qs : List Nat} (h : Thought V ex qs V') (h' : Thought V' ex' qs V'') : Thought V (fun q => ex q ++ ex' q) qs V'' := by
  obtain ⟨-, W, h1, h2⟩ := h
  obtain ⟨h0, W', h1', h2'⟩ := h'
  refine ⟨h0, W ++ W', h1.append h1', fun fp => ?_⟩
  simp only [ticksAt_append]
  exact ((h2 fp).append (h2' fp)).trans (List.flatMap_append_perm _ _ _)

/-- A lane that will not be told an answer has stopped. -/
theorem Hyp.stops {t : Thread k} (hc : t.1 = c) {T : Tree} {m j : Nat} {es : List Eff} {C : Nat} (hSt : Stood k d runs G n M Gx D c b σ I R A x H.Vs t T m j es C) (hk : Few runs n t C) {j1 : Nat} (hq : ∀ i r, j ≤ i → i < n t → (runs t)[i]? = some r → Quiet r) (hh : ∀ r, j ≤ n t → (runs t)[n t]? = some r → isMeet r = true → mc (runs t) (n t) = m)
    (ho : ∀ r, (runs t)[n t]? = some r → r.isBar = false ∧ isArr r = false) (hs : ¬Stall runs n) (T' : Tree) :
    H.LaneAt t T' (m + 1) es [] C := by
  refine .gone (by simp) hSt.log ⟨hq, fun i r hi hr hm => ?_, fun r hr _ _ => ho r hr⟩ hs hk
  rcases Nat.lt_or_ge i j with h | h
  · have := count_lt (p := isMeet) hr hm h
    have := hSt.cur.mc
    change mc _ _ < mc _ _ at *; omega
  · rcases Nat.lt_or_eq_of_le hi with h1 | rfl
    · have := (hq i r h h1 hr).shape.1; rw [hm] at this; cases this
    · rw [hh r h hr hm]; omega

/-- The records that a warp of `N` nodes may issue. -/
def cost : Nat → Nat | 0 => 0 | N + 1 => (N + 1) * (Qb + 1) + cost N

/-- **A warp's run in a phase.** -/
theorem Hyp.warp (hw : w < 32) {e' : Nat → Env Reg Loc} (heq : ∀ q < 1024, e' q = env k d (th H.ru.world.set c q)) {rd' : Nat → Loc → Prop} (hrd : ∀ q < 1024, ∀ l, IsB l → rd' q l → Rd k d runs G n Gx D c b σ R A x (th H.ru.world.set c q) l)
    {bd : Fp → Nat → Prop} {cp : Nat → Tree → Tree} (hcp : ∀ q < 1024, Bend (env k d (th H.ru.world.set c q)) bd (cp q)) (hbd : ∀ q < 1024, H.Tame bd (th H.ru.world.set c q)) {Q : (Nat → List Eff) → (Nat → Tree) → Prop} {N : Nat} {es : Nat → List Eff} {Tr : Nat → Tree} (hW : Ww e' M rd' w Q N es Tr) : ∀ {m C : Nat} {V : Fp → Nat} {ex : Nat → List Eff}, (∀ fp, V fp < 2 ^ 32) →
    (∀ q < 32, H.LaneC (cp (32 * w + q)) (th H.ru.world.set c (32 * w + q)) (Tr (32 * w + q)) m (es (32 * w + q)) (ex (32 * w + q)) C) →
      ∃ es' Tr' ex' m' V', Q es' Tr' ∧ (∀ q < 32, (Tr' (32 * w + q)).halts ∧ H.LaneC (cp (32 * w + q)) (th H.ru.world.set c (32 * w + q)) (Tr' (32 * w + q)) m' (es' (32 * w + q)) (ex (32 * w + q) ++ ex' (32 * w + q)) (C + cost N)) ∧
        Thought V ex' ((List.range 32).map (32 * w + ·)) V' := by
  have W := H.ru.world
  induction hW with
  | @stop N es Tr hQ hr =>
    intro m C V ex hV hS
    exact ⟨es, Tr, fun _ => [], m, V, hQ, fun q hq => ⟨hr q hq, by simpa using (hS q hq).mono (Nat.le_add_right _ _)⟩, hV, [], .nil, by simp [ticksAt]⟩
  | @run N es Tr P hL _ ih =>
    intro m C V ex hV hS
    obtain ⟨es1, ex1, Tr1, V1, h1, h2⟩ := H.lanes_on hw heq hrd hcp hbd hL hS 32 le_rfl hV
    obtain ⟨es2, Tr2, ex2, m2, V2, h3, h4, h5⟩ := ih es1 Tr1 (fun q hq => (h1 q hq).1) (m := m) (ex := fun q => ex q ++ ex1 q) h2.1 fun q hq => (h1 q hq).2.2
    exact ⟨es2, Tr2, fun q => ex1 q ++ ex2 q, m2, V2, h3, fun q hq => ⟨(h4 q hq).1, by simpa only [List.append_assoc] using (h4 q hq).2.mono (by rw [cost, Nat.succ_mul]; omega)⟩, h2.trans h5⟩
  | @coll N es Tr s arg f K y hT hy _ ih =>
    intro m C V ex hV hS
    -- the lanes' own trees there
    have own (q : Nat) : ∃ K1 : List Nat → Tree, q < 32 → H.LaneAt (th H.ru.world.set c (32 * w + q)) (.act (.coll s (arg (32 * w + q)) (f q)) K1) m (es (32 * w + q)) (ex (32 * w + q)) C ∧ (K (32 * w + q) [y (32 * w + q)] = cp (32 * w + q) (K1 [y (32 * w + q)]) ∨
        ∃ j es0, es (32 * w + q) = es0 ++ ex (32 * w + q) ∧ Log d runs G n M (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x (th H.ru.world.set c (32 * w + q))) (th H.ru.world.set c (32 * w + q)) (I (th H.ru.world.set c (32 * w + q))) (2 * σ) j es0 ∧ Dead runs n b σ (th H.ru.world.set c (32 * w + q)) j m ∧ ¬Stall runs n ∧ Few runs n (th H.ru.world.set c (32 * w + q)) C) := by
      by_cases hq : q < 32
      · rcases hS q hq with ⟨hc1, hl⟩ | ⟨hall, hg⟩
        · rw [hT q hq] at hc1
          obtain ⟨K1, rfl, -, h2⟩ := (hcp (32 * w + q) (by omega)).inv hc1
          exact ⟨K1, fun _ => ⟨hl, .inl (h2 rfl _ nofun)⟩⟩
        · exact ⟨K (32 * w + q), fun _ => ⟨hall _, .inr hg⟩⟩
      · exact ⟨fun _ => .done, fun h => (hq h).elim⟩
    choose K0 hK0 using own
    let Ko : Nat → List Nat → Tree := fun u => K0 (u - 32 * w)
    have ek (q : Nat) : Ko (32 * w + q) = K0 q := by simp only [Ko, Nat.add_sub_cancel_left]
    have hS' : ∀ q < 32, H.LaneAt (th H.ru.world.set c (32 * w + q)) (.act (.coll s (arg (32 * w + q)) (f q)) (Ko (32 * w + q))) m (es (32 * w + q)) (ex (32 * w + q)) C := fun q hq => by rw [ek]; exact (hK0 q hq).1
    let Tr0 : Nat → Tree := fun q => Ko q [y q]
    let Tr1 : Nat → Tree := fun q => K q [y q]
    suffices hn : ∀ q < 32, H.LaneAt (th H.ru.world.set c (32 * w + q)) (Tr0 (32 * w + q)) (m + 1) (es (32 * w + q)) (ex (32 * w + q)) (C + (Qb + 1)) from by
      obtain ⟨es2, Tr2, ex2, m2, V2, h3, h4, h5⟩ := ih Tr1 (fun q hq => rfl) hV (m := m + 1) (ex := ex) fun q hq => by
        rcases (hK0 q hq).2 with h | ⟨j, es0, h, hl, hd, hs, hk⟩
        · exact .on (T := Tr0 (32 * w + q)) (by simp only [Tr1, Tr0, ek]; exact h) (hn q hq)
        · exact .gone h hl (hd.mono (by omega)) hs (hk.mono (by omega))
      exact ⟨es2, Tr2, ex2, m2, V2, h3, fun q hq => ⟨(h4 q hq).1, (h4 q hq).2.mono (by rw [cost, Nat.succ_mul]; omega)⟩, h5⟩
    intro q0 h0
    cases hS' q0 h0 with
    | gone h hl hd hs hk => exact .gone h hl (hd.mono (by omega)) hs (hk.mono (by omega))
    | @live j hb hSt hx =>
      have hoff : (fun q : Fin 32 => some (⟨s, arg (32 * w + q)⟩ : Offer)) = offers s w arg := rfl
      have M {q1 : Nat} (h1 : q1 < 32) {j : Nat} (hb : Begin k d runs n M0 Inp X S c b σ I L0 m0 Ts (th H.ru.world.set c (32 * w + q1))) (hSt : Stood k d runs G n M Gx D c b σ I R A x H.Vs (th H.ru.world.set c (32 * w + q1)) (.act (.coll s (arg (32 * w + q1)) (f q1)) (Ko (32 * w + q1))) m j (es (32 * w + q1)) C) :=
        H.meets hw (a := fun q => .coll s (arg (32 * w + q)) (f q)) (K := fun q => Ko (32 * w + q)) (o := fun q => ⟨s, arg (32 * w + q)⟩) (s := s) (es := fun q => es (32 * w + q)) (ex := fun q => ex (32 * w + q)) hS' (fun _ _ => rfl) (fun _ _ => rfl)
          (fun q _ => by rintro (⟨⟨_, h⟩, -⟩ | ⟨⟨_, h⟩, -⟩) <;> cases h) h1 (fun s' g f' h => by cases h; rw [hoff, hy q1 h1]; simp) (fun s' h => by cases h) hb.le hSt
      rcases M h0 hb hSt with ⟨h, hs, hk⟩ | ⟨j1, r0, ⟨h1, hjC⟩, h2, h6, h7, h8, h9, ⟨rfl, hw0⟩ | ⟨h10, hall, ans, hd, hcu, hins⟩⟩
      · rw [hx]; exact Hyp.LaneAt.mono (by omega) <| H.stops rfl hSt hk (j1 := 0) (fun i r h1 h2 h3 => (h i r h1 h2.le h3).2 h2) (fun r h1 h2 h3 => by rw [(h _ r h1 le_rfl h2).1] at h3; cases h3) (fun r hr => W.no_sync hr (h _ r (hSt.log.lt hb.le) le_rfl hr).1) hs _
      · -- where a stall is looked at, all lanes have come, and it does not wait
        have hs : ¬Stall runs n := fun hst => by
          have hmt := fun q : Fin 32 => mate_th (c := c) W.set hw h0 q
          have hv := th_val W.set (c := c) (q := 32 * w + q0) (by omega)
          have came : ∀ q : Fin 32, ∃ e i v', G.ev e = .own (mate W.set (th H.ru.world.set c (32 * w + q0)) q) (mate W.set (th H.ru.world.set c (32 * w + q0)) q, i) 0 (.acc ⟨[.meet (th H.ru.world.set c (32 * w + q0)).1 ((th H.ru.world.set c (32 * w + q0)).2.val / 32) full m], .rmw .weak .rendezvousArrive none v'⟩) := fun q => by
            cases hS' q q.isLt with
            | gone _ _ _ hs _ => exact (hs hst).elim
            | @live j' hb' hSt' _ =>
              have hv' := th_val W.set (c := c) (q := 32 * w + q) (by have := q.isLt; omega)
              have fin {i r} (hi : i ≤ n (th H.ru.world.set c (32 * w + q))) (hr : (runs (th H.ru.world.set c (32 * w + q)))[i]? = some r) (hw1 : (∃ ans, Did (env k d (th H.ru.world.set c (32 * w + q))) m (2 * σ) (.coll s (arg (32 * w + q)) (f q)) ans r) ∨ Bad (env k d (th H.ru.world.set c (32 * w + q))) m (.coll s (arg (32 * w + q)) (f q)) r) :
                  ∃ e i v', G.ev e = .own (mate W.set (th H.ru.world.set c (32 * w + q0)) q) (mate W.set (th H.ru.world.set c (32 * w + q0)) q, i) 0 (.acc ⟨[.meet (th H.ru.world.set c (32 * w + q0)).1 ((th H.ru.world.set c (32 * w + q0)).2.val / 32) full m], .rmw .weak .rendezvousArrive none v'⟩) := by
                obtain ⟨e, v', he⟩ := W.came hst hi hr (hw1.imp_left fun ⟨ans, hd⟩ => ⟨ans, hd, rfl⟩)
                refine ⟨e, i, v', ?_⟩
                rw [hmt, hv, he, hv', show (32 * w + q.val) / 32 = (32 * w + q0) / 32 by have := q.isLt; omega]; rfl
              rcases M q.isLt hb' hSt' with ⟨-, hs, -⟩ | ⟨j2, r2, ⟨k1, -⟩, k2, k6, k7, k8, k9, ⟨rfl, hw1⟩ | ⟨k10, -, ans, hd, -, -⟩⟩
              · exact (hs hst).elim
              · exact fin le_rfl k2 hw1
              · exact fin k10.le k2 (.inl ⟨ans, hd⟩)
          rcases W.past_meet h2 (hw0.imp_left fun ⟨ans, hd⟩ => ⟨ans, hd, rfl⟩) came with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
          · cases h
          · cases h
        rw [hx]; exact Hyp.LaneAt.mono (by omega) <| H.stops rfl hSt (fun i h _ => by omega) (j1 := 0) (fun i r h1 h2 h3 => h9 i h1 h2 r h3) (fun r _ _ _ => h6) (fun r hr => by
            obtain rfl := Option.some.inj (hr.symm.trans h2)
            rcases hw0 with ⟨ans, hd⟩ | hbd
            · obtain ⟨-, g2, -, g4⟩ := hd.shape (words W.set _)
              exact ⟨Bool.eq_false_iff.2 (fun h' => by obtain ⟨s, h⟩ := g4.1 h'; cases h), Bool.eq_false_iff.2 (fun h' => by obtain ⟨s, h⟩ := g2.1 h'; cases h)⟩
            · exact ⟨hbd.shape.2.2.2, hbd.shape.2.1⟩) hs _
      · obtain ⟨ins, hm⟩ := hd.is_meet rfl
        have hi := hins _ ins hm
        have hans : ans = [y (32 * w + q0)] := by
          have hd0 := hd
          cases hd with
          | @coll _ _ _ mt z hsite hz =>
            simp [meetRec] at hm
            have : mt.1 = offers s w arg := by rw [hm]; funext q; exact hi q
            rw [this, hy q0 h0] at hz; cases hz; rfl
        subst hans
        obtain ⟨L, hv⟩ := hSt.vis
        obtain ⟨L2, hl, -⟩ := (hv.stand H.ru.told hb.stand).1.stay.next nofun
        refine .live hb (j := j1 + 1) ⟨hcu, ?_, hSt.pol.mono (by omega), L2, hv.step h1 h10 h2 h6 hd hcu.toCur hl h9⟩ hx
        have hlog := hSt.log.skips h1 h10.le (List.getElem?_eq_some_iff.1 h2).1.le h9
        simpa using hlog.act h10 h2 (by rw [h6]; exact hd) h8 rfl .coll trivial (by simp)
end
end Lachesis.TopK
