import Kernels.FA4Causal.HangGate
import Kernels.FA4Causal.Alloc

/-! # The kernel does not hang -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call}

namespace Hang
variable {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (A : Hang k d q runs G D P Q ts F' z) {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) (hH : H.Admitted)
  {t : Thread k} {i j c : Nat} {x : Item} {b : E}
include A hp hH

/-- **All of Tensor Memory is free when it is asked for.** -/
theorem room_goes {s n : Nat} {v : Val} (h : Halt k q runs G D P ts F' t x i 2 ⟨[.alloc t.1 1], .rmw .weak (.alloc n 16) (some (.wait (.room 16))) v⟩ b) {rc : Rec} (hs : Seen k q runs P ts F' t i x rc) (hx : x.act = .alloc s) (h0 : ln t = 0) : G.AnswersLast H b := by
  have W := A.play hp hH
  have hr : Rarely (wld runs t) (wp t) (ln t) x.toEntry := (rarely (W.wp_lt t)).all _ (W.ent h.came)
  unfold Rarely at hr; rw [hx] at hr
  have same {u : Thread k} (hw : wp u = 12) (h0' : ln u = 0) (hc : u.1.val = t.1) : u = t := thr_ext hc (hw.trans hr.1.symm) (h0'.trans h0.symm)
  have first {w : {e // D e}} (hw : H.Writes w) (hwl : H.In w (.alloc t.1 1)) : H.IsInit w := by
    by_contra hi
    cases W.alo_at hi hwl (.inr hw) with
    | @grant u x' i' s' b' v' D' hx' h0' hc' =>
      have h1 := (W.alo_place D').1 _ hx'
      obtain rfl := same h1.1 h0' hc'
      obtain ⟨⟨r', hs'⟩, hev⟩ := D'
      obtain ⟨rfl, rfl⟩ := W.one hs'.came h.came (h1.2.trans hr.2.symm)
      -- it is the wait itself
      obtain ⟨y, hy⟩ : ∃ y, rc.own[2]? = some [y] := by
        have hd := hs.is
        unfold Is at hd; rw [hx] at hd
        cases hd with
        | allocLane hl => exact (hl h0).elim
        | allocLead hl hb => exact ⟨_, rfl⟩
      exact h.waits.1 (A.only_ hs.rec_ hy ((ev_iff hp w).1 hev) h.ev ▸ w.2)
    | relinq D' hx' h0' hc' =>
      have h1 := (W.alo_place D').2.1 _ hx'
      obtain rfl := same h1.1 h0' hc'
      exact A.not_past hp hH h (lt_place hr.2 h1.2 (by omega)) D'.seen.choose_spec.came D'.ev
    | free D' hx' h0' hc' =>
      have h1 := (W.alo_place D').2.2 _ hx'
      obtain rfl := same h1.1 h0' hc'
      exact A.not_past hp hH h (lt_place hr.2 h1.2 (by omega)) D'.seen.choose_spec.came D'.ev
  have at_ {l : Loc} (hl : G.In b l) : l = .alloc t.1 1 := by simpa [Exec.In, Exec.fp, h.ev, Ev.fp] using hl
  obtain ⟨e0, he0⟩ := A.he.initial (.alloc t.1 1)
  obtain ⟨hf, -, hw0, hi0, -, -⟩ := hp.agree ⟨e0, A.hh.1 _ ⟨_, _, he0⟩⟩
  refine ⟨.tmem [.init], rfl, ⟨_, .alloc t.1 1, by simp [Exec.In, Exec.fp, h.ev, Ev.fp], hw0.2 (by simp [Exec.Writes, he0]), by rw [Exec.In, hf]; simp [Exec.fp, he0], fun w' hw' hl' hco => ?_⟩, fun w l hl hw hwl _ => ?_, by simp [Exec.acc?, h.ev, Op.mapR, Op.withVal, Op.answers]; decide⟩
  · obtain ⟨l1, v1, h1⟩ := first hw' hl'
    obtain ⟨l2, v2, h2⟩ := hi0.2 ⟨_, _, he0⟩
    obtain rfl : .alloc t.1 1 = l1 := by simpa [Exec.In, Exec.fp, h1] using hl'
    obtain rfl : .alloc t.1 1 = l2 := by have := hf; simp only [Exec.fp, h2, he0] at this; simpa using this.symm
    rw [W.he.init_unique h2 h1] at hco; exact W.ha.wf.co_irrefl _ hco
  · obtain rfl := at_ hl
    rw [W.init_val (first hw hwl) hwl]; rfl

variable (hb : G.WaitsAt D b) (hmin : ∀ b', G.WaitsAt D b' → rk k q runs P ts F' G b ≤ rk k q runs P ts F' G b')
include hb hmin

/-- **The first wait of a run that stops for good is not blocked.** -/
theorem goes : ¬G.Blocked D H b := by
  obtain ⟨t, x, i, j, acc, h⟩ := A.halt hp hH hb
  rcases h.what with ⟨r, m, hs, hm, ha⟩ | ⟨hsite, -, s, v, rfl⟩
  · have hbl := h.blocks
    generalize hx : x.act = a at ha
    generalize ha9 : acc = a9 at ha
    cases ha with
    | meetW hsite =>
      subst ha9
      rw [← hx] at hsite
      obtain ⟨-, -, -, rfl | ⟨rfl, -, p, h4⟩⟩ := hs.is.waits hm
      · exact (A.meet_goes hp hH hb hmin h hsite).not_blocked
      · exact (A.last_goes hp hH hb hmin h h4).not_blocked
    | @barW s bz n u v =>
      subst ha9
      have hd := hs.is
      unfold Is at hd; rw [hx] at hd
      obtain ⟨w, hw, hph⟩ : ∃ w : Val, r.own[2]? = some [.acc ⟨[.bar t.1 bz], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 (if n = 0 then 512 else n) 1) none w⟩] ∧ w.phase = u.phase := by
        cases hd
        refine ⟨_, rfl, ?_⟩
        rcases m with _ | m <;> simp [met] at hm
        exact hm.1
      rw [← hph] at h
      by_cases hz : bz = 0 ∨ bz = 2
      · exact (A.gate_goes hp hH hz hb hmin h hs hx hw).not_blocked
      · exact (A.bar_goes hp hH hb hmin h hs hx (fun e => hz (.inl e)) (fun e => hz (.inr e)) (by rw [hw]; rfl)).not_blocked
    | wait => subst ha9; exact (A.wait_goes hp hH hb hmin h hs hx).not_blocked
    | room h0 => subst ha9; exact (A.room_goes hp hH h hs hx h0).not_blocked
    | _ => subst ha9; cases hbl
  · exact (A.meet_goes hp hH hb hmin h hsite).not_blocked
end Hang

/-- **The kernel does not hang.** -/
theorem no_hang (h : Setup k d q) : ¬(k.prog d).Hangs := by
  classical
  rintro ⟨runs, hsched, E, G, D, _, he, hh, calm, hend⟩
  replace hh := hh.whole
  have hr := Prog.Runs.of_post hsched hend
  choose z hz hzend using hend
  have key (t : Thread k) : ∃ p post ts F', Lane k d q runs runs t p post ts F' (z t) := by
    by_cases hne : runs t = []
    · have hr := hz t
      rw [hne] at hr
      have h' : z t = (env k d t).start := hr
      exact ⟨[], [], [], plan q runs t, ⟨by rw [hne]; rfl, ⟨⟨rfl, rfl⟩, by simp⟩, .live (by rw [h']; exact progress_at h t), hz t, [], by simp, .inl rfl⟩⟩
    · obtain ⟨p, post, ts, F', h1, -, h2, h3⟩ := follow (follows (t := t) h (world_lawful h hr.2.2 t hne)) (hz t)
      exact ⟨p, post, ts, F', h1, h2, h3, hz t, [], by simp, .inl rfl⟩
  choose P Q ts F' L using key
  have A : Hang k d q runs G D P Q ts F' z := by
    refine ⟨h, hr, he, hh, calm, L, fun t u hu hne hall => ((hzend t (hh.done_if_no_wait fun b hb hbt => ?_))).resolve_right ?_⟩
    · obtain ⟨t', r', k', y, hy⟩ := hb.thread
      have : t' = t := by simpa [Exec.thOf, hy] using hbt
      subst this
      exact hb.1 (hall _ _ _ _ hy)
    · rintro ⟨e, t', q', r, -, hev, hans⟩
      obtain ⟨i, j, r1, rfl, h1, h2⟩ := he.upTo.own_at hev
      exact hne ((hr.2.2.2.2 t' i _ ⟨r, j, by simp only [ownAt, h1, Option.bind_some]; exact h2, hans⟩).2 u (by change (k.prog d).clu ((k.prog d).cta u) = (k.prog d).clu ((k.prog d).cta t); exact congrArg (fun c : Fin k.nctas => (k.prog d).clu ((k.prog d).cta (c, t.2))) hu))
  obtain ⟨-, -, -, ⟨e0, he0, hne0⟩, H, hperf, hHadm, hwait⟩ := id hh
  obtain ⟨b0, hb0, -⟩ := hh.held e0 he0 hne0
  have hex : ∃ m b, G.WaitsAt D b ∧ rk k q runs P ts F' G b = m := ⟨_, b0, hb0, rfl⟩
  obtain ⟨b, hb, hm⟩ := Nat.find_spec hex
  exact A.goes hperf hHadm hb (fun b' hb' => hm ▸ Nat.find_min' hex ⟨b', hb', rfl⟩) (hwait b hb trivial)
end Lachesis.FA4Causal
