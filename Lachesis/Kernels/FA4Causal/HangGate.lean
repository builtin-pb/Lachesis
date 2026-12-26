import Kernels.FA4Causal.HangWait
import Kernels.FA4Causal.CellsGate

/-! # The barriers of the block's first and last lines let the first of their waits go -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call}

/-- How many threads a barrier of the block counts, in the text and in all, and the places of its two rounds. -/
def gateText (bz : BarId) : Nat := if bz = 0 then 0 else 416
def gateAll (bz : BarId) : Nat := if bz = 0 then 512 else 416
def gateFst (bz : BarId) : Place := if bz = 0 then (0, 20, 1) else (0, 30, 1)
def gateSnd (T : Nat) (bz : BarId) : Place := if bz = 0 then (0, 22, 1) else (T + 1, 0, 1)

/-- Where a thread is at such a barrier. -/
def Gated (W : World) (w : Nat) (x : Entry) : Prop := match x.act with
  | .bar _ b n ws => (b = 0 ∨ b = 2) → n = gateText b ∧ (x.place = gateFst b ∧ ws = true ∨ x.place = gateSnd W.T b ∧ (ws = true → b = 2 → w = 12))
  | _ => True

section
variable {c w l : Nat} {W : World}
theorem bar_none {z : Nat} (h : z < 8) : ¬(bar_ z = 0 ∨ bar_ z = 2) := fun h' => h'.elim (bar_ne h).1 (bar_ne h).2
theorem plt_ne {x y : Entry} (h : x.lt y) (e : x.place = y.place) : False := by rw [Entry.lt_place, e] at h; unfold Place.lt at h; omega
theorem thread_num (t : Thread k) : 32 * wp t + ln t = t.2.val := by change 32 * (t.2.val / 32) + t.2.val % 32 = _; omega

set_option maxHeartbeats 1000000 in
theorem gated (hw : w < 16) : Each (Gated W w) (prog k q c W w l) := by
  refine each_prog hw ?_ ?_ ?_ ?_ ?_ ?_
  · unfold start; each
    all_goals first | trivial | exact fun _ => ⟨rfl, .inl ⟨rfl, rfl⟩⟩ | exact fun _ => ⟨rfl, .inr ⟨rfl, fun _ h => (by cases h)⟩⟩
  · intro h; unfold start0; each
    all_goals first | trivial | exact fun _ => ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · intro h h'; unfold start8; each
    all_goals first | trivial | exact fun _ => ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · intro h; unfold start12; each
    all_goals first | trivial | exact fun _ => ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · intro t _ m; unfold step
    split_ifs with h1 h2 h3 h4 h5
    · unfold step0 part0 soft answer; each
      all_goals first | trivial | exact fun h => absurd h (bar_none (by omega)) | exact absurd ‹bar_ _ = 0 ∨ bar_ _ = 2› (bar_none (by omega))
    · unfold step8 part8 scale_ again layOut answer; each
      all_goals first | trivial | exact fun h => absurd h (bar_none (by omega)) | exact absurd ‹bar_ _ = 0 ∨ bar_ _ = 2› (bar_none (by omega))
    · unfold step12 part12 weigh eight six done_ answer; each
      all_goals trivial
    · unfold step13 answer; each
      all_goals trivial
    · unfold step14 part14 bring bringQ answer; each
      all_goals trivial
    · unfold step15 answer; each
      all_goals trivial
  · unfold fin; split_ifs with h1 h2 h3
    · unfold fin0; each
      all_goals first | trivial | exact fun _ => ⟨rfl, .inr ⟨rfl, nofun⟩⟩
    · unfold fin8; each
      all_goals first | trivial | exact fun _ => ⟨rfl, .inr ⟨rfl, nofun⟩⟩
    · unfold fin12; each
      all_goals first | trivial | exact fun _ => ⟨rfl, .inr ⟨rfl, fun _ _ => h3⟩⟩
    · unfold fin14; each
      all_goals trivial
    · exact .nil

theorem gate_fst {bz : BarId} (hb : bz = 0 ∨ bz = 2) (hw : 32 * w + l < gateAll bz) : ∃ en ∈ prog k q c W w l, en.place = gateFst bz ∧ ∃ s, en.act = .bar s bz (gateText bz) true := by
  rcases hb with rfl | rfl
  · exact ⟨⟨0, 20, 1, .bar 154 0 0 true⟩, in_before (List.mem_append_left _ (by unfold start; mm)), rfl, _, rfl⟩
  · obtain ⟨p, h⟩ := bar2_in (k := k) (q := q) (c := c) (Wo := W) (w := w) (l := l) (by have : gateAll 2 = 416 := rfl; omega)
    exact ⟨_, h, rfl, _, rfl⟩
theorem gate_snd {bz : BarId} (hb : bz = 0 ∨ bz = 2) (hw : 32 * w + l < gateAll bz) : ∃ en ∈ prog k q c W w l, en.place = gateSnd W.T bz ∧ ∃ s ws, en.act = .bar s bz (gateText bz) ws := by
  rcases hb with rfl | rfl
  · exact ⟨⟨0, 22, 1, .bar 174 0 0 true⟩, in_before (List.mem_append_left _ (by unfold start; mm)), rfl, _, _, rfl⟩
  · have h9 : gateAll 2 = 416 := rfl
    rcases show w < 8 ∨ (8 ≤ w ∧ w < 12) ∨ w = 12 by omega with h | h | rfl
    · exact ⟨⟨W.T + 1, 0, 1, .bar 4426 2 416 false⟩, in_fin (by unfold fin; rw [ite_eq_left h]; exact .tail _ (.head _)), rfl, _, _, rfl⟩
    · exact ⟨⟨W.T + 1, 0, 1, .bar 5837 2 416 false⟩, in_fin (by unfold fin; rw [ite_eq_right (by omega), ite_eq_left h.2]; exact .tail _ (.head _)), rfl, _, _, rfl⟩
    · exact ⟨_, bar2_end, rfl, _, _, rfl⟩
theorem tau_snd (hw : w ≤ 12) : tau k q c W w (gateSnd W.T 2) ≤ tau k q c W 12 (gateSnd W.T 2) := by
  rw [show gateSnd W.T 2 = (W.T + 1, 0, 1) from rfl]
  unfold tau
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  generalize W.K k q c W.T = K
  have h : slotOf 12 1 = 101 := rfl
  have h' : slotOf w 1 ≤ 301 := by unfold slotOf; split_ifs <;> omega
  rcases Nat.lt_or_ge w 12 with h1 | h1
  · rw [ite_eq_right (by omega), ite_eq_right (show ¬(w = 12 ∧ True) by omega), ite_eq_right (by omega), ite_eq_left (by simp)]; omega
  · obtain rfl : w = 12 := by omega
    exact le_rfl
theorem fst_snd {T : Nat} (bz : BarId) : (gateFst bz).lt (gateSnd T bz) := by unfold gateFst gateSnd; split <;> simp [Place.lt]
end

namespace Hang
variable {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (A : Hang k d q runs G D P Q ts F' z) {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) (hH : H.Admitted)
  {t u : Thread k} {i i' j j' m n c p : Nat} {x x' : Item} {en : Entry} {b e : E} {v : Ev Loc} {acc : Access Loc Empty .thread} {bz : BarId} {r : Rec}
include A hp hH

/-- A record before one that is known, at a barrier, is an entry of it. -/
theorem at_before (hc : Came P ts F' t i x) (hi : i' < i) (hr : (runs t)[i']? = some r) (hA : AtBar t.1 bz r) : ∃ x' s n ws, Seen k q runs P ts F' t i' x' r ∧ x'.act = .bar s bz n ws := by
  have W := A.play hp hH
  have hP2 : (P t)[i']? = some r := by rw [(A.L t).eq, List.getElem?_append_left (by have := (W.came_split hc).1; omega)] at hr; exact hr
  rcases (A.L t).path.at hP2 with ⟨-, hq, -⟩ | ⟨x', -, h3, hd, -⟩
  · exact (hq.no_bar hA).elim
  have hs : Seen k q runs P ts F' t i' x' r := ⟨.inl h3, hr, hd⟩
  obtain ⟨st, h1, a, h2, h3⟩ := hA
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h1
  obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 h2
  have ha := hs.is.oacc (j := j) (j' := j') (by rw [hj]; exact hj')
  have nb {c' o n : Nat} (h : Loc.bar t.1 bz ∈ by_ c' o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h
  have nc {c' : Nat} (h : Loc.bar t.1 bz ∈ cells c') : False := by obtain ⟨_, -, _, -, h⟩ := in_cells.1 h; cases h
  refine ⟨x', ?_⟩
  generalize hx : x'.act = act at ha
  have two {l1 l2 : Loc} (h : l1 ∈ [l2]) : l1 = l2 := List.mem_singleton.1 h
  cases ha
  case barA => cases two h3; exact ⟨_, _, _, hs, rfl⟩
  case barW => cases two h3; exact ⟨_, _, _, hs, rfl⟩
  case stl hg =>
    exfalso
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 h3
    obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte (hg.2 n _ hn); cases h
  case init | test | wait | arrive | told | handle | ld | st | stv | handleW => exact (nb h3).elim
  case grant | freeCells => exact (nc h3).elim
  all_goals cases two h3

omit A hp hH in
theorem at_bar {s n : Nat} {ws : Bool} (hs : Seen k q runs P ts F' t i x r) (h : x.act = .bar s bz n ws) : AtBar t.1 bz r := by
  have hd := hs.is
  unfold Is at hd; rw [h] at hd; cases hd
  exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (.head _)), _, .head _, .head _⟩

variable (hbz : bz = 0 ∨ bz = 2)
include hbz

theorem at_place (hc : Came P ts F' t i x) {s n : Nat} {ws : Bool} (hx : x.act = .bar s bz n ws) : n = gateText bz ∧ (x.place = gateFst bz ∧ ws = true ∨ x.place = gateSnd (wld runs t).T bz ∧ (ws = true → bz = 2 → wp t = 12)) := by
  have W := A.play hp hH
  have h := (gated (W.wp_lt t)).all _ (W.ent hc)
  unfold Gated at h; rw [hx] at h; exact h hbz

theorem pass_fst (hc : Came P ts F' t i x) (hx : x.place = gateFst bz) : pass t.1 bz (runs t) i = 0 := by
  classical
  have W := A.play hp hH
  by_contra h0
  unfold pass at h0
  obtain ⟨i', r, h1, h2, h3, -⟩ := cnt_last (Nat.pos_of_ne_zero h0)
  obtain ⟨x', s, n, ws, hs, ha⟩ := A.at_before hp hH hc h1 h2 (by simpa using h3)
  have h4 := (W.lt_iff hs.came hc).1 h1
  rcases (A.at_place hp hH hbz hs.came ha).2 with ⟨h5, -⟩ | ⟨h5, -⟩
  · exact plt_ne h4 (h5.trans hx.symm)
  · have h6 : (gateSnd (wld runs t).T bz).lt (gateFst bz) := by rw [← h5, ← hx]; exact h4
    have h7 := fst_snd (T := (wld runs t).T) bz
    unfold Place.lt at h6 h7; omega

theorem pass_snd (hn : t.2.val < gateAll bz) (hc : Came P ts F' t i x) (hx : x.place = gateSnd (wld runs t).T bz) : pass t.1 bz (runs t) i = 1 := by
  classical
  have W := A.play hp hH
  obtain ⟨en, hen, hpl, s, ha⟩ := gate_fst (k := k) (q := q) (c := t.1) (W := wld runs t) (w := wp t) (l := ln t) hbz (by rw [thread_num]; exact hn)
  obtain ⟨i1, m1, r1, h1, hs1⟩ := W.done_ hc hen (show en.place.lt x.place by rw [hpl, hx]; exact fst_snd bz)
  have hpos : 0 < cnt (fun r => decide (AtBar t.1 bz r)) (runs t) i := by
    have := cnt_lt (p := fun r => decide (AtBar t.1 bz r)) hs1.rec_ (by simpa using at_bar hs1 ha) h1
    omega
  obtain ⟨i', r, h2, h3, h4, h5⟩ := cnt_last hpos
  obtain ⟨x', s', n, ws, hs, ha'⟩ := A.at_before hp hH hc h2 h3 (by simpa using h4)
  have h6 := (W.lt_iff hs.came hc).1 h2
  have h7 : x'.place = gateFst bz := by
    rcases (A.at_place hp hH hbz hs.came ha').2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact (plt_ne h6 (h.trans hx.symm)).elim
  have h8 := A.pass_fst hp hH hbz hs.came h7
  unfold pass at h8 ⊢; omega

variable (hb : G.WaitsAt D b) (hmin : ∀ b', G.WaitsAt D b' → rk k q runs P ts F' G b ≤ rk k q runs P ts F' G b')
include hb hmin

/-- **A barrier of the block.** -/
theorem gate_goes {s n0 : Nat} {w w' : Val} (h : Halt k q runs G D P ts F' t x i 3 ⟨[.bar t.1 bz], .read (.strong .acquire .cta) (.wait (.past w.phase)) w'⟩ b) {rc : Rec} (hs : Seen k q runs P ts F' t i x rc) (hx : x.act = .bar s bz n0 true)
    (hw : rc.own[2]? = some [.acc ⟨[.bar t.1 bz], .rmw (.strong (.relaxed, .release) .cta) (.bar (n0, none) 0 (if n0 = 0 then 512 else n0) 1) none w⟩]) : G.AnswersLast H b := by
  have W := A.play hp hH
  obtain ⟨rfl, hpl⟩ := A.at_place hp hH hbz h.came hx
  have hN : (if gateText bz = 0 then 512 else gateText bz) = gateAll bz := by rcases hbz with rfl | rfl <;> rfl
  rw [hN] at hw
  have U : Uses H runs t.1 bz (gateText bz) (gateAll bz) := by
    rcases hbz with rfl | rfl
    · exact uses0 W.V W.L (W.clean 1 t.1) le_rfl
    · exact uses2 W.V W.L (W.clean 1 t.1) le_rfl
  -- its own arrival
  obtain ⟨a, ha⟩ := A.he.own_event (t := t) (i := i) (k := 2) (j := 0) (x := arrEv t.1 bz (gateText bz) (gateAll bz) w) (by simp only [ownAt, hs.rec_, Option.bind_some, hw]; rfl)
  have hda := A.done_before hb h.ev ha (.inr ⟨rfl, by decide⟩)
  have ha' := (ev_iff hp ⟨a, hda⟩).2 ha
  have hA := at_bar hs hx
  have hn := (U.uses t i rc rfl hs.rec_ ⟨_, _, _, ha', .inl ⟨_, rfl, _, .head _, by simp⟩⟩ hA).1
  have harr : (gatePlan H runs t.1 bz (gateText bz) (gateAll bz)).arr () (pass t.1 bz (runs t) i) t.2.val ⟨a, hda⟩ := ⟨t, i, 2, w, ⟨rfl, ⟨rc, hs.rec_, hA, hw⟩, rfl, ha'⟩, rfl, hn⟩
  obtain ⟨z0, hz⟩ := (W.V.gate_rules U).word () ⟨_, .inl ⟨_, _, harr⟩⟩
  have hrv : H.rv ⟨a, hda⟩ = w := by simp [Exec.rv, acc?, ha', arrEv, Op.rv?]
  refine Plan.Rules.bar_answer (fun _ => trivial) (W.V.gate_rules U) hH hz rfl (fun l => ?_) harr ⟨t, (t, i), 3, [.bar t.1 bz], .cta, w', by rw [hrv]; exact h.ev⟩ fun p hp' => ?_
  · rw [← hz.arr ⟨a, hda⟩ ⟨_, _, harr⟩ l]; simp [Exec.In, Exec.fp, h.ev, ha', arrEv, Ev.fp]
  -- every thread has come
  change p < gateAll bz at hp'
  have h512 : gateAll bz ≤ 512 := by unfold gateAll; split <;> omega
  obtain ⟨u, hc, hu⟩ : ∃ u : Thread k, u.1 = t.1 ∧ u.2.val = p := ⟨(t.1, ⟨p, by rw [A.set.nthreads]; omega⟩), rfl, rfl⟩
  have hu' : 32 * wp u + ln u < gateAll bz := by rw [thread_num, hu]; exact hp'
  have hr : rk k q runs P ts F' G b = 4 * tau k q t.1 (wld runs t) (wp t) x.place + 1 := A.rk_halt h
  have hwd : wld runs u = wld runs t := Play.wld_eq hc
  obtain ⟨en, hen, ⟨s', ws', hact⟩, htau, hpass⟩ : ∃ en ∈ prog k q u.1 (wld runs u) (wp u) (ln u), (∃ s ws, en.act = .bar s bz (gateText bz) ws) ∧ tau k q u.1 (wld runs u) (wp u) en.place ≤ tau k q t.1 (wld runs t) (wp t) x.place ∧
      ∀ i' m, Came P ts F' u i' ⟨en, m⟩ → pass u.1 bz (runs u) i' = pass t.1 bz (runs t) i := by
    rcases hpl with ⟨hpl, -⟩ | ⟨hpl, h12⟩
    · obtain ⟨en, h1, h2, s1, h3⟩ := gate_fst (k := k) (q := q) (c := u.1) (W := wld runs u) hbz hu'
      refine ⟨en, h1, ⟨_, _, h3⟩, ?_, fun i' m hc' => ?_⟩
      · rw [h2, hpl]; rcases hbz with rfl | rfl <;> exact le_rfl
      · rw [A.pass_fst hp hH hbz hc' h2, A.pass_fst hp hH hbz h.came hpl]
    · obtain ⟨en, h1, h2, s1, ws1, h3⟩ := gate_snd (k := k) (q := q) (c := u.1) (W := wld runs u) hbz hu'
      refine ⟨en, h1, ⟨_, _, h3⟩, ?_, fun i' m hc' => ?_⟩
      · rw [h2, hpl, hwd, hc]
        rcases hbz with rfl | rfl
        · exact le_rfl
        · have h12 := h12 rfl rfl
          have h13 : wp u ≤ 12 := by have : gateAll 2 = 416 := rfl; omega
          rw [h12]
          exact tau_snd h13
      · rw [A.pass_snd hp hH hbz (by rw [hu]; exact hp') hc' h2, A.pass_snd hp hH hbz hn h.came hpl]
  have fin {i' m : Nat} {r : Rec} (hs' : Seen k q runs P ts F' u i' ⟨en, m⟩ r) (hall : ∀ e v, G.ev e = .own u (u, i') 2 v → D e) : ∃ a, (gatePlan H runs t.1 bz (gateText bz) (gateAll bz)).arr () (pass t.1 bz (runs t) i) p a := by
    have hdd := hs'.is
    unfold Is at hdd; simp only at hdd; rw [hact] at hdd
    obtain ⟨w2, hv⟩ : ∃ w, r.own[2]? = some [arrEv u.1 bz (gateText bz) (gateAll bz) w] := by rw [← hN]; cases hdd; exact ⟨_, rfl⟩
    obtain ⟨e, he⟩ := A.he.own_event (t := u) (i := i') (k := 2) (j := 0) (x := arrEv u.1 bz (gateText bz) (gateAll bz) w2) (by simp only [ownAt, hs'.rec_, Option.bind_some, hv]; rfl)
    obtain ⟨f, he'⟩ : ∃ f : {e // D e}, H.ev f = _ := ⟨_, (ev_iff hp ⟨e, hall _ _ he⟩).2 he⟩
    clear he
    have h1 := hpass _ _ hs'.came
    have h2 := at_bar hs' hact
    rw [hc] at hv he' h1 h2
    exact ⟨_, u, i', 2, w2, ⟨congrArg Fin.val hc, ⟨r, hs'.rec_, h2, hv⟩, h1, he'⟩, hu, hp'⟩
  rcases A.reach hp hH hb hmin ⟨t, hc.symm, A.ne_nil h⟩ hen (by omega) with ⟨i', m, r, h1, h2⟩ | ⟨i', j', m, acc', b', h1, h2⟩
  · exact fin h1 fun e v he => h2 _ _ _ he
  · have h3 : 1 ≤ sub acc'.op := by omega
    rcases h1.what with ⟨r, m', hs', hm, ha⟩ | ⟨-, -, s, v, rfl⟩
    · refine fin hs' fun e v he => A.done_before h1.waits h1.ev he (.inr ⟨rfl, ?_⟩)
      have hbl := h1.blocks
      have ha' := ha
      simp only at ha'
      rw [hact] at ha'
      cases ha' <;> first | (cases hbl; done) | decide | skip
      obtain ⟨-, -, -, h4 | ⟨-, -, p1, h4⟩⟩ := hs'.is.waits hm
      · subst h4; simp [sub] at h3
      · simp only at h4; rw [hact] at h4; cases h4
    · simp [sub] at h3
end Hang
end Lachesis.FA4Causal
