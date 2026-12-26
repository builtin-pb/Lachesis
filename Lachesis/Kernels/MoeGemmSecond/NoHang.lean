import Kernels.MoeGemmSecond.Hand
import Proofs.Kit.Warp.Idle

/-! # The kernel does not hang -/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

namespace Hang
variable {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
  (A : Hang k d runs G D P Q ts F' z) {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) (hH : H.Admitted)
  {t u : Thread k} {i i' j j' m n c o : Nat} {x x' y : Entry} {b e : E} {v : Ev Loc} {acc : Access Loc Empty .thread}
  (hb : G.WaitsAt D b) (hmin : ∀ b', G.WaitsAt D b' → rk k d runs P ts F' G b ≤ rk k d runs P ts F' G b')
include A hp hH hb hmin

/-- **The wait for the other block's free.** -/
theorem peer_goes {q : Nat} {v : Val} (h : Halt k d runs G D P ts F' t x i j ⟨[pairAlloc t.1], .read .weak (.wait (.freed (1 - t.1.val % 2) 0 16)) v⟩ b) (hq : x.act = .dealloc q) : ¬G.Blocked D H b := by
  have W := A.play hp hH
  have hct := A.set.cta t
  obtain ⟨c, hcd⟩ : ∃ c, c = ld t.1 + (1 - t.1.val % 2) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ld t.1 := ⟨_, rfl⟩
  have hc : c < 148 := by unfold ld at hcd; omega
  have hcc : ld c = L := by unfold ld at *; omega
  have h3 := at_free (stands _ _ _ _ (A.came_mem h.came)) hq
  obtain ⟨u, hu1, hu2⟩ := W.thread c 0 hc (by decide)
  have hw : wp u = 0 := by change u.2.val / 32 = 0; omega
  have h0 : ln u = 0 := by change u.2.val % 32 = 0; omega
  have hmem : (⟨2, 2, 8, .dealloc 1533⟩ : Entry) ∈ plan u := by unfold plan prog main fin; rw [hw]; simp
  have hits : its k u.1 = its k t.1 := W.its_ld (by rw [hu1, hcc, hL])
  have htau : tau k u.1 (wp u) ⟨2, 2, 8, .dealloc 1533⟩ = tau k t.1 (wp t) x := by unfold tau; rw [h3.2.1, h3.2.2, hits]; rfl
  have hr : rk k d runs P ts F' G b = 8 * tau k t.1 (wp t) x + 1 := A.rk_halt h
  -- the other block's free is done
  obtain ⟨f, i1, v1, Df⟩ : ∃ (f : {e // D e}) (i : Nat) (v : Val), Do k d runs P ts H u ⟨2, 2, 8, .dealloc 1533⟩ i 2 (.acc ⟨[.alloc L 2], .rmw .weak (.dealloc (u.1.val % 2) 0 16) none v⟩) f := by
    have fin {i' : Nat} {r : Rec} (hs : Seen k d runs P ts u i' ⟨2, 2, 8, .dealloc 1533⟩ r) (hd : ∀ e v, G.ev e = .own u (u, i') 2 v → D e) : ∃ (f : {e // D e}) (i : Nat) (v : Val), Do k d runs P ts H u ⟨2, 2, 8, .dealloc 1533⟩ i 2 (.acc ⟨[.alloc L 2], .rmw .weak (.dealloc (u.1.val % 2) 0 16) none v⟩) f := by
      have hdd := hs.is
      unfold Is at hdd
      obtain ⟨w, hw'⟩ : ∃ w, (r.own[2]?).bind (·[0]?) = some (Ev.acc ⟨[pairAlloc u.1], .rmw .weak (.dealloc (u.1.val % 2) 0 16) none w⟩) := by
        cases hdd with | @dealloc _ _ v _ _ blk => exact ⟨v, by simp [met, h0]⟩
      obtain ⟨e, he⟩ := A.ev_of hs hw'
      have hl : pairAlloc u.1 = .alloc L 2 := by unfold pairAlloc; rw [hu1, hcc]
      rw [hl] at he
      exact ⟨⟨e, hd _ _ he⟩, i', w, ⟨_, hs⟩, (ev_iff hp _).2 he⟩
    rcases A.reach hp hH hb hmin hmem (by rw [htau]; omega) with ⟨i', r, h1, h2⟩ | ⟨i', j', acc', b', h1, h2⟩
    · exact fin h1 fun e v he => h2 _ _ _ he
    · have hs1 : 1 ≤ sub j' acc'.op := by rw [htau, hr] at h2; omega
      rcases h1.what with ⟨r, m, hs', hm, ha⟩ | ⟨-, -, s, v, rfl⟩
      · have hj3 : 2 < j' := by
          have hbl := h1.blocks
          generalize ha9 : acc' = a9 at ha
          cases ha with
          | peer hj =>
            subst ha9
            have hdd := hs'.is
            unfold Is at hdd
            clear hs'
            cases hdd with
            | @dealloc _ _ v _ _ blk => cases blk <;> rcases j' with _ | _ | _ | j' <;> rcases m with _ | _ | m <;> simp [met, h0] at hm <;> omega
          | _ => first | (subst ha9; cases hbl; done) | (subst ha9; simp [sub] at hs1; done)
        exact fin hs' fun e v he => A.done_before h1.waits h1.ev he (.inr ⟨rfl, hj3⟩)
      · simp [sub] at hs1
  have hlu : ld u.1 = L := by rw [hu1, hcc]
  have hf : Play.Alo k d runs P ts H L f := .free Df rfl h0 hlu
  have hfw : H.Writes f := by simp [Exec.Writes, acc?, Df.ev, Op.writes]
  have hfl : H.In f (.alloc L 2) := by simp [Exec.In, Exec.fp, Df.ev, Ev.fp]
  have hev := h.ev
  unfold pairAlloc at hev; rw [← hL] at hev
  refine A.alo_goes hp hH hev fun w hw hl hlast => ?_
  have side : u.1.val % 2 = 1 - t.1.val % 2 := by unfold ld at hcd; omega
  -- the last write is that free, or this block's after it
  have what : ∃ o, H.wv w = Play.left_ u.1 false o := by
    by_cases hne : w = f
    · subst hne; obtain ⟨o, -, h, -⟩ := W.free_val Df rfl h0 hlu; exact ⟨o, h⟩
    have hco := (hH.wf.co_total w f hw hfw ⟨_, hl, hfl⟩ hne).resolve_left (hlast f hfw hfl)
    have hi : ¬H.IsInit w := fun hi => hH.co_cycle hco (hH.wf.co_init _ _ hi hfw ⟨_, hl, hfl⟩ hne)
    cases W.alo_at hi hl with
    | grant D' hq' h0' hc' => exact (hH.co_cycle hco (hH.co_of_cause hw hfw ⟨_, hl, hfl⟩ hne (W.grant_first D' hq' h0' hc' hf hfw (Ne.symm hne)))).elim
    | @free t' _ _ _ _ D' hq' h0' hc' =>
      refine ⟨false, ?_⟩
      rw [W.free_after D' hq' h0' hc' Df rfl h0 hlu hco]
      unfold Play.left_; split <;> split <;> rfl
    | peer D' => simp [Exec.Writes, acc?, D'.ev, Op.writes] at hw
  obtain ⟨o, ho⟩ := what
  rw [ho, ← side]; unfold Play.left_
  rcases Nat.mod_two_eq_zero_or_one u.1.val with h | h <;> rw [h] <;> cases o <;> rfl

/-- **The first wait of a run that stops for good is not blocked.** -/
theorem goes : ¬G.Blocked D H b := by
  obtain ⟨t, x, i, j, acc, h⟩ := A.halt hp hH hb
  have W := A.play hp hH
  have hct := A.set.cta t
  rcases h.what with ⟨r, m, hs, hm, ha⟩ | ⟨hsite, -, s, v, rfl⟩
  · have hbl := h.blocks
    generalize hx : x.act = a at ha
    generalize ha9 : acc = a9 at ha
    cases ha with
    | heard hsite => subst ha9; exact (A.meet_goes hp hH hb hmin h (by rw [hx]; exact hsite)).not_blocked
    | last => subst ha9; exact (A.last_goes hp hH hb hmin h hx).not_blocked
    | roundW => subst ha9; exact (A.round_goes hp hH hb hmin h hx).not_blocked
    | barW => subst ha9; exact (A.eight_goes hp hH hb hmin h hx hs hm).not_blocked
    | wait => subst ha9; exact (A.wait_goes hp hH hb hmin h hs hx).not_blocked
    | grant h0 hc => subst ha9; exact A.grant_goes hp hH h hx h0 hc
    | handW h0 => subst ha9; exact A.hand_goes hp hH hb hmin h hx h0
    | peer => subst ha9; exact A.peer_goes hp hH hb hmin h hx
    | _ => subst ha9; cases hbl
  · exact (A.meet_goes hp hH hb hmin h hsite).not_blocked
end Hang

/-- **The kernel does not hang.** -/
theorem no_hang (h : Setup k d) : ¬(k.prog d).Hangs := by
  classical
  rintro ⟨runs, hsched, E, G, D, _, he, hh, calm, hend⟩
  replace hh := hh.whole
  have hr := Prog.Runs.of_post hsched hend
  choose z hz hzend using hend
  have key (t : Thread k) : ∃ p post ts F', Lane k d runs runs t p post ts F' (z t) := by
    obtain ⟨p, post, ts, F', h1, -, h2, h3⟩ := follow (follows h t).choose_spec (hz t)
    exact ⟨p, post, ts, F', h1, h2, h3, hz t, [], by simp, .inl rfl⟩
  choose P Q ts F' L using key
  have hnc : ∀ t, ((k.prog d).env t).NoCancel := by
    intro t g a mb cm hm
    have : ((List.range 1536).map line).all (fun gi => !(gi.2 matches .tryCancel ..)) = true := by decide +kernel
    change (g, Instr.tryCancel a mb cm) ∈ d.body at hm
    rw [h.dec.body] at hm
    have := (List.all_eq_true.1 this) _ hm
    simp at this
  have A : Hang k d runs G D P Q ts F' z := ⟨h, hr, he, hh, calm, L, fun t hall => ((hzend t (hh.done_if_no_wait fun b hb hbt => by
    obtain ⟨t', r', k', y, hy⟩ := hb.thread
    have : t' = t := by simpa [Exec.thOf, hy] using hbt
    subst this
    exact hb.1 (hall _ _ _ _ hy)))).resolve_right fun ⟨e, t', q, r, _, hev, _⟩ => he.noCancel hnc hr.1 e t' q r hev⟩
  obtain ⟨-, -, -, ⟨e0, he0, hne0⟩, H, hperf, hHadm, hwait⟩ := id hh
  obtain ⟨b0, hb0, -⟩ := hh.held e0 he0 hne0
  have hex : ∃ m b, G.WaitsAt D b ∧ rk k d runs P ts F' G b = m := ⟨_, b0, hb0, rfl⟩
  obtain ⟨b, hb, hm⟩ := Nat.find_spec hex
  exact A.goes hperf hHadm hb (fun b' hb' => hm ▸ Nat.find_min' hex ⟨b', hb', rfl⟩) (hwait b hb trivial)
#print axioms no_hang
end Lachesis.MoeGemmSecond
