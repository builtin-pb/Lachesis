import Kernels.GemmListener.LawsOn
import Kernels.GemmListener.LawsSeats

/-! # What a thread has done before, and who set a barrier up -/

namespace Lachesis.GemmListener
open Front

variable {k : KLaunch} {d : KDecoded}

/-- An arrival at the cluster's barrier. -/
theorem Did.round {c w l p m m' : Nat} {a : Act} {q q' : St} {r : Rec} (h : Did k d c w l p m a q r m' q') (h0 : q.ptr = 0) {j n L N : Nat} {s : Strength (Rd × Wr)} {v : Val} (hb : (r.own[j]?).bind (·[n]?) = some (.acc ⟨[.cround L N], .rmw s .rendezvousArrive none v⟩)) :
    a = .clu true ∧ s = .strong (.relaxed, .relaxed) .cluster := by
  obtain ⟨st, h1, h2⟩ := bind_mem hb
  have h3 := List.mem_flatten.2 ⟨st, h1, h2⟩
  clear hb h1 h2
  cases h
  case loose h _ _ _ => exact (h h0).elim
  case arr => simp [met] at h3; exact ⟨rfl, h3.2.1⟩
  case relinquish | dealloc => split at h3 <;> split at h3 <;> simp [met] at h3
  case allocLane | allocEven | allocOdd => (try split at h3) <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at h3
  all_goals simp [met] at h3

namespace World
variable {E : Type} {W : World k d E} {t : Thread k} {i j v' j' i' : Nat} {x : Entry} {e i0 : E} {y : Ev Loc}

/-- What stands earlier on a thread's list for every lane is over. -/
theorem Right.over (R : W.Right) {a : Act} (D : W.Do t i x j y e) {b : Bool} (h : OnList (W.prog t) v' j' i' a b) (hlt : v' < x.v ∨ v' = x.v ∧ (j' < x.j ∨ j' = x.j ∧ i' < x.i)) (hl : b = true → ln t = el t := by exact nofun) :
    ∃ (n m : Nat) (r : Rec), n < i ∧ W.Over t n ⟨v', j', i', m, a, b⟩ r := by
  obtain ⟨m, h⟩ := h
  obtain ⟨n, r, h1, h2⟩ := R.past D h hl hlt
  exact ⟨n, m, r, h1, h2⟩

theorem Right.prev_wait (R : W.Right) {o : Nat} {q : Bool} {rd : Rd} {s : Scope} (D : W.Do t i x j y e) {l : Bool} (h : OnList (W.prog t) v' j' i' (.wait o q rd s) l) (hlt : v' < x.v ∨ v' = x.v ∧ (j' < x.j ∨ j' = x.j ∧ i' < x.i)) (hl : l = true → ln t = el t := by exact nofun) :
    ∃ (n m : Nat) (v : Val) (b : E), n < i ∧ W.Do t n ⟨v', j', i', m, .wait o q rd s, l⟩ 1 (.acc ⟨mb t.1 o, .read (.strong rd s) (.wait (.parity q)) v⟩) b := by
  obtain ⟨n, m, r, h1, h2⟩ := R.over D h hlt hl
  obtain ⟨v, b, Db⟩ := h2.wait rfl; exact ⟨n, m, v, b, h1, Db⟩
theorem Right.prev_fence (R : W.Right) {f : Fence} (D : W.Do t i x j y e) (h : OnList (W.prog t) v' j' i' (.fence f)) (hlt : v' < x.v ∨ v' = x.v ∧ (j' < x.j ∨ j' = x.j ∧ i' < x.i)) :
    ∃ (n m : Nat) (b : E), n < i ∧ W.Do t n ⟨v', j', i', m, .fence f, false⟩ 0 (.fence f) b := by
  obtain ⟨n, m, r, h1, h2⟩ := R.over D h hlt
  obtain ⟨b, Db⟩ := h2.fence rfl; exact ⟨n, m, b, h1, Db⟩
theorem Right.prev_come (R : W.Right) (D : W.Do t i x j y e) (hx : 0 < x.v ∨ 0 = x.v ∧ (0 < x.j ∨ 0 = x.j ∧ 359 < x.i)) :
    ∃ (n m : Nat) (v : Val) (b : E), n < i ∧ W.Do t n ⟨0, 0, 359, m, .clu false, false⟩ 2 (.acc ⟨[.cround (clu t) 0], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩) b := by
  obtain ⟨n, m, r, h1, h2⟩ := R.over D on_come hx
  obtain ⟨_, hd⟩ := h2.did
  have h0 := h2.ptr
  have hf := h2.fine
  dsimp only at hd
  generalize W.told t (n + 1) = q' at hd
  generalize W.told t n = q0 at hd h0
  cases hd with
  | bad hs => simp [StepOut.fails] at hf
  | loose h => exact (h h0).elim
  | come => obtain ⟨b, hb⟩ := h2.all (j := 2) (n := 0) rfl; exact ⟨n, m, _, b, h1, h2.tag, hb⟩
/-- A wait of the block's barrier 1 that is over, and the arrival before it. -/
theorem Right.prev_sync (R : W.Right) {id' : Fin 16} {c : Nat} (D : W.Do t i x j y e) (h : OnList (W.prog t) v' j' i' (.barSync id' c)) (hlt : v' < x.v ∨ v' = x.v ∧ (j' < x.j ∨ j' = x.j ∧ i' < x.i)) :
    ∃ (n m p : Nat) (v : Val) (b : E), n < i ∧ W.Do t n ⟨v', j', i', m, .barSync id' c, false⟩ 3 (.acc ⟨[.bar t.1 id'], .read (.strong .acquire .cta) (.wait (.past p)) v⟩) b := by
  obtain ⟨n, m, r, h1, h2⟩ := R.over D h hlt
  obtain ⟨_, hd⟩ := h2.did
  have h0 := h2.ptr
  have hf := h2.fine
  dsimp only at hd
  generalize W.told t (n + 1) = q' at hd
  generalize W.told t n = q0 at hd h0
  cases hd with
  | bad hs => simp [StepOut.fails] at hf
  | loose h => exact (h h0).elim
  | barSync => obtain ⟨b, hb⟩ := h2.all (j := 3) (n := 0) rfl; exact ⟨n, m, _, _, b, h1, h2.tag, hb⟩

/-- A wait earlier in the thread comes before what the thread does or issues. -/
theorem Right.before (R : W.Right) {x' : Entry} {y' : Ev Loc} {fp : Fp} {rd : Rd} {s : Scope} {c : Cond} {v : Val} {b : E} (Db : W.Do t i x j (.acc ⟨fp, .read (.strong rd s) (.wait c) v⟩) b) (D : W.Do t i' x' j' y' e) (h : i < i') (he : W.H.Effect e) (hr : ¬W.H.WriteOnly e) : W.H.Before b e :=
  .single (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, Db.ev, Op.mapR, Op.blocks]), W.po Db.ev D.ev (.inl h), .inr ⟨he, .inr (.inl hr)⟩⟩))

/-- What sets a barrier up is one event. -/
theorem Right.set_once (R : W.Right) {u : Thread k} {i1 i2 : Nat} {x1 x2 : Entry} {n1 n2 : MbCount} {j1 j2 o : Nat} {a b : E} (h : t.1 = u.1) (ho : o < 352)
    (D1 : W.Do t i1 x1 j1 (.acc ⟨mb t.1 o, .fresh n1⟩) a) (D2 : W.Do u i2 x2 j2 (.acc ⟨mb u.1 o, .fresh n2⟩) b) : a = b := by
  have key {t : Thread k} {i j : Nat} {x : Entry} {n : MbCount} {a : E} (D : W.Do t i x j (.acc ⟨mb t.1 o, .fresh n⟩) a) : j = 0 ∧ x.v = 0 ∧ x.j = 0 ∧ ln t = el t ∧ setAt[o / 8]? = some (wp t, x.i) := by
    obtain ⟨i', x', h, D', ho, -⟩ := R.own_at D.ev (mb_self _ _) (.inl ⟨_, _, ho, rfl⟩)
    obtain rfl : i = i' := congrArg Prod.snd h
    obtain rfl := do_eq D D' rfl
    have hs := R.stand D
    have hl := (R.mem D).2
    unfold Stand at hs
    unfold Does at hl
    clear D D'
    generalize x.act = c at *
    generalize hf : mb t.1.val o = fp at ho
    cases ho
    obtain ⟨-, rfl⟩ := mb_inj hf
    exact ⟨rfl, hs.1, hs.2.1, hs.2.2.1.elim hl id, hs.2.2.2.2⟩
  obtain ⟨rfl, v1, j1, l1, s1⟩ := key D1
  obtain ⟨rfl, v2, j2, l2, s2⟩ := key D2
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj (s1.symm.trans s2))
  obtain rfl : t = u := thread_ext (congrArg Fin.val h) h1 (by rw [l1, l2]; unfold el; rw [h, h1])
  obtain ⟨rfl, rfl⟩ := R.once D1 D2 ⟨v1.trans v2.symm, j1.trans j2.symm, h2⟩
  exact R.only D1 D2 (mb_self _ _) (.inl ⟨_, _, ho, rfl⟩) (mb_self _ _) (.inl ⟨_, _, ho, rfl⟩)

/-- **What a lane sets up in the opening is there for all that the cluster does behind its barrier.** -/
theorem Right.set_before (R : W.Right) {c w o q : Nat} {xz : Entry} (hc : c < k.nctas) (hw : w < 8) (v0 : xz.v = 0) (j0 : xz.j = 0) (hi : xz.i < 248) (ha : xz.act = .init o q) (hm : ∀ a V, xz ∈ acts k c w (chosen k c w) (chosen k c w) a V)
    (D : W.Do t i x j y e) (hx : 0 < x.v ∨ 0 = x.v ∧ (0 < x.j ∨ 0 = x.j ∧ 359 < x.i)) (hcl : bl k t.1 0 = bl k c 0) :
    ∃ (z : E) (u : Thread k) (iz : Nat) (n : MbCount), u.1.val = c ∧ W.Do u iz xz 0 (.acc ⟨mb u.1 o, .fresh n⟩) z ∧ n.1 = q ∧
      ∃ (ib m : Nat) (v : Val) (b : E), ib < i ∧ W.Do t ib ⟨0, 0, 359, m, .clu false, false⟩ 2 (.acc ⟨[.cround (clu t) 0], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩) b ∧ W.H.BaseCause z b := by
  obtain ⟨u, u1, u2, u3⟩ := W.set.thread hc hw (chosen_lt c w)
  have hu : clu u = clu t := by unfold clu; rw [u1, hcl]
  obtain ⟨ib, m, v, b, hlt, Db⟩ := R.prev_come D hx
  obtain ⟨ia, xa, ja, s', v', a, Da, -, hobs⟩ := R.heard Db u hu
  obtain ⟨xa0, rfl⟩ : xa.act = .clu true ∧ s' = .strong (.relaxed, .relaxed) .cluster := by
    obtain ⟨i', rc, n, h, h1, h2, h3⟩ := R.own Da.ev
    obtain rfl : ia = i' := congrArg Prod.snd h
    rcases h3 with ⟨h3, -⟩ | ⟨x, h3⟩ | ⟨x, -, -, -, ⟨_, _, h3⟩ | ⟨_, _, h3⟩⟩
    · rw [Da.tag] at h3; cases h3
    · obtain rfl := Option.some.inj (Da.tag.symm.trans h3.tag)
      obtain ⟨_, hd⟩ := h3.did; exact hd.round h3.ptr h2
    · cases h3
    · cases h3
  obtain ⟨av, aj, ai⟩ : xa.v = 0 ∧ xa.j = 0 ∧ xa.i = 249 := by
    have := R.stand Da; unfold Stand at this; rw [xa0] at this; simpa using this
  obtain ⟨iz, rz, hz, Oz⟩ := R.past (x' := xz) Da (by unfold prog el; rw [u1, u2, u3]; exact hm _ _) (fun _ => by unfold el; rw [u1, u2, u3]) (by unfold Entry.lt; omega)
  obtain ⟨n, z, hn, Dz⟩ : ∃ (n : MbCount) (z : E), n.1 = q ∧ W.Do u iz xz 0 (.acc ⟨mb u.1 o, .fresh n⟩) z := by
    have h0 := Oz.ptr
    obtain ⟨_, hd⟩ := Oz.did
    rw [ha] at hd
    generalize W.told u (iz + 1) = q' at hd
    generalize W.told u iz = q0 at hd h0
    cases hd with
    | bad hs => cases hs
    | loose h => exact (h h0).elim
    | init n hn => obtain ⟨b, hb⟩ := Oz.all (j := 0) (n := 0) rfl; exact ⟨n, b, hn, Oz.tag, hb⟩
  obtain ⟨jf, mf, f, hf, Df⟩ := R.prev_fence Da on_initFence (by omega)
  have hzf : iz < jf := (R.order Dz Df).2 (by unfold Entry.lt; dsimp only; omega)
  refine ⟨z, u, iz, n, u1, Dz, hn, ib, m, v, b, hlt, Db, z, .refl, ?_⟩
  have tz : W.H.tcgen05 z = false := by simp [Exec.tcgen05, Dz.ev]
  have tf : W.H.tcgen05 f = false := by simp [Exec.tcgen05, Df.ev]
  have ab : W.H.scope? b = some .cluster := by simp [Exec.scope?, Exec.acc?, Db.ev, Op.mapR, Op.scope?]
  have af : W.H.scope? f = some .cluster := by simp [Exec.scope?, Df.ev]
  have aa : W.H.acc? b = some ⟨.thread, .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩ := by simp [Exec.acc?, Db.ev, Op.mapR]
  have ms : W.H.MorallyStrong f b := by
    refine ⟨.inr ⟨?_, ?_⟩, ?_, fun h => ?_⟩
    · simp only [Exec.ScopeIncludes, af]; rw [W.clu_own Df.ev, W.clu_own Db.ev, hu]
    · simp only [Exec.ScopeIncludes, ab]; rw [W.clu_own Df.ev, W.clu_own Db.ev, hu]
    · rw [Exec.proxy_own Df.ev, Exec.proxy_own Db.ev]
    · exfalso; simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, Df.ev] at h
  have sync : W.H.Sync f b := Ring.sync_of_obs hobs (by simp [Exec.rel, Df.ev]) (.inr ⟨by simp [Exec.Writes, Exec.acc?, Df.ev], W.po Df.ev Da.ev (.inl hf)⟩) (by simp [Exec.acq, Db.ev, aa, Op.acq]) (.inl rfl)
    (by simp [Exec.strong, Exec.scope?, Exec.acc?, Da.ev, Op.mapR, Op.scope?]) (by simp [Exec.strong, ab]) ⟨_, aa, rfl, fun _ => rfl⟩ ms (by rintro rfl; exact nomatch Df.ev.symm.trans Db.ev)
  refine .tail (.tail .refl (.inl (.ordinary (W.po Dz.ev Df.ev (.inl hzf)) tz tf))) (.inr (.inl ⟨sync, ?_, ?_⟩))
  · simp only [Exec.Restricts, Df.ev]; exact ⟨⟨_, _, _, _, _, Dz.ev⟩, W.po Dz.ev Df.ev (.inl hzf)⟩
  · simp only [Exec.Restricts, Db.ev]

/-- **A barrier is set up before anyone in the cluster comes to its first square.** -/
theorem Right.set_up (R : W.Right) {w : Wd} (hw : w.Ok k) (hb : ∀ c i, w ≠ .bar c i) (D : W.Do t i x j y e) (hx : 0 < x.v) (hc : bl k t.1 0 = bl k w.blk 0) :
    ∃ (z : E) (u : Thread k) (iz : Nat) (xz : Entry) (n : MbCount) (o : Nat), o < 352 ∧ w.place = mb w.blk o ∧ u.1.val = w.blk ∧ W.Do u iz xz 0 (.acc ⟨mb u.1 o, .fresh n⟩) z ∧ n.1 = w.count k ∧
      ∃ (ib m : Nat) (v : Val) (b : E), ib < i ∧ W.Do t ib ⟨0, 0, 359, m, .clu false, false⟩ 2 (.acc ⟨[.cround (clu t) 0], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩) b ∧ W.H.BaseCause z b := by
  obtain ⟨w', o, xz, hw', hp, ho, v0, j0, hi, ha, hm⟩ := on_init hw hb
  have hcb : w.blk < k.nctas := by cases w <;> simp only [Wd.Ok, Wd.blk] at hw ⊢ <;> omega
  obtain ⟨z, u, iz, n, h1, h2, h3, h4⟩ := R.set_before hcb hw' v0 j0 hi ha (fun _ _ => hm _ _ _) D (.inl hx) hc
  exact ⟨z, u, iz, xz, n, o, ho, hp, h1, h2, h3, h4⟩
end World
end Lachesis.GemmListener
