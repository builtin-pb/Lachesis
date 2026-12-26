import Kernels.GemmListener.QuarterPaths

/-! # No square is made twice

A cluster starts with its own square and goes on to those of clusters that were cancelled for it; each cancellation is one thread's, and a cancelled cluster does nothing.
-/

namespace Lachesis.GemmListener.Quarter
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded} {a a' : Nat → Nat} {c c' v v' q q' : Nat}

/-- The square that a block of the launch comes to is a cluster's, named by its first block: at first its own, then that of the last answer. -/
theorem square (h : Setup k d) (hc : c < k.nctas) (hr : Real k a v) : ∃ q < k.nctas, corner k c a v = (cx k q, cy k q, 0) ∧ cx k q % 2 = 0 ∧ cy k q % 2 = 0 ∧ (v = 0 → q = bl k c 0) ∧ ∀ v0, v = v0 + 1 → clcAnswer k.clusters (a v0) = some (some q) := by
  obtain ⟨gx, gy, hg, -, -, g1, g2, -⟩ := h.grid
  have even {q : Nat} (hq : q < k.nctas) (h0 : bl k q 0 = q) : cx k q % 2 = 0 ∧ cy k q % 2 = 0 := by
    have h1 := (h.place hq).2.2.2
    have h2 := h.rk_bl hq (r := 0) (by decide)
    rw [h0] at h2; omega
  cases v with
  | zero =>
    have hb := h.bl_lt hc (r := 0) (by decide)
    obtain ⟨hp, px, py, -⟩ := h.place hc
    have e : bl k c 0 = linearIndex k.grid (cx k c - cx k c % 2, cy k c - cy k c % 2, 0) := by
      rw [← h.clu_eq, Clusters.clu_corner, show k.clusters.grid = k.grid from rfl, show k.clusters.shape = (2, 2, 1) from h.host.cluster, hp]
      rfl
    have hp' := (h.place hb).1
    rw [e, pos_linearIndex (by simp only; omega) (by simp only; omega), ← e] at hp'
    obtain ⟨h1, h2⟩ := even hb (h.bl_bl hc (by decide) (by decide))
    exact ⟨_, hb, hp', h1, h2, fun _ => rfl, fun _ h => by omega⟩
  | succ v =>
    obtain hr | ⟨p, hp⟩ := hr
    · cases hr
    rw [Nat.add_sub_cancel] at hp
    have hp0 := hp
    simp only [clcAnswer] at hp
    split at hp
    · cases hp
    split at hp
    · cases hp
    split at hp
    · rename_i hx
      change bits (a v) 0 32 < _ ∧ bits (a v) 32 16 < _ ∧ bits (a v) 48 16 < _ ∧ k.clusters.clu (linearIndex k.grid (bits (a v) 0 32, bits (a v) 32 16, bits (a v) 48 16)) = linearIndex k.grid (bits (a v) 0 32, bits (a v) 32 16, bits (a v) 48 16) at hx
      obtain ⟨h1, h2, h3, h4⟩ := hx
      have hq := linearIndex_lt (e := k.grid) (p := (bits (a v) 0 32, bits (a v) 32 16, bits (a v) 48 16)) h1 h2 h3
      have e := (h.place hq).1
      rw [pos_linearIndex h1 h2] at e
      obtain ⟨h5, h6⟩ := even hq ((h.clu_eq _).symm.trans h4)
      exact ⟨_, hq, e, h5, h6, fun h => by omega, fun v0 h => by obtain rfl := Nat.succ.inj h; exact hp0.trans hp.symm⟩
    · cases hp

/-- A square's rows and a quarter's columns tell the square, the block's place in its cluster and the quarter. -/
theorem square_inj (h : Setup k d) (hq : q < k.nctas) (hq' : q' < k.nctas) (e : corner k c a v = (cx k q, cy k q, 0)) (e' : corner k c' a' v' = (cx k q', cy k q', 0)) (hx : cx k q % 2 = 0 ∧ cy k q % 2 = 0) (hx' : cx k q' % 2 = 0 ∧ cy k q' % 2 = 0)
    {i i' : Nat} (hi : i < 4) (hi' : i' < 4) (h1 : ownRow k c a v = ownRow k c' a' v') (h2 : (firstCol k c a v + 32 * i) % 2 ^ 32 = (firstCol k c' a' v' + 32 * i') % 2 ^ 32) :
    q = q' ∧ cx k c % 2 = cx k c' % 2 ∧ cy k c % 2 = cy k c' % 2 ∧ i = i' := by
  obtain ⟨p1, px, py, -⟩ := h.place hq
  obtain ⟨p1', px', py', -⟩ := h.place hq'
  have hg := h.host.grid; have hM := h.host.rows; have hN := h.host.columns
  have key : cx k q = cx k q' ∧ cy k q = cy k q' ∧ cx k c % 2 = cx k c' % 2 ∧ cy k c % 2 = cy k c' % 2 ∧ i = i' := by
    unfold ownRow firstCol down2 across2 at *
    rw [e, e'] at h1 h2
    generalize cx k q = X at *; generalize cy k q = Y at *; generalize cx k q' = X' at *; generalize cy k q' = Y' at *
    have b1 := Nat.mod_lt (cx k c) (show 2 > 0 by decide); have b2 := Nat.mod_lt (cy k c) (show 2 > 0 by decide)
    have b3 := Nat.mod_lt (cx k c') (show 2 > 0 by decide); have b4 := Nat.mod_lt (cy k c') (show 2 > 0 by decide)
    generalize cx k c % 2 = A at *; generalize cy k c % 2 = B at *; generalize cx k c' % 2 = A' at *; generalize cy k c' % 2 = B' at *
    clear p1 p1' e e'
    by_cases ht : turned k <;> simp only [ht, ite_true, ite_false] at hg h1 h2 <;> rw [hg] at px py px' py' <;> simp only [down, across] at px py px' py' <;> omega
  refine ⟨?_, key.2.2⟩
  rw [← linearIndex_pos k.grid q, ← linearIndex_pos k.grid q', p1, p1', key.1, key.2.1]

section
variable {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' : Nat} {x x' : Entry} {y y' : Ev Loc} {e e' : E}

/-- What a storing thread goes by in its next square was asked for by a thread of its cluster. -/
theorem asked (R : W.Right) (D : W.Do t i x j y e) (hw : 4 ≤ wp t) (hx : x.v = v + 2) (hv : v + 1 < W.sq (World.clu t)) (hq : clcAnswer k.clusters (W.ans (World.clu t) v) = some (some q)) :
    ∃ (u : Thread k) (i' : Nat) (x' : Entry), World.clu u = World.clu t ∧ x'.v = v + 1 ∧ W.tag u i' = some x' ∧ (k.prog d).Cancels W.runs u i' q := by
  let z : Entry := ⟨v + 1, 0, 1098, m0 (wp t) + 1 + v * meets4 k, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩
  have hz : z ∈ W.prog t := of_storing (W := el t) (show v < W.sq (World.clu t) by omega) hw (by unfold storing; dsimp only; simp only [List.append_assoc]; exact List.mem_append_left _ (.head _))
  obtain ⟨ib, r, -, o⟩ := before R D hz rfl (.inl (by simp only [z]; omega))
  obtain ⟨w, b, hb⟩ : ∃ w b, W.H.ev b = .own t (t, ib) 1 (.acc ⟨mb t.1 (ansAt (v % 2)), .read (.strong .acquire .cta) (.wait (.parity (odd (v / 2 + 1)))) w⟩) := by
    obtain ⟨_, hd⟩ := o.did
    simp only [z] at hd
    generalize W.told t ib = s at hd; generalize W.told t (ib + 1) = s' at hd
    cases hd with
    | bad hs => cases hs
    | loose _ ha => simp at ha
    | wait => obtain ⟨b, hb⟩ := o.all (j := 1) (n := 0) rfl; exact ⟨_, b, hb⟩
  have hwait : W.bars.wait (.ans t.1 (v % 2)) (v / 2 + 1) b := ⟨⟨t.1.isLt, Nat.mod_lt _ (by decide)⟩, t, ib, z, 1, _, _, _, ⟨o.tag, hb⟩, rfl, by simp [z], by simp only [z]; omega⟩
  obtain ⟨m, ⟨-, -, u, i2, x2, i0, hs, hh⟩, -, -⟩ := (((W.rules R).good W.ha b).wait hwait).reached (v / 2) (Nat.lt_succ_self _) 1 (show 1 < 2 by decide)
  obtain ⟨hn, -, -, h0, hv2, ⟨h, -⟩ | ⟨-, ha⟩⟩ := hs
  · cases h
  have hclu : World.clu u = World.clu t := hn
  have key {j0 : Nat} {y0 : Ev Loc} {e0 : E} (D0 : W.Do u i2 x2 j0 y0 e0) (hm : ∀ m, Loc.meet u.1 (wp u) full m ∉ y0.fp) : ∃ n0 n, y0 = .issue (.tryCancel n) ∧ ownAt W.runs u i2 0 n0 = some (.issue (.tryCancel n)) ∧ j0 = 0 := by
    obtain ⟨r0, n0, hr0, h1⟩ := D0.rcd R fun _ h => hm _ (h ▸ List.mem_singleton.2 rfl)
    obtain ⟨_, hd⟩ := hr0.did
    rw [ha] at hd
    generalize W.told u i2 = s at hd; generalize W.told u (i2 + 1) = s' at hd
    cases hd with
    | bad hs => cases hs
    | loose _ ha => simp at ha
    | @ask _ _ n _ =>
      have h2 : ownAt W.runs u i2 j0 n0 = some y0 := by rw [ownAt, hr0.rec_]; exact h1
      rcases j0 with _ | j0
      swap; · simp at h1
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? h1)
      exact ⟨n0, n, rfl, h2, rfl⟩
  have hc : ∃ (e0 : E) (n : Nat), W.Do u i2 x2 0 (.issue (.tryCancel n)) e0 ∧ ∃ n0, ownAt W.runs u i2 0 n0 = some (.issue (.tryCancel n)) := by
    cases hh with
    | own D0 => obtain ⟨_, _, h, -⟩ := key D0 (fun m h => by obtain ⟨_, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h); cases h
    | unit D0 => obtain ⟨n0, n, h1, h2, -⟩ := key D0 (by simp [Ev.fp]); exact ⟨_, n, h1 ▸ D0, n0, h2⟩
  obtain ⟨e0, n, D0, n0, h2⟩ := hc
  have hx2 : x2.v = v + 1 := by omega
  have hn' := R.request D0 hx2
  rw [hclu] at hn'
  exact ⟨u, i2, x2, hclu, hx2, D0.tag, n, n0, h2, by rw [hn']; exact hq⟩

/-- **Threads that store the same square are of one cluster, and at the same turn.** -/
theorem square_once (R : W.Right) (D : W.Do t i x j y e) (D' : W.Do u i' x' j' y' e') (hw : 4 ≤ wp t) (hw' : 4 ≤ wp u) (hx : x.v = v + 1) (hx' : x'.v = v' + 1) (hv : v < W.sq (World.clu t)) (hv' : v' < W.sq (World.clu u))
    (h0 : v = 0 → q = bl k t.1 0) (h0' : v' = 0 → q = bl k u.1 0) (h1 : ∀ v0, v = v0 + 1 → clcAnswer k.clusters (W.ans (World.clu t) v0) = some (some q)) (h1' : ∀ v0, v' = v0 + 1 → clcAnswer k.clusters (W.ans (World.clu u) v0) = some (some q)) :
    World.clu t = World.clu u ∧ v = v' := by
  have idle {t u : Thread k} {i i' : Nat} {j : Nat} {y : Ev Loc} {e : E} (h : W.H.ev e = .own t (t, i) j y) (hq : q = bl k t.1 0) (hc : (k.prog d).Cancels W.runs u i' q) : False := by
    have := (R.sched.2.2 _ _ _ hc).2 t ((W.set.clu_eq _).trans hq.symm)
    obtain ⟨i2, r, n, -, hr, -⟩ := R.own h
    rw [this] at hr; simp at hr
  cases v with
  | zero =>
    cases v' with
    | zero => exact ⟨(h0 rfl).symm.trans (h0' rfl), rfl⟩
    | succ v' =>
      obtain ⟨_, _, _, -, -, -, hc⟩ := asked R D' hw' hx' hv' (h1' _ rfl)
      exact (idle D.ev (h0 rfl) hc).elim
  | succ v =>
    obtain ⟨t2, i2, x2, a1, a2, a3, a4⟩ := asked R D hw hx hv (h1 _ rfl)
    cases v' with
    | zero => exact (idle D'.ev (h0' rfl) a4).elim
    | succ v' =>
      obtain ⟨u2, i3, x3, b1, b2, b3, b4⟩ := asked R D' hw' hx' hv' (h1' _ rfl)
      obtain ⟨rfl, rfl⟩ := (R.sched.2.2 _ _ _ a4).1 _ _ b4
      cases a3.symm.trans b3
      exact ⟨a1.symm.trans b1, by omega⟩
end

end Lachesis.GemmListener.Quarter
