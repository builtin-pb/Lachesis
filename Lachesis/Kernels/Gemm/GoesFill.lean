import Kernels.Gemm.GoesMem
import Kernels.Gemm.GoesBase

/-! # Every seat of a phase is somebody's -/

namespace Lachesis.Gemm
open Front Exec

variable {k : KLaunch} {d : KDecoded}

/-- What an entry's action in block `c` puts into a barrier. -/
inductive Puts (k : KLaunch) (c : Nat) : Act → Fp → Upd → Prop
  | arrive {r o tx wr s} : Puts k c (.arrive r o tx wr s) (mb (bl k c r) o) (.mb 1 (tx : Nat))
  | commit {o ds r} (hr : r ∈ ds) : Puts k c (.commit o ds) (mb (bl k c r) o) (.mb 1 0)
  | ask {s r} (hr : r < 4) : Puts k c (.ask s) (mb (bl k c r) (ansAt s)) (.mb 0 (-16))
  | load {ds o o' a x y z r} (hr : r ∈ ds) : Puts k c (.load ds o o' a x y z) (mb (bl k c (lead r)) o') (.mb 0 (-(8192 : Nat)))

namespace World
variable {E : Type} (W : World k d E)

/-- Thread `u`, of `t`'s cluster, has with its entry `y` seat `p` of the `m`-th phase. -/
structure Fills (t : Thread k) (w : Wd) (m p : Nat) (u : Thread k) (y : Entry) : Prop where
  clu : clu u = clu t
  mem : y ∈ W.prog u
  does : Does u y
  seat : w.Seat m p u y
  puts : Puts k u.1 y.act w.place ((w.mode k).upd p)

variable {W} {t : Thread k} {v m p : Nat}

theorem signal_done {u : Thread k} {i : Nat} {y : Entry} {r : Rec} {c : AsyncOp} {uu jj : Nat} {fp : Fp} {up : Upd} {w : Val} (O : W.Over u i y r) (h1 : (r.own[0]?).bind (·[uu]?) = some (.issue c)) (h2 : (r.unit[uu]?).bind (·[jj]?) = some (.signal fp up w)) :
    ∃ e i0, W.Hit u i y fp up e i0 := by
  obtain ⟨i0, h3⟩ := O.all h1
  obtain ⟨e, i1, b', he, hi, name, hb⟩ := W.units h3 O.rec_ h1 h2
  obtain ⟨fp1, op⟩ := b'
  simp only [Access.mk.injEq] at hb
  obtain ⟨rfl, hb⟩ := hb
  cases op <;> simp [Op.mapR, Access.signal] at hb
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
  exact ⟨e, i1, .unit ⟨O.tag, hi⟩ he⟩

/-- What is over is in the barrier. -/
theorem Over.hit {u : Thread k} {i : Nat} {y : Entry} {r : Rec} {fp : Fp} {up : Upd} (O : W.Over u i y r) (h : Puts k u.1 y.act fp up) : ∃ e i0, W.Hit u i y fp up e i0 := by
  obtain ⟨m, hd⟩ := O.did
  have h0 := O.ptr
  generalize W.told u i = q0 at hd h0
  generalize W.told u (i + 1) = q1 at hd
  generalize ha : y.act = act at hd h
  cases h with
  | arrive =>
    cases hd with
    | arrive => obtain ⟨e, he⟩ := O.all (j := 0) (n := 0) rfl; exact ⟨e, e, .own ⟨O.tag, he⟩⟩
    | loose hp => exact absurd h0 hp
    | bad hs => cases hs
  | @ask _ r0 hr =>
    cases hd with
    | ask => exact signal_done O (c := .tryCancel _) (uu := r0) (jj := 1) (by simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_range hr]; rfl) (by simp only [List.getElem?_map, List.getElem?_range hr]; rfl)
    | loose hp => exact absurd h0 hp
    | bad hs => cases hs
  | commit hr =>
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hr
    cases hd with
    | commit => exact signal_done O (c := .commit) (uu := n) (jj := 0) (by simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, hn]; rfl) (by simp [hn]; rfl)
    | loose hp => exact absurd h0 hp
    | bad hs => cases hs
  | load hr =>
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hr
    cases hd with
    | load hl hu =>
      obtain ⟨U, h1, s, g, f, v, uu, rfl, -⟩ := hu n _ hn
      exact signal_done O (c := .bulkMb) (uu := n) (jj := 2) (by simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, h1]; rfl) (by simp [h1]; rfl)
    | loose hp => exact absurd h0 hp
    | bad hs => cases hs

/-- The threads of a cluster, by rank, warp and lane. -/
theorem thread_ (W : World k d E) (t : Thread k) {r w l : Nat} (hr : r < 4) (hw : w < 8) (hl : l < 32) :
    ∃ u : Thread k, World.clu u = World.clu t ∧ rk k u.1 = r ∧ wp u = w ∧ ln u = l ∧ u.1.val = bl k t.1 r ∧ ∀ r' < 4, bl k u.1 r' = bl k t.1 r' :=
  ⟨(⟨bl k t.1 r, W.set.bl_lt t.1.isLt hr⟩, ⟨32 * w + l, by rw [W.set.nthreads]; omega⟩), W.set.bl_bl t.1.isLt hr (by decide), W.set.rk_bl t.1.isLt hr, by change (32 * w + l) / 32 = w; omega, by change (32 * w + l) % 32 = l; omega, rfl,
    fun _ h => W.set.bl_bl t.1.isLt hr h⟩

theorem own_bl (W : World k d E) (t : Thread k) : bl k t.1 (rk k t.1) = t.1 := W.set.bl_rk t.1.isLt

theorem mem_prog {u : Thread k} {y : Entry} (hu : World.clu u = World.clu t) (hv : v < W.sq (World.clu t)) (h : y ∈ visit k u.1 (wp u) (ln u) (el u) (W.ans (World.clu u)) v) : y ∈ W.prog u :=
  mem_acts.2 (.inr (.inr (.inl ⟨v, by rw [hu]; exact hv, h⟩)))

open Ring in
theorem full_seat {j : Nat} (W : World k d E) (t : Thread k) (hr : rk k t.1 % 2 = 0) (hv : v < W.sq (World.clu t)) (hj : j < steps k) (hp : p < 7) :
    ∃ u y, W.Fills t (.full t.1 ((v * steps k + j) % 8)) ((v * steps k + j) / 8) p u y ∧ wp u = 2 ∧ y.v = v + 1 ∧ y.j = j + 1 := by
  have hg : v * steps k + j = 8 * ((v * steps k + j) / 8) + (v * steps k + j) % 8 := by omega
  have h4 := W.set.rk_lt t.1
  have hbl := own_bl W t
  generalize hr' : rk k t.1 = r' at hr h4 hbl
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · obtain ⟨u, h1, h2, h3, h5, h6, h7⟩ := W.thread_ t h4 (w := 2) (by decide) (chosen_lt (bl k t.1 r') 2)
    obtain ⟨m, hm⟩ := (mem_load (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (World.clu u)) (v := v) h3 hj).2.2.1 (by rw [h2]; exact hr) (by rw [h5, el, h6, h3])
    refine ⟨u, _, ⟨h1, mem_prog h1 hv hm, nofun, ⟨h1, h3, Nat.succ_pos _, Nat.succ_pos _, hg, .inl ⟨rfl, by rw [h2]; exact hr'.symm, _, _, _, rfl⟩⟩, ?_⟩, h3, rfl, rfl⟩
    have := Puts.arrive (k := k) (c := u.1) (r := rk k u.1) (o := fullAt ((v * steps k + j) % 8)) (tx := 49152) (wr := .release) (s := .cta)
    rw [h2, h7 _ h4, hbl] at this; rw [← h2] at this; exact this
  -- a load
  have go (r pt : Nat) (h4' : r < 4) (hs : (Wd.sources r')[p - 1]? = some (r, pt)) (hu : ∀ u : Thread k, rk k u.1 = r → wp u = 2 → ∃ i m ds o a x y z, Wd.part i = pt ∧ (∃ q ∈ ds, lead q = r') ∧
      (⟨v + 1, j + 1, i, m, .load ds o (fullAt ((v * steps k + j) % 8)) a x y z, true⟩ : Entry) ∈ visit k u.1 (wp u) (ln u) (el u) (W.ans (World.clu u)) v) :
      ∃ u y, W.Fills t (.full t.1 ((v * steps k + j) % 8)) ((v * steps k + j) / 8) p u y ∧ wp u = 2 ∧ y.v = v + 1 ∧ y.j = j + 1 := by
    obtain ⟨u, h1, h2, h3, h5, h6, h7⟩ := W.thread_ t h4' (w := 2) (by decide) (chosen_lt (bl k t.1 r) 2)
    obtain ⟨i, m, ds, o, a, x, y, z, hi, ⟨q, hq, hql⟩, hm⟩ := hu u h2 h3
    refine ⟨u, _, ⟨h1, mem_prog h1 hv hm, fun _ => by rw [h5, el, h6, h3], ⟨h1, h3, Nat.succ_pos _, Nat.succ_pos _, hg, .inr ⟨hp0, ⟨_, _, _, _, _, _, rfl⟩, ?_⟩⟩, ?_⟩, h3, rfl, rfl⟩
    · dsimp only [Wd.blk]; rw [hr', hs, h2, hi]
    · have := Puts.load (k := k) (c := u.1) (o := o) (o' := fullAt ((v * steps k + j) % 8)) (a := a) (x := x) (y := y) (z := z) hq
      rw [hql, h7 _ h4, hbl] at this
      have e : ((Wd.full t.1 ((v * steps k + j) % 8)).mode k).upd p = .mb 0 (-(8192 : Nat)) := by
        have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [e]; exact this
  have rows (u : Thread k) (h : wp u = 2) (q : Nat) (hq : q ∈ rowTo k u.1) (hql : lead q = r') : ∃ i m ds o a x y z, Wd.part i = 0 ∧ (∃ q ∈ ds, lead q = r') ∧
      (⟨v + 1, j + 1, i, m, .load ds o (fullAt ((v * steps k + j) % 8)) a x y z, true⟩ : Entry) ∈ visit k u.1 (wp u) (ln u) (el u) (W.ans (World.clu u)) v := by
    obtain ⟨i, m, o, x, y, z, h1, h2⟩ := (mem_load (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (World.clu u)) (v := v) h hj).2.2.2.1
    exact ⟨i, m, _, o, _, x, y, z, h1, ⟨q, hq, hql⟩, h2⟩
  have rows' (u : Thread k) (h : wp u = 2) (h' : rk k u.1 % 2 = 0) (q : Nat) (hq : q ∈ rowTo k u.1) (hql : lead q = r') : ∃ i m ds o a x y z, Wd.part i = 1 ∧ (∃ q ∈ ds, lead q = r') ∧
      (⟨v + 1, j + 1, i, m, .load ds o (fullAt ((v * steps k + j) % 8)) a x y z, true⟩ : Entry) ∈ visit k u.1 (wp u) (ln u) (el u) (W.ans (World.clu u)) v := by
    obtain ⟨i, m, o, x, y, z, h1, h2⟩ := (mem_load (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (World.clu u)) (v := v) h hj).2.2.2.2.1 h'
    exact ⟨i, m, _, o, _, x, y, z, h1, ⟨q, hq, hql⟩, h2⟩
  have cols (u : Thread k) (h : wp u = 2) (hql : lead (mate (rk k u.1)) = r') : ∃ i m ds o a x y z, Wd.part i = 2 ∧ (∃ q ∈ ds, lead q = r') ∧
      (⟨v + 1, j + 1, i, m, .load ds o (fullAt ((v * steps k + j) % 8)) a x y z, true⟩ : Entry) ∈ visit k u.1 (wp u) (ln u) (el u) (W.ans (World.clu u)) v := by
    obtain ⟨i, m, o, x, y, z, h1, h2⟩ := (mem_load (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (World.clu u)) (v := v) h hj).2.2.2.2.2
    exact ⟨i, m, _, o, _, x, y, z, h1, ⟨_, .head _, hql⟩, h2⟩
  have hp' : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  obtain rfl | rfl : r' = 0 ∨ r' = 2 := by omega
  · rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact go 0 0 (by decide) rfl fun u h1 h2 => rows u h2 1 (by unfold rowTo; rw [h1]; exact .head _) rfl
    · exact go 0 1 (by decide) rfl fun u h1 h2 => rows' u h2 (by rw [h1]) 1 (by unfold rowTo; rw [h1]; exact .head _) rfl
    · exact go 0 2 (by decide) rfl fun u h1 h2 => cols u h2 (by rw [h1]; rfl)
    · exact go 1 0 (by decide) rfl fun u h1 h2 => rows u h2 0 (by unfold rowTo; rw [h1]; exact .head _) rfl
    · exact go 1 2 (by decide) rfl fun u h1 h2 => cols u h2 (by rw [h1]; rfl)
    · exact go 3 0 (by decide) rfl fun u h1 h2 => rows u h2 0 (by unfold rowTo; rw [h1]; exact .head _) rfl
  · rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact go 2 0 (by decide) rfl fun u h1 h2 => rows u h2 3 (by unfold rowTo; rw [h1]; exact .head _) rfl
    · exact go 2 1 (by decide) rfl fun u h1 h2 => rows' u h2 (by rw [h1]) 3 (by unfold rowTo; rw [h1]; exact .head _) rfl
    · exact go 2 2 (by decide) rfl fun u h1 h2 => cols u h2 (by rw [h1]; rfl)
    · exact go 3 0 (by decide) rfl fun u h1 h2 => rows u h2 2 (by unfold rowTo; rw [h1]; exact .tail _ (.head _)) rfl
    · exact go 3 2 (by decide) rfl fun u h1 h2 => cols u h2 (by rw [h1]; rfl)
    · exact go 1 0 (by decide) rfl fun u h1 h2 => rows u h2 2 (by unfold rowTo; rw [h1]; exact .tail _ (.head _)) rfl
end World
end Lachesis.Gemm
