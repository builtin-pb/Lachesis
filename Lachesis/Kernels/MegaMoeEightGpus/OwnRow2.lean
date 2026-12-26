import Kernels.MegaMoeEightGpus.OwnRow

/-! # The events of a pull's two copies -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

/-- A bulk copy of bytes that signals a barrier. -/
theorem Nx.rec_bytes_mb {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') {dw sw : Win} {dst src n q : Src Nat} (hl : line s.pc = (none, .cpBulk dw sw dst src (.bytes n) (some q) none false)) (hv : Valid e s r s') {z vd vs vq : Nat} {lm : List Loc} (hz : s.val e n = some z) (hz' : z < 2 ^ 32)
    (h1 : s.val e dst = some vd) (h2 : s.val e src = some vs) (h3 : s.val e q = some vq) (h4 : e.mbar dw vq = some lm) :
    ∃ ls ld u0 u1, (List.range z).mapM (fun j => e.locate sw 1 (vs + j)) = some ls ∧ (List.range z).mapM (fun j => e.locate dw 1 (vd + j)) = some ld ∧
      r = ⟨[[.issue .bulkMb]], [[⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩] ++ (some (Access.signal lm (.mb 0 (-(z : Int))) u1)).toList]⟩ := by
  obtain ⟨vd', vs', vm, ls, ld, sg, u0, u1, a1, a2, a3, a4, a5, a6, a7⟩ := N.rec_bytes hl hv hz hz'
  rw [h1] at a1; cases a1
  rw [h2] at a2; cases a2
  simp only [Option.mapM_some, h3, Option.bind_eq_bind] at a3
  cases a3
  simp only [Option.mapM_some, h4, Option.map_some, Option.bind_eq_bind] at a6
  cases a6
  exact ⟨ls, ld, u0, u1, a4, a5, a7⟩

/-- A bulk copy of bytes that signals nobody. -/
theorem Nx.rec_bytes_grp {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') {dw sw : Win} {dst src n : Src Nat} (hl : line s.pc = (none, .cpBulk dw sw dst src (.bytes n) none none false)) (hv : Valid e s r s') {z vd vs : Nat} (hz : s.val e n = some z) (hz' : z < 2 ^ 32)
    (h1 : s.val e dst = some vd) (h2 : s.val e src = some vs) :
    ∃ ls ld u0, (List.range z).mapM (fun j => e.locate sw 1 (vs + j)) = some ls ∧ (List.range z).mapM (fun j => e.locate dw 1 (vd + j)) = some ld ∧
      r = ⟨[[.issue .bulkGroup]], [[⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩] ++ (none : Option (Access Loc Nat .unit)).toList]⟩ := by
  obtain ⟨vd', vs', vm, ls, ld, sg, u0, u1, a1, a2, a3, a4, a5, a6, a7⟩ := N.rec_bytes hl hv hz hz'
  rw [h1] at a1; cases a1
  rw [h2] at a2; cases a2
  cases a3
  cases a6
  exact ⟨ls, ld, u0, a4, a5, a7⟩

/-- The names of `n` bytes from `o` on in rank `q`'s buffer. -/
def bufRun (k : Job) (q o n : Nat) : List Loc := (List.range n).map fun b => k.own (.heap q (o + b))

variable {k : Job} {C : Calls} {W : World k C}
/-- Places from an address in a rank's buffer on are that buffer's bytes. -/
theorem run_buf (W : World k C) {t : Thread k} {q o z : Nat} (hq : q < 8) (ho : o + z ≤ At.size) {ls : List Loc} (h : (List.range z).mapM (fun j => (env k t).locate (.sp .global) 1 (C.buffer k.r q + o + j)) = some ls) : ls = bufRun k q o z := by
  obtain ⟨hlen, hget⟩ := Front.mapM_getElem? h
  rw [List.length_range] at hlen
  refine List.ext_getElem? fun j => ?_
  unfold bufRun
  rw [List.getElem?_map]
  by_cases hj : j < z
  · have h1 : ls[j]? = some ls[j] := List.getElem?_eq_getElem (by omega)
    have h2 := hget j
    rw [List.getElem?_range hj, Option.bind_some, h1, W.set.global, Nat.add_assoc] at h2
    rw [List.getElem?_range hj, Option.map_some, h1]
    exact congrArg some (buffer_byte W.set hq (by omega) h2).1
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]; rfl
theorem bufRun_byte (h : Setup k C) {q o n : Nat} (hq : q < 8) : ∀ l ∈ bufRun k q o n, ∃ b < n, k.byte l = bufOf q (o + b) := fun l hl => by
  obtain ⟨b, h1, rfl⟩ := List.mem_map.1 hl
  refine ⟨b, List.mem_range.1 h1, ?_⟩
  rw [k.byte_heap, show k.g.memory q = _ from h.host.memories q (by omega), ite_eq_left hq]; rfl

namespace World
/-- What a copy into a warp's place records. -/
theorem in_rec (TN : ToldAll W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 680) (hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ q < 8, ∃ o ld u0 u1, At.token ≤ o ∧ o + 7168 ≤ At.scale ∧ (W.runs t)[i] = ⟨[[.issue .bulkMb]], [[⟨bufRun k q o 7168, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩] ++ (some (Access.signal (mb k t.1 (rowMb (wp t))) (.mb 0 (-7168)) u1)).toList]⟩ ∧
      (∀ l ∈ ld, ∃ o, l = sm k t.1 o ∧ rowAt (wp t) ≤ o ∧ o < rowAt (wp t) + 7168) ∧ ∀ o, rowAt (wp t) ≤ o → o < rowAt (wp t) + 7168 → sm k t.1 o ∈ ld := by
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨hl, h1, h2, h3⟩ := line680
  have hw := pull_warp hi hp (by omega)
  have hsm : smBytes = 229764 := rfl
  obtain ⟨q, hq, o, v1, o1, o2⟩ := from_at TN hi hp hpc
  have v2 := val hi hp hpc (by omega) _ _ h3 (fun _ => rfl)
  have v3 := val hi hp hpc (by omega) _ _ h1 (fun _ => rfl)
  have v4 := val hi hp hpc (by omega) _ _ h2 (fun _ => rfl)
  have hmb := mb_own' W t (o := rowMb (wp t)) (by unfold rowMb; omega) (by unfold rowMb; omega)
  obtain ⟨z, hz⟩ : ∃ z, z = 7168 := ⟨_, rfl⟩
  rw [← hz] at v2
  obtain ⟨ls, ld, u0, u1, a4, a5, a7⟩ := N0.rec_bytes_mb ((congrArg line hpc).trans hl) hv v2 (by omega) v3 v1 v4 hmb
  rw [sa_adr] at a5
  have hs : At.scale = 289312512 := rfl
  have hs' : At.size = 3699186432 := rfl
  obtain rfl := run_buf W hq (by omega) a4
  obtain ⟨c1, c2⟩ := run_sm (.inr rfl) (x := rowAt (wp t)) (z := z) (by unfold rowAt; omega) a5 W
  subst hz
  exact ⟨q, hq, o, ld, u0, u1, o1, o2, a7, c1, c2⟩

/-- **A copy into a warp's place**: its issue, its reading of a rank's row, its writing of the place, its signal. -/
theorem in_events (TN : ToldAll W) {t : Thread k} {i j : Nat} {e0 : W.E} {y : Ev Loc} (hpc : W.pc t i = 680) (he : W.H.ev e0 = .own t (t, i) j y) :
    j = 0 ∧ y = .issue .bulkMb ∧ (∀ {e : W.E} {j' : Nat} {y' : Ev Loc}, W.H.ev e = .own t (t, i) j' y' → e = e0) ∧ ∃ (q o : Nat) (ld : List Loc) (r w : W.E) (u0 u1 : Val), q < 8 ∧ At.token ≤ o ∧ o + 7168 ≤ At.scale ∧ W.H.ev r = .unit e0 ⟨bufRun k q o 7168, .read .weak (.feed .src) u0⟩ ∧ W.H.ev w = .unit e0 ⟨ld, .copy r⟩ ∧
      (∀ l ∈ ld, ∃ o, l = sm k t.1 o ∧ rowAt (wp t) ≤ o ∧ o < rowAt (wp t) + 7168) ∧ (∀ o, rowAt (wp t) ≤ o → o < rowAt (wp t) + 7168 → sm k t.1 o ∈ ld) ∧
      (∀ {e : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit e0 b → e = r ∨ e = w ∨ b = .signal (mb k t.1 (rowMb (wp t))) (.mb 0 (-7168)) u1) ∧
      ∀ {e e' : W.E} {v v' : Val}, W.H.ev e = .unit e0 (.signal (mb k t.1 (rowMb (wp t))) (.mb 0 (-7168)) v) → W.H.ev e' = .unit e0 (.signal (mb k t.1 (rowMb (wp t))) (.mb 0 (-7168)) v') → e = e' := by
  have hi := ev_lt he
  obtain ⟨q, hq, o, ld, u0, u1, o1, o2, a7, c1, c2⟩ := in_rec TN hi (past_of he) hpc (valid_ev TN he)
  obtain ⟨b1, b2, b0, ⟨r, w, b', b3, b4, rfl, b5⟩, b6⟩ := bytes_events ((List.getElem?_eq_getElem hi).trans (congrArg some a7)) (m := mb k t.1 (rowMb (wp t))) (u1 := u1) (fun a ha => by cases ha; rfl) he
  exact ⟨b1, b2, b0, q, o, ld, r, w, u0, u1, hq, o1, o2, b3, b4, c1, c2, fun {e b} h => (b5 h).imp id (Or.imp id And.right), b6⟩

/-- What a copy out of a warp's place records. -/
theorem out_rec {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 757) (hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ ls u0, (W.runs t)[i] = ⟨[[.issue .bulkGroup]], [[⟨ls, .read .weak (.feed .src) u0⟩, ⟨bufRun k k.r (391748352 + 7168 * (W.place t i % 122880)) 7168, .copy 0⟩] ++ (none : Option (Access Loc Nat .unit)).toList]⟩ ∧
      (∀ l ∈ ls, ∃ o, l = sm k t.1 o ∧ rowAt (wp t) ≤ o ∧ o < rowAt (wp t) + 7168) ∧ ∀ o, rowAt (wp t) ≤ o → o < rowAt (wp t) + 7168 → sm k t.1 o ∈ ls := by
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨hl, h1, h2⟩ := line757
  have hw := pull_warp hi hp (by omega)
  have hsm : smBytes = 229764 := rfl
  have v1 := to_at hi hp hpc
  have v2 := val hi hp hpc (by omega) _ _ h2 (fun _ => rfl)
  have v3 := val hi hp hpc (by omega) _ _ h1 (fun _ => rfl)
  obtain ⟨z, hz⟩ : ∃ z, z = 7168 := ⟨_, rfl⟩
  rw [← hz] at v2
  obtain ⟨ls, ld, u0, a4, a5, a7⟩ := N0.rec_bytes_grp ((congrArg line hpc).trans hl) hv v2 (by omega) v1 v3
  rw [sa_adr] at a4
  have hs' : At.size = 3699186432 := rfl
  have hm := Nat.mod_lt (W.place t i) (show 0 < 122880 by decide)
  obtain rfl := run_buf W W.set.gpu (by omega) a5
  obtain ⟨c1, c2⟩ := run_sm (.inl rfl) (x := rowAt (wp t)) (z := z) (by unfold rowAt; omega) a4 W
  subst hz
  exact ⟨ls, u0, a7, c1, c2⟩

/-- **A copy out of a warp's place**: its issue, its reading of the place, its writing of the turn's place in the ring. -/
theorem out_events (TN : ToldAll W) {t : Thread k} {i j : Nat} {e0 : W.E} {y : Ev Loc} (hpc : W.pc t i = 757) (he : W.H.ev e0 = .own t (t, i) j y) :
    j = 0 ∧ y = .issue .bulkGroup ∧ (∀ {e : W.E} {j' : Nat} {y' : Ev Loc}, W.H.ev e = .own t (t, i) j' y' → e = e0) ∧ ∃ (ls : List Loc) (r w : W.E) (u0 : Val), W.H.ev r = .unit e0 ⟨ls, .read .weak (.feed .src) u0⟩ ∧ W.H.ev w = .unit e0 ⟨bufRun k k.r (391748352 + 7168 * (W.place t i % 122880)) 7168, .copy r⟩ ∧
      (∀ l ∈ ls, ∃ o, l = sm k t.1 o ∧ rowAt (wp t) ≤ o ∧ o < rowAt (wp t) + 7168) ∧ (∀ o, rowAt (wp t) ≤ o → o < rowAt (wp t) + 7168 → sm k t.1 o ∈ ls) ∧
      ∀ {e : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit e0 b → e = r ∨ e = w := by
  have hi := ev_lt he
  obtain ⟨ls, u0, a7, c1, c2⟩ := out_rec hi (past_of he) hpc (valid_ev TN he)
  obtain ⟨b1, b2, b0, ⟨r, w, b', b3, b4, rfl, b5⟩, b6⟩ := bytes_events ((List.getElem?_eq_getElem hi).trans (congrArg some a7)) (m := []) (z := 0) (u1 := u0) (fun a ha => by cases ha) he
  exact ⟨b1, b2, b0, ls, r, w, u0, b3, b4, c1, c2, fun {e b} h => (b5 h).imp id fun h => h.elim id fun h => absurd h.1 (by simp)⟩
end World
end Lachesis.MegaMoeEightGpus
