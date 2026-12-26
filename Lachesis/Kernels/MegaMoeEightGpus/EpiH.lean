import Kernels.MegaMoeEightGpus.EpiD
import Kernels.MegaMoeEightGpus.DataFetch
import Kernels.MegaMoeEightGpus.PlainH

/-! # A store to a rank's buffer, word by word

A line that stores some words at an address: the event that has a byte of a rank's buffer is of one of them, aligned, all in that buffer. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- **Rank `q`'s buffer has one address in the launch.** -/
theorem bytes_name (h : Setup k C) {q z n : Nat} (hq : q < 8) (h0 : 0 < n) : (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).host.address (bytesOf k q z n) = some (C.buffer k.r q) := by
  obtain ⟨A, h1, h2, -⟩ := buffer_alloc h hq
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold bytesOf
  rw [List.range_succ_eq_map, List.map_cons]
  refine (Launches.address_heap (S := k.S) (κ := k.κ.val) (g := k.g) (List.getElem?_eq_getElem k.κ.isLt) h.host.multi _).trans ?_
  rw [← h.host.buffers q hq, base, h1]; rfl

theorem word_in {B v n m j o S : Nat} (hB : 128 ∣ B) (hS : 128 ∣ S) (hv : v % n = 0) (hn : n ∣ 128) (h0 : 0 < n) (hj : j < n) (h : v + m * n + j = B + o) (ho : o < S) :
    ∃ z, v + m * n = B + z ∧ z % n = 0 ∧ z + n ≤ S ∧ z ≤ o ∧ o < z + n := by
  obtain ⟨b, rfl⟩ := hn.trans hB
  obtain ⟨s, rfl⟩ := hn.trans hS
  obtain ⟨x, rfl⟩ := Nat.dvd_of_mod_eq_zero hv
  have e : n * x + m * n = n * (x + m) := by rw [Nat.mul_add, Nat.mul_comm m n]
  rw [e] at h ⊢
  have h1 : b ≤ x + m := by
    by_contra hlt
    have := Nat.mul_le_mul_left n (show x + m + 1 ≤ b by omega)
    rw [Nat.mul_add] at this; omega
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le h1
  rw [hy, Nat.mul_add] at h ⊢
  have h2 : y < s := by
    by_contra hge
    have := Nat.mul_le_mul_left n (show s ≤ y by omega)
    omega
  have := Nat.mul_le_mul_left n (show y + 1 ≤ s by omega)
  rw [Nat.mul_add] at this
  exact ⟨n * y, rfl, Nat.mul_mod_right .., by omega, by omega, by omega⟩

/-- What a store's record has at a place, where a byte of it is of rank `q`'s buffer. -/
theorem st_at {t : Thread k} {i j c q o n : Nat} {b : Access Loc Empty .thread} {rc : Rec} {w : Win} {a : Src Nat} {xs : List (Src Nat)} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (h : (rc.own[j]?).bind (·[c]?) = some (.acc b)) (hw : w = .sp .global ∨ w = .generic) (hn : n * xs.length ∣ 16) (h0 : 0 < n)
    (hl : line (W.pc t i) = (none, .st .weak w n a xs)) (hq : q < 8) (hin : (none, .heap q o) ∈ b.fp.map k.byte) :
    j = 0 ∧ ∃ v, (W.st t i).val (env k t) a = some v ∧ ∃ z x, ∃ hm : c < xs.length, (W.st t i).val (env k t) xs[c] = some x ∧ v + c * n = C.buffer k.r q + z ∧ z ≤ o ∧ o < z + n ∧ z + n ≤ At.size ∧ b = ⟨bytesOf k q z n, .write .weak (x % 2 ^ (8 * n))⟩ := by
  have hg : glob w = true ∧ globW w = true := by rcases hw with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have c3 := h
  obtain ⟨told, pick, h⟩ := (W.nx hr).step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v, hv1, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨ls, h1, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨ys, h2, h⟩ := h
  have hrc := (Prod.mk.inj (Option.some.inj h)).1
  rw [← hrc] at c3
  cases j with
  | succ j => simp at c3
  | zero =>
  refine ⟨rfl, v, hv1, ?_⟩
  have c3 : ((ls.zip ys).map fun (l, x) => Ev.acc ⟨l, .write .weak (x % 2 ^ (8 * n))⟩)[c]? = some (.acc b) := c3
  rw [List.getElem?_map, Option.map_eq_some_iff] at c3
  obtain ⟨⟨l, x⟩, c4, c5⟩ := c3
  obtain ⟨c6, c7⟩ := List.getElem?_zip_eq_some.1 c4
  obtain rfl := Ev.acc.inj c5
  unfold Env.elems at h1
  replace h1 := bind_iff.1 h1; obtain ⟨_, h3, h1⟩ := h1
  have hal : v % (n * xs.length) = 0 := locate_al (t := t) W.set hg.1 hn (Option.isSome_iff_ne_none.2 (by simpa [guard] using h3))
  have hal : v % n = 0 := Nat.mod_eq_zero_of_dvd ((Dvd.intro _ rfl).trans (Nat.dvd_of_mod_eq_zero hal))
  have hn' : n ∣ 128 := (Dvd.intro _ rfl).trans (hn.trans (by decide))
  obtain ⟨hB1, hB2⟩ := W.set.buf_low hq
  obtain ⟨d1, d2⟩ := mapM_getElem? h1
  obtain ⟨m', d3, d4⟩ := Option.bind_eq_some_iff.1 ((d2 c).trans c6)
  obtain ⟨hm1, hm2⟩ := List.getElem?_eq_some_iff.1 d3
  have hm3 : c < xs.length := by simpa using hm1
  obtain rfl : m' = c := by rw [← hm2, List.getElem_range]
  -- the byte
  obtain ⟨l0, f1, f2⟩ := List.mem_map.1 hin
  obtain ⟨j', f3, f4⟩ := mapM_mem d4 l0 f1
  have f3 := List.mem_range.1 f3
  obtain ⟨a0, f5, -⟩ := named_heap (k := k) f2 (Odd.locate_kind W.set f4).1
  rw [f5] at f4 f2
  have f6 := (locate_heap f4).2
  have f7 := Addr.of f6
  rw [k.byte_heap] at f2
  rw [(Front.Loc.heap.inj (Prod.mk.inj f2).2).1] at f7
  obtain ⟨f8, f9⟩ := f7.buffer W.set hq
  obtain ⟨z, z1, z2, z3, z4, z5⟩ := word_in (S := At.size) hB2 (by decide) hal hn' h0 f3 f8 f9
  refine ⟨z, x, hm3, ?_, z1, z4, z5, z3, ?_⟩
  · obtain ⟨-, e2⟩ := mapM_getElem? h2
    have := e2 m'
    rw [c7, List.getElem?_eq_getElem hm3] at this; exact this
  · have hb : (env k t).bytes w n n (C.buffer k.r q + z) = some (bytesOf k q z n) := by
      rcases hw with rfl | rfl
      · exact W.set.bytes_buf t hq z3 h0 hn' z2
      · exact gen_bytes W t hq z3 h0 hn' z2
    unfold Env.bytes at hb
    obtain ⟨_, -, hb⟩ := bind_iff.1 hb
    rw [z1] at d4
    have : l = bytesOf k q z n := Option.some.inj (d4.symm.trans hb)
    rw [this]

/-- **The word that a store's event writes**, where a byte of it is of rank `q`'s buffer. -/
theorem st_word {e : W.E} {t : Thread k} {i j q o n : Nat} {b : Access Loc Empty .thread} {w : Win} {a : Src Nat} {xs : List (Src Nat)} (he : W.H.ev e = .own t (t, i) j (.acc b)) (hw : w = .sp .global ∨ w = .generic) (hn : n * xs.length ∣ 16) (h0 : 0 < n)
    (hl : line (W.pc t i) = (none, .st .weak w n a xs)) (hq : q < 8) (hin : W.H.In e (bufOf q o)) :
    j = 0 ∧ ∃ v, (W.st t i).val (env k t) a = some v ∧ ∃ m z x, ∃ hm : m < xs.length, (W.st t i).val (env k t) xs[m] = some x ∧ v + m * n = C.buffer k.r q + z ∧ z ≤ o ∧ o < z + n ∧ z + n ≤ At.size ∧ b = ⟨bytesOf k q z n, .write .weak (x % 2 ^ (8 * n))⟩ := by
  have hr := List.getElem?_eq_getElem (ev_len he)
  obtain ⟨i', c, rc, c1, c2, c3⟩ := own_pos he
  cases c1
  obtain ⟨g1, v, g2, z, x, hm, g3⟩ := st_at c2 (valid_of_ev he (by simp) c2) c3 hw hn h0 hl hq (by unfold Exec.In at hin; rw [W.fp_own he] at hin; exact hin)
  exact ⟨g1, v, g2, c, z, x, hm, g3⟩

/-- **Two events of one store that have one byte of a buffer are one.** -/
theorem st_one {e e' : W.E} {t : Thread k} {i j j' q o n : Nat} {b b' : Access Loc Empty .thread} {w : Win} {a : Src Nat} {xs : List (Src Nat)} (he : W.H.ev e = .own t (t, i) j (.acc b)) (he' : W.H.ev e' = .own t (t, i) j' (.acc b')) (hw : w = .sp .global ∨ w = .generic) (hn : n * xs.length ∣ 16) (h0 : 0 < n)
    (hl : line (W.pc t i) = (none, .st .weak w n a xs)) (hq : q < 8) (hin : W.H.In e (bufOf q o)) (hin' : W.H.In e' (bufOf q o)) : e = e' := by
  have hr := List.getElem?_eq_getElem (ev_len he)
  have hv := valid_of_ev he (by simp) hr
  obtain ⟨name, hi, h2⟩ := W.named
  obtain ⟨c1, c, h3, h4, h5⟩ := Prog.own_name h2 he
  obtain ⟨c1', c', h3', h4', h5'⟩ := Prog.own_name h2 he'
  cases h3; cases h3'
  rw [own_of hr] at h5 h5'
  unfold Exec.In at hin hin'
  rw [W.fp_own he] at hin; rw [W.fp_own he'] at hin'
  obtain ⟨rfl, v, g1, z, x, -, -, g2, g3, g4, -⟩ := st_at hr hv h5 hw hn h0 hl hq hin
  obtain ⟨rfl, v', g1', z', x', -, -, g2', g3', g4', -⟩ := st_at hr hv h5' hw hn h0 hl hq hin'
  obtain rfl := Option.some.inj (g1.symm.trans g1')
  obtain rfl : c = c' := by
    rcases Nat.lt_trichotomy c c' with h | h | h
    · have := Nat.mul_le_mul_right n (show c + 1 ≤ c' by omega); rw [Nat.add_mul] at this; omega
    · exact h
    · have := Nat.mul_le_mul_right n (show c' + 1 ≤ c by omega); rw [Nat.add_mul] at this; omega
  exact hi (h4.trans h4'.symm)
end Lachesis.MegaMoeEightGpus
