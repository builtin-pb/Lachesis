import Kernels.MegaMoeEightGpus.BufAt
import Kernels.MegaMoeEightGpus.Hits
import Kernels.MegaMoeEightGpus.Init
import Kernels.MegaMoeEightGpus.OrderTouch
import Kernels.MegaMoeEightGpus.Parts
import Kernels.MegaMoeEightGpus.RanksRun

/-! # What a line of one access records, and which bytes of the ranks' buffers it names -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-! ## Kinds of lines -/

namespace Nx
variable {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s')
include N
/-- An atomic update: what it records, and what it gives. -/
theorem rec_atom {sem : Strength (Rd × Wr)} {sp : Win} {w x v : Nat} {o : AtomOp} {a : Src Nat} {srcs : List (Src Nat)} {l : List Loc} {xs : List Nat} (hl : line s.pc = (none, .atom sem sp w o x a srcs)) (ha : s.val e a = some v) (hb : e.bytes sp w w v = some l) (hx : srcs.mapM (s.val e) = some xs) (hn : xs.length = o.arity) :
    ∃ (u : Val) (pk : Nat), r = ⟨[[.acc ⟨l, .rmw sem (.atom o (xs.map (· % 2 ^ (8 * w))) w) (some .ret) u⟩]], []⟩ ∧ s'.regs x = some (u.loaded w pk) := by
  have hn' : (xs.map (· % 2 ^ (8 * w))).length = o.arity := by rw [List.length_map]; exact hn
  have step : ∀ told pick, (Instr.atom sem sp w o x a srcs).step e s told pick = some (⟨[[.acc ⟨l, .rmw sem (.atom o (xs.map (· % 2 ^ (8 * w))) w) (some .ret) (told.own 0)⟩]], []⟩, (s.set x ((told.own 0).loaded w (pick.num 0))).adv) := fun told pick => by
    simp only [Instr.step, ha, hb, hx, hn', guard, Option.bind_eq_bind, Option.bind_some, ite_true, Option.pure_def]
  have hv := N.takes (N.valid_of hl (step ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all))
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  rw [step] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨told.own 0, pick.num 0, h1.symm, by rw [← h2]; simp [TState.adv, TState.set]⟩
/-- A store of one word. -/
theorem rec_st1 {sem : Strength Wr} {sp : Win} {w v y : Nat} {a x : Src Nat} {l : List Loc} (hl : line s.pc = (none, .st sem sp w a [x])) (ha : s.val e a = some v) (hb : e.bytes sp w w v = some l) (hx : s.val e x = some y) : r = ⟨[[.acc ⟨l, .write sem (y % 2 ^ (8 * w))⟩]], []⟩ := by
  have he : e.elems sp w [x].length v = some [l] := by rw [List.length_singleton, Env.elems_one, hb]; rfl
  have hy : [x].mapM (s.val e) = some [y] := by simp [hx]
  have step : ∀ told pick, (Instr.st sem sp w a [x]).step e s told pick = some (⟨[[.acc ⟨l, .write sem (y % 2 ^ (8 * w))⟩]], []⟩, s.adv) := fun told pick => by
    simp only [Instr.step, ha, he, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl
  have hv := N.takes (N.valid_of hl (step ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all))
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  rw [step] at h
  exact (Prod.mk.inj (Option.some.inj h)).1.symm
/-- A load of one word. -/
theorem rec_ld1 {sem : Strength Rd} {sp : Win} {w v x : Nat} {a : Src Nat} {l : List Loc} (hl : line s.pc = (none, .ld sem sp w [x] a)) (ha : s.val e a = some v) (hb : e.bytes sp w w v = some l) : ∃ (u : Val) (pk : Nat), r = ⟨[[.acc ⟨l, .read sem .ret u⟩]], []⟩ ∧ s'.regs x = some (u.loaded w pk) := by
  have he : e.elems sp w [x].length v = some [l] := by rw [List.length_singleton, Env.elems_one, hb]; rfl
  have hv : Valid e s r s' := by
    obtain ⟨q, hq⟩ : ∃ q, (Instr.ld sem sp w [x] a).step e s ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := bind_ex ha (bind_ex he ⟨_, rfl⟩)
    exact N.takes (N.valid_of hl hq)
  obtain ⟨v', ls, u, pk, g1, g2, g3, g4⟩ := N.rec_ld hl hv
  rw [ha] at g1; cases g1
  rw [he] at g2; cases g2
  refine ⟨u 0, pk 0, g3, ?_⟩
  rw [g4]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, TState.adv, set_regs, ite_true]
/-- An update of one word that gives nothing. -/
theorem rec_red1 {sem : Strength (Rd × Wr)} {sp : Win} {w v y : Nat} {o : AluOp} {a x : Src Nat} {l : List Loc} (hl : line s.pc = (none, .red sem sp w 1 (.alu o) a [x])) (ho : (AtomOp.alu o).arity = 1) (ha : s.val e a = some v) (hb : e.bytes sp w w v = some l) (hx : s.val e x = some y) :
    ∃ u, r = ⟨[[.acc ⟨l, .rmw sem (.atom (.alu o) [y % 2 ^ (8 * w)] w) none u⟩]], []⟩ := by
  have he : e.elems sp w 1 v = some [l] := by rw [Env.elems_one, hb]; rfl
  have hy : [x].mapM (s.val e) = some [y] := by simp [hx]
  have step : ∀ told pick, (Instr.red sem sp w 1 (.alu o) a [x]).step e s told pick = some (⟨[[.acc ⟨l, .rmw sem (.atom (.alu o) [y % 2 ^ (8 * w)] w) none (told.own 0)⟩]], []⟩, s.adv) := fun told pick => by
    simp only [Instr.step, ha, he, hy, ho, guard, List.length_singleton, Option.bind_eq_bind, Option.bind_some, ite_true, Option.pure_def, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, bits, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  have hv := N.takes (N.valid_of hl (step ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all))
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  rw [step] at h
  exact ⟨_, (Prod.mk.inj (Option.some.inj h)).1.symm⟩
end Nx

/-! ## Bytes of the ranks' buffers, as the launch names them -/

/-- The `w` bytes from `o` of rank `q`'s buffer, as the launch names them: its first eight allocations are the ranks' buffers. -/
def bytesOf (k : Job) (q o w : Nat) : List Loc := (List.range w).map fun b => k.own (.heap q (o + b))

namespace Setup
variable (h : Setup k C) (t : Thread k)
include h
theorem rows_le : k.rows ≤ 2048 := by have := h.host.rows; omega
theorem alloc_buf {q : Nat} (hq : q < 8) : ∃ A, k.ℓ.allocs[q]? = some A ∧ A.base = C.buffer k.r q ∧ A.size = At.size := by
  have h1 := congrArg (·[q]?) h.host.tensors
  have h2 := h.host.buffers q hq
  simp only [List.getElem?_map] at h1
  rw [List.getElem?_append_left (by simpa using hq), List.getElem?_replicate, ite_eq_left (by omega)] at h1
  obtain ⟨A, h3, h4⟩ := Option.map_eq_some_iff.1 h1
  refine ⟨A, h3, ?_, h4⟩
  unfold base at h2
  rw [h3] at h2; exact h2
/-- A buffer lies in the 64-bit space, at a multiple of 128. -/
theorem buf_low {q : Nat} (hq : q < 8) : C.buffer k.r q + At.size ≤ 2 ^ 64 ∧ 128 ∣ C.buffer k.r q := by
  obtain ⟨A, h1, h2, h3⟩ := h.alloc_buf hq
  have := h.admits.below A (List.mem_of_getElem? h1)
  refine ⟨by omega, ?_⟩
  obtain ⟨_, hc, -⟩ := h.all
  exact hc.mapped _ h.gpu _ hq
theorem bytes_buf {q o w : Nat} (hq : q < 8) (ho : o + w ≤ At.size) (h0 : 0 < w) (hw : w ∣ 128) (ha : o % w = 0) : (env k t).bytes (.sp .global) w w (C.buffer k.r q + o) = some (bytesOf k q o w) := by
  obtain ⟨A, h1, h2, h3⟩ := h.alloc_buf hq
  obtain ⟨-, -, -, -, -, -, -, -, hdis, -⟩ := h.admits
  have h4 := (h.buf_low hq).2
  rw [← h2] at h4 ⊢
  rw [← h3] at ho
  have dis (b : Nat) (B : Alloc) (hB : k.ℓ.allocs[b]? = some B) (hne : b ≠ q) := hdis b q B A hB h1 hne
  have loc {al o'} (h1' : o' + al ≤ A.size) (h2 : (A.base + o') % al = 0) (h3 : 0 < al) : k.ℓ.allocLoc al (A.base + o') = some (.heap q o') := by
    rw [allocLoc_eq k.ℓ h1 (by omega) (by omega) h2 h3 dis]; congr 2; omega
  have hal : (A.base + o) % w = 0 := by
    obtain ⟨a, ha'⟩ := hw.trans h4
    rw [ha', Nat.mul_add_mod]; exact ha
  simp only [Env.bytes, h.global t, loc ho hal h0, Option.map_some, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_all fun b hb => ?_
  rw [List.mem_range] at hb
  rw [Nat.add_assoc, loc (by omega) (Nat.mod_one _) Nat.one_pos]; rfl
/-- They are the bytes of the rank's memory. -/
theorem fp_buf {q o w : Nat} (hq : q < 8) : (bytesOf k q o w).map (byteOf k.S) = wordAt q o w := by
  unfold bytesOf wordAt
  rw [List.map_map]
  refine List.map_congr_left fun b _ => ?_
  have e : k.g.memory q = q := by rw [h.host.memories q (by omega), ite_eq_left hq]
  show byteOf k.S (some k.κ.val, .heap q (o + b)) = _
  rw [byteOf_heap]; exact congrArg (fun m => ((none, .heap m (o + b)) : Loc)) e
end Setup

namespace World
theorem fp_acc {e : W.E} {t : Thread k} {r : k.Th × Nat} {j : Nat} {b : Access Loc Empty .thread} (h : W.H.ev e = .own t r j (.acc b)) : W.H.fp e = b.fp.map (byteOf k.S) := by
  simp only [Exec.fp, h, Ev.fp]; rfl
theorem fp_word {e : W.E} {t : Thread k} {r : k.Th × Nat} {j q o w : Nat} {op : Op Empty .thread} (hq : q < 8) (h : W.H.ev e = .own t r j (.acc ⟨bytesOf k q o w, op⟩)) : W.H.fp e = wordAt q o w := (fp_acc h).trans (W.set.fp_buf hq)
theorem tid_num {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : W.ρ t i 1 = t.2.val ∧ W.ρ t i 3 = t.1.val := by
  obtain ⟨-, h1, h2⟩ := (W.way t).inv hi
  constructor <;> rw [h2 _ (by decide)] <;> change ((env k t).start.regs _).getD 0 = _ <;> rw [W.set.initial t] <;> rfl
theorem wp_num {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 24 ≤ W.pc t i ∧ W.pc t i < 6503) : W.ρ t i 284 = wp t ∧ W.ρ t i 4 = rk t * 2 ^ 24 := ⟨(fit hi hp h).1.base 284 rfl, (fit hi hp h).1.base 4 rfl⟩

/-- An event's record is among its thread's. -/
theorem ev_len {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (h : W.H.ev e = .own t (t, i) j y) : i < (W.runs t).length := by
  obtain ⟨_, _, _, h1, h2, -⟩ := own_pos h; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
theorem rec_one {t : Thread k} {i j : Nat} {y y' : Ev Loc} {e : W.E} {rc : Rec} (h : W.H.ev e = .own t (t, i) j y) (hr : (W.runs t)[i]? = some rc) (h1 : rc.own = [[y']]) : j = 0 ∧ y = y' := by
  obtain ⟨_, n, rc', q1, q2, q3⟩ := own_pos h
  cases q1
  obtain rfl := Option.some.inj (hr.symm.trans q2)
  rw [h1] at q3
  obtain ⟨st, q4, q5⟩ := Option.bind_eq_some_iff.1 q3
  have q6 := List.mem_singleton.1 (List.mem_of_getElem? q4)
  have := (List.getElem?_eq_some_iff.1 q4).1
  rw [q6] at q5
  exact ⟨by simpa using this, List.mem_singleton.1 (List.mem_of_getElem? q5)⟩
/-- What a thread has done of a line with one event. -/
theorem there {t : Thread k} {i : Nat} {y : Ev Loc} (hi : i < (W.runs t).length) (hd : W.Done t i) (h : (W.runs t)[i] = ⟨[[y]], []⟩) : ∃ e, W.H.ev e = .own t (t, i) 0 y :=
  hd ((own_of (runs := W.X.all) (List.getElem?_eq_getElem hi)).2 (by rw [h]; rfl) : ownAt W.X.all t i 0 0 = some _)
/-- Two accesses of the same bytes have them by one address. -/
theorem same_addr {a b : W.E} {t u : k.Th} {r r' : k.Th × Nat} {j j' : Nat} {fp : List Loc} {x y : Op Empty .thread} (ha : W.H.ev a = .own t r j (.acc ⟨fp, x⟩)) (hb : W.H.ev b = .own u r' j' (.acc ⟨fp, y⟩)) : W.H.address a = W.H.address b := by simp [Exec.address, ha, hb, Ev.fp]
/-- An event of a record that has one event is that. -/
theorem own_event {t : Thread k} {i : Nat} {w : W.E} {b : Access Loc Empty .thread} (hi : i < (W.runs t).length) (hw : W.Of w t i) (hrc : (W.runs t)[i] = ⟨[[.acc b]], []⟩) : W.H.ev w = .own t (t, i) 0 (.acc b) := by
  obtain ⟨e0, j0, y0, he0, h4⟩ := hw
  have hr := List.getElem?_eq_getElem hi
  rcases h4 with rfl | h4
  · obtain ⟨rfl, rfl⟩ := rec_one he0 hr (by rw [hrc]); exact he0
  · exfalso
    obtain ⟨b', hb⟩ := unitOf_some h4
    obtain ⟨t', n, u', j', rc', b0, x', q1, q2, q3, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, he0⟩)
    rw [he0] at q3; cases q3
    obtain rfl := Option.some.inj (hr.symm.trans q1)
    rw [hrc] at q2; simp at q2
end World
end Lachesis.MegaMoeEightGpus
