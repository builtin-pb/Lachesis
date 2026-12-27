import Kernels.GatedDelta.TruthHeard
import Kernels.GatedDelta.TruthRead

/-! # What the allocation's answer is

Its bytes are read only behind barrier 1, where warp 4 has written them, and all that the allocation writes there is zero. -/

namespace Lachesis.GatedDelta
open Front Flow Warp Exec

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

/-- Lines that do not load from shared memory. -/
def off : Instr Nat → Bool
  | .ld _ w _ _ _ => !wet w
  | .st .. | .arrive .. | .mbInit .. | .waitLoop .. | .cpBulk .. | .cpAsync .. | .cpArrive .. => true
  | i => arid i

theorem off_step {e : Env Nat Loc} {s : State} {u : Told} {v : Pick} {sem w c ds a} (ht : wet w = false) :
    Instr.step (dryEnv e) s u v (.ld sem w c ds a) = Instr.step e s u v (.ld sem w c ds a) := by
  rcases w with _ | w | _ <;> first | rfl | (cases w <;> first | rfl | cases ht) | cases ht

/-- A plain read of a handle is no access of the record. -/
def Dull (r : Rec) : Prop := ∀ st ∈ r.own, ∀ c v, (Ev.acc ⟨handle c, .read .weak .ret v⟩ : Ev Loc) ∉ st

theorem held_handle (c : Nat) : sm c 560 ∈ handle c ∧ Held (sm c 560) := ⟨List.mem_map.2 ⟨0, by decide, rfl⟩, c, 560, rfl, by omega, by omega⟩

theorem off_dull (h : Setup k d) {t : Thread k} {s z : State} {u : Told} {v : Pick} {i : Instr Nat} {r : Rec} (hf : fits i = true) (ht : off i = true)
    (hs : Instr.step (env k d t) s u v i = some (r, z)) : Dull r := by
  have np : d.paired = false := by rw [h.program]; rfl
  have hpr := env_pair np t
  have go : Instr.step (dryEnv (env k d t)) s u v i = some (r, z) → Dull r := by
    intro hs
    obtain ⟨hu, pre, sync, post, he, hsy, hpre, hpost⟩ := instr_fp (env := dryEnv (env k d t)) (by exact hpr) hs (by rfl)
    have no : ∀ {l}, (∀ c o, l ≠ sm c o) → ¬Held l := fun h ⟨c, o, e, _⟩ => h c o e
    have place : ∀ {w l}, Placed (dryEnv (env k d t)) i w l → ¬Held l := by
      rintro w l (⟨w, al, n, hl, hw⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | hl | hl)
      · simp only [dryEnv] at hl
        cases hw : wet w <;> rw [hw] at hl
        · intro hh
          rcases held_at h hl hh with rfl | ⟨rfl | rfl, -⟩ <;> cases hw
        · cases hl
      · exact no fun _ _ h => by cases h
      · exact no fun _ _ h => by cases h
      · obtain ⟨_, _, rfl⟩ := KLaunch.env_alloc (t := t.2.val) hl; exact no fun _ _ h => by cases h
      · obtain rfl : l = .wg t.1 (t.2 / 128) := (Option.some.inj hl).symm; exact no fun _ _ h => by cases h
    have hb : ∀ {sy la : Bool} {c v}, ¬Beside (Placed (dryEnv (env k d t)) i) (dryEnv (env k d t)) s (i.maskAt (dryEnv (env k d t)) s) sy la (.acc ⟨handle c, .read .weak .ret v⟩) := by
      rintro sy la c v (hb | ⟨-, -, hfp, -⟩)
      · exact place (hb _ (held_handle c).1) (held_handle c).2
      · have := (held_handle c).1; rw [show handle c = _ from hfp, List.mem_singleton] at this; cases this
    intro st hst c v hbs
    rw [he, List.mem_append, List.mem_append] at hst
    rcases hst with (hst | hst) | hst
    · exact hb (hpre st hst _ hbs)
    · rcases hsy with rfl | ⟨x, ord, told, rfl⟩
      · simp at hst
      · simp only [syncEvs, meetEv, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl <;> simp at hbs
    · exact hb (hpost st hst _ hbs)
  by_cases ha : arid i = true
  · exact go (by rw [arid_step hf ha]; exact hs)
  by_cases hl : ∃ sem w c ds a, i = .ld sem w c ds a
  · obtain ⟨sem, w, c, ds, a, rfl⟩ := hl
    exact go (by rw [off_step (by simpa [off] using ht)]; exact hs)
  clear go hpr np
  cases i <;> first | exact absurd ht ha | exact (hl ⟨_, _, _, _, _, rfl⟩).elim | skip
  case st sem w n a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨x, hx, ls, hl, _, -, rfl, -⟩ := hs
    intro st hst c v hb
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨_, -, hb⟩ := List.mem_map.1 hb; simp at hb
  case arrive sem w dd a n tx =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨x, hx, l, hl, _, -, _, -, _, -, rfl, -⟩ := hs
    intro st hst c v hb
    simp at hst; subst hst; simp at hb
  case waitLoop =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, rfl, -⟩ := hs
    intro st hst c v hb
    simp at hst; rcases hst with rfl | rfl <;> simp at hb
  case mbInit a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨x, hx, l, hl, _, -, _, -, rfl, -⟩ := hs
    intro st hst c v hb
    simp at hst; subst hst; simp at hb
  case cpAsync a src w n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hs
    obtain ⟨_, -, _, -, x, hx, ld, hld, _, -, hs⟩ := hs
    split at hs
    all_goals
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq, exists_eq_left'] at hs
      first | obtain ⟨rfl, -⟩ := hs | obtain ⟨ls, hls, rfl, -⟩ := hs
      intro st hst c v hb
      simp at hst; subst hst; simp at hb
  case cpArrive inc a =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨x, hx, l, hl, rfl, -⟩ := hs
    intro st hst c v hb
    cases inc <;> simp at hst
    · subst hst; simp at hb
    · rcases hst with rfl | rfl <;> simp at hb
  case cpBulk dw sw dst src sz mb cm g =>
    intro st hst c v hb
    obtain ⟨⟨rest, own, hf⟩, -⟩ := cpBulk_own hs
    rw [own] at hst
    rcases List.mem_cons.1 hst with rfl | hst
    · obtain ⟨_, -, hb⟩ := List.mem_map.1 hb; cases hb
    · rw [hf st hst, List.mem_singleton] at hb; cases hb

/-- The lines behind barrier 1, and the ways to them. -/
def behindN : List (Nat × Nat) := [(367, 2130), (2148, 3891), (3896, 4599), (4608, 5305)]
theorem behindN_closed : closed behindN [(366, 367), (2147, 2148), (3895, 3896), (4607, 4608)] = true := by decide +kernel
theorem offs : (List.range Site.length).all (fun p => inS behindN p || Nat.beq p 2145 || off (line p).2) = true := by decide +kernel

namespace History
variable {H : History k d} {t u : Thread k} {n i j p : Nat} {r s : Rec} {v : Val}

/-- Who reads the handle is behind the barrier. -/
theorem read_behind {e : H.E} {c : Nat} (he : H.X.ev e = .own t (t, i) p (.acc ⟨handle c, .read .weak .ret v⟩)) : inS behindN (H.st t i).pc = true := by
  obtain ⟨i', j, h0, hx⟩ := H.own he
  cases h0
  obtain ⟨r, hr, hx⟩ := Option.bind_eq_some_iff.1 hx
  obtain ⟨st, hst, hj⟩ := bind_getElem_mem hx
  have hlt := (H.st_tape t).lt H.setup hr
  have h := List.all_eq_true.1 offs _ (List.mem_range.2 hlt)
  simp only [Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with (h | h) | h
  · exact h
  · exfalso
    obtain ⟨u, v', cs, hrec, -⟩ := alloc_form hr (H.past_of he) h
    rw [hrec] at hst
    have hj := List.mem_of_getElem? hj
    have hst := List.mem_of_getElem? hst
    unfold Tree.meetRecord at hst
    split at hst
    · by_cases e : ln t = 0 <;> simp [Tree.allocTail, Tree.met, e] at hst
      · rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hj
      · rcases hst with rfl | rfl | rfl <;> simp at hj
    · simp at hst; rcases hst with rfl | rfl <;> simp at hj
  · exfalso
    obtain ⟨u, v', hs⟩ := steps hr (by rintro rfl; simp at hst) (by rintro rfl; rcases p with _ | p <;> simp at hst; subst hst; rcases j with _ | j <;> simp at hj)
    exact off_dull H.setup (line_is hlt).fits h hs st (List.mem_of_getElem? hst) c v (List.mem_of_getElem? hj)

/-- It has passed the barrier. -/
theorem passed (hi : i ≤ (H.runs t).length) (h : inS behindN (H.st t i).pc = true) (hlt : (H.st t i).pc < Site.length) : ∃ j < i, ((H.st t j).pc, Bar.alloc) ∈ barLines := by
  refine (H.st_tape t).hold H.setup behindN_closed [] [] rfl hi (fun _ => ∃ j < i, ((H.st t j).pc, Bar.alloc) ∈ barLines) (fun _ h => h) (fun h => by simp [inS, behindN] at h)
    (fun {i' r} hi hr hx => ⟨i', hi, ?_⟩) (fun _ _ h => by cases h) le_rfl hlt h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx | hx | hx <;> rw [hx.1] <;> decide

/-- Warp 4 allocates before the barrier. -/
theorem allocates (hw : wp u = 4) (hj : j ≤ (H.runs u).length) (past : H.Past u j) (hp : (H.st u j).pc = 2147) : ∃ m < j, (H.st u m).pc = 2145 := by
  have K := (hw ▸ kw hj past : H.Known u j [(101, 4)]).alu hj 2142 rfl (by decide +kernel) rfl (by decide +kernel)
  have hlen : Site.length = 7598 := by decide
  refine (H.st_tape u).hold H.setup (I := [(2146, 2147)]) (X := [(2145, 2146), (2143, 2146)]) (by decide +kernel) [] [] rfl hj (fun _ => ∃ m < j, (H.st u m).pc = 2145) (fun _ h => h) (fun h => by simp [inS] at h)
    (fun {i' r} hi hr hx => ?_) (fun _ _ h => by cases h) le_rfl (by omega) (by rw [hp]; rfl)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · exact ⟨i', hi, hx.1⟩
  · exfalso
    have := (branch hr hx.1 rfl (K.get hi.le hx.1 2307 rfl (by decide +kernel))).1
    rw [hx.2] at this; revert this; decide +kernel

/-- **What the allocation answers** is zero. -/
theorem granted {e : H.E} (he : H.X.ev e = .own t (t, i) p (.acc ⟨handle t.1, .read .weak .ret v⟩)) (well : ∀ j < i, ∀ r, (H.runs t)[j]? = some r → (∃ l o ins, MeetR r l o ins) → r.fails = false) : ∀ n, v.loaded 4 n = 0 := by
  have past := H.past_of he
  obtain ⟨i', _, h0, hx⟩ := H.own he
  cases h0
  obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.1 hx
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨j, hj, hb⟩ := passed hi.le (read_behind he) ((H.st_tape t).lt H.setup hr)
  -- the reader's wait
  have hrj := List.getElem?_eq_getElem (l := H.runs t) (i := j) (by omega)
  obtain ⟨w, hrec⟩ := cta_form hrj (bar_lines1 _ hb)
  have ok := well j hj _ hrj ⟨_, _, _, 0, 0, by rw [hrec]; exact Tree.meetRecord_offer ..⟩
  rw [hrec] at ok
  obtain ⟨b, hb⟩ := past j hj j le_rfl (p := 3) (q := 0) (z := waiting t.1 .alloc (w.own 2) (w.own 3)) (by rw [own_at hrj, hrec, (Tree.meetRecord_ok ok).2.2.2]; rfl)
  -- the writer
  have htid := H.setup.nthreads
  let u : Thread k := (t.1, ⟨128, by omega⟩)
  have hw : wp u = 4 := by show (128 : Nat) / 32 = 4; rfl
  obtain ⟨j', a, w', g1, g2, g3, g4, sync⟩ := bar_heard hb (u := u) rfl (by omega)
  have g5 : (H.st u j').pc = 2147 := by have := at_gate g1.le g2 le_rfl g3; omega
  obtain ⟨m, hm, g6⟩ := allocates hw g1.le g2 g5
  have hrm := List.getElem?_eq_getElem (l := H.runs u) (i := m) (by omega)
  have good := gate_good hw hrm (g2 m hm) (by omega) (by rw [g6]; rfl)
  obtain ⟨u0, v0, cs, hrec', hz⟩ := alloc_form hrm (g2.mono hm.le) g6
  rw [hrec'] at good
  have hl0 : ln u = 0 := by show (128 : Nat) % 32 = 0; rfl
  obtain ⟨x, hx⟩ := g2 m hm m le_rfl (p := 4) (q := 0) (z := .acc ⟨handle t.1, .write .weak (32 * v0.num 0)⟩) (by rw [own_at hrm, hrec', (Tree.meetRecord_ok good).2.2.2, Tree.allocTail]; dsimp only; rw [ite_eq_left hl0]; rfl)
  have cause : H.X.Cause x e := LemSync.sync_cause H.ok (CausalPo.ordinary (H.po hx g4 (.inl hm)) (by simp [Exec.tcgen05, hx]) (by simp [Exec.tcgen05, g4])) sync (not_restrictedFence_acc g4) (not_restrictedFence_acc hb)
    (CausalPo.ordinary (H.po hb he (.inl hj)) (by simp [Exec.tcgen05, hb]) (by simp [Exec.tcgen05, he])) (by simp [Exec.proxy, hx]) (by simp [Exec.proxy, he])
  have xl : ∀ l ∈ handle t.1, H.X.In x l := fun l hl => by simpa [Exec.In, Exec.fp, hx, Ev.fp] using hl
  have len : ∀ c, (handle c).length = 4 := fun c => by simp [handle]
  have e0 : H.X.rv e = .num 0 := by
    refine read_bytes H.ok.wf (by simp [Exec.Reads, acc?, he, Op.reads]) (ls := handle t.1) (by simp [Exec.fp, he, Ev.fp]) (fun l hl => ?_) (by simp [handle]) (by rw [len]; decide) fun q l y hq hy => ?_
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hl
      rw [H.graph.space]; rfl
    have hl := List.mem_of_getElem? hq
    have wy := H.ok.wf.rf_wf _ _ _ hy
    have hyi : ¬H.X.IsInit y := fun hi => by
      obtain rfl := hides hy (xl l hl) (by simp [Exec.Writes, acc?, hx, Op.writes]) cause (by rintro rfl; rw [hx] at he; simp at he) (.inl hi)
      exact not_init_own hx hi
    obtain ⟨t', i', r', f1, f2, f3, f4⟩ := held_writer wy.1 hyi wy.2.2.1 (held_iff hl)
    obtain ⟨u1, v1, cs', hrec1, hz1⟩ := alloc_form f1 f2 f3
    have key : ∀ {m1 j1 : Nat} {b1 : Access Loc Empty .thread}, (r'.own[m1]?).bind (·[j1]?) = some (Ev.acc b1) → l ∈ b1.fp → b1.op.writes → b1 = ⟨handle t'.1, .write .weak (32 * v1.num 0)⟩ ∧ ln t' = 0 := by
      intro m1 j1 b1 h1 h2 h3
      have hh := held_iff hl
      have no : ∀ {l}, (∀ c o, l ≠ sm c o) → ¬Held l := fun h ⟨c, o, e, _⟩ => h c o e
      obtain ⟨st, hst, hj⟩ := bind_getElem_mem h1
      have hj := List.mem_of_getElem? hj
      have hst := List.mem_of_getElem? hst
      rw [hrec1] at hst
      unfold Tree.meetRecord at hst
      split at hst
      · by_cases e : ln t' = 0 <;> simp [Tree.allocTail, Tree.met, e] at hst
        · rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hj <;> subst hj
          · simp at h2; subst h2; exact (no (fun _ _ h => by cases h) hh).elim
          · cases h3
          · simp at h2; subst h2; exact (no (fun _ _ h => by cases h) hh).elim
          · exact ((hz1 e).2 _ h2 hh).elim
          · exact ⟨rfl, e⟩
          · simp at h2; subst h2; exact (no (fun _ _ h => by cases h) hh).elim
          · cases h3
        · rcases hst with rfl | rfl | rfl <;> simp at hj <;> subst hj
          · simp at h2; subst h2; exact (no (fun _ _ h => by cases h) hh).elim
          · cases h3
          · cases h3
      · simp at hst; rcases hst with rfl | rfl <;> simp at hj
    rcases f4 with ⟨m1, j1, b1, k1, k2, k3, k4⟩ | ⟨us, hus, -⟩
    · obtain ⟨rfl, l0⟩ := key k2 k3 k4
      obtain ⟨p1, hp1⟩ := List.mem_iff_getElem?.1 k3
      refine ⟨32 * v1.num 0, p1, by simp [Exec.wv, acc?, k1], by simpa [Exec.fp, k1, Ev.fp] using hp1, ?_⟩
      have lt : p1 < 4 := by rw [← len t'.1]; exact (List.getElem?_eq_some_iff.1 hp1).1
      obtain ⟨z, hz⟩ := Nat.dvd_of_mod_eq_zero (hz1 l0).1
      rw [hz]
      unfold bits
      rw [Nat.zero_div, Nat.zero_mod, show (2 : Nat) ^ 32 = 2 ^ (8 * p1) * (2 ^ (24 - 8 * p1) * 2 ^ 8) by rw [← pow_add, ← pow_add]; congr 1; omega, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)), Nat.mul_right_comm]
      exact Nat.mul_mod_left _ _
    · rw [hrec1] at hus
      unfold Tree.meetRecord at hus
      split at hus <;> simp at hus
  have : H.X.rv e = v := by simp [Exec.rv, acc?, he, Op.rv?]
  intro n
  rw [← this, e0]; rfl

end History
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.History.granted
