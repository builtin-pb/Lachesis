import Kernels.GatedDelta.TruthPair
import Kernels.GatedDelta.Parameters
import Kernels.GatedDelta.MeetHistory

/-! # What a lane's lines give it

Parameters are the launch's wherever their load is performed. A shuffle gives what the lane that it
names offered at the same count, and every offer is a value of its lane's own run. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {t t' : Thread k} (H : History k d) {i i' : Nat} {r r' : Rec}

theorem own_at {t : Thread k} {rs : Thread k → List Rec} (hr : (rs t)[i]? = some r) {p q : Nat} : ownAt rs t i p q = (r.own[p]?).bind (·[q]?) := by
  simp [ownAt, hr]

namespace History

theorem sent (hr : (H.runs t)[i]? = some r) {l o ins} (hx : MeetR r l o ins) :
    ∃ p q, ownAt H.runs t i p q = some (.meet l o ins) := by
  obtain ⟨p, q, hx⟩ := hx
  exact ⟨p, q, by rw [own_at hr]; exact hx⟩

theorem got {p q l o ins} (hx : ownAt H.runs t i p q = some (.meet l o ins)) : ∃ r, (H.runs t)[i]? = some r ∧ MeetR r l o ins := by
  obtain ⟨r, hr, hx⟩ := Option.bind_eq_some_iff.1 hx
  exact ⟨r, hr, p, q, hx⟩

/-- An offer is at the count of its lane, from its line, and at a line that checks it the operand's value. -/
theorem offer (hr : (H.runs t)[i]? = some r) {l o ins} (hx : MeetR r l o ins) :
    l = .meet t.1 (wp t) full (H.st t i).meets ∧ o.site = (H.st t i).pc ∧ (line (H.st t i).pc).2.mask = some (.imm full) ∧
      (checkedI (line (H.st t i).pc).2 = true → argOf (env k d t) (H.st t i) (line (H.st t i).pc).2 = some o.arg) := by
  have T := H.st_tape t
  have hc := T.fetch H.setup hr
  have hp := T.lt H.setup hr
  rcases T.next hr with hv | hn
  · obtain ⟨g', a', h4, F⟩ := stepFacts hv
    have e := Option.some.inj (hc.symm.trans h4)
    obtain ⟨h1, h2, h3, h5, h6, -⟩ := F.meet _ _ _ hx
    rw [e]
    have hm : a'.mask = some (.imm full) := by
      by_cases ht : together (H.st t i).pc = true
      · have := ((line_pair hp).1 ht).meets
        rw [e] at this
        rcases this with h | h
        · rw [h] at h1; cases h1
        · exact h.1
      · have := ((line_pair hp).2 (by simpa using ht)).mute
        rw [e] at this
        rw [this] at h1; cases h1
    refine ⟨?_, h5, hm, h6⟩
    rw [h3]
    have : a'.maskAt (env k d t) (H.st t i) = full := by simp only [Instr.maskAt, hm]; rfl
    rw [this]; rfl
  · rw [(hn.of_set hc (srcs_some (fun x => T.some_ H.setup hr (x := x)))).1] at hx
    obtain ⟨a, b, hx⟩ := hx
    rcases a with _ | a <;> rcases b with _ | b <;> simp at hx

/-- A lane has one offer at a count. -/
theorem once (hr : (H.runs t)[i]? = some r) (hr' : (H.runs t)[i']? = some r') {l o ins l' o' ins'} (hx : MeetR r l o ins) (hx' : MeetR r' l' o' ins')
    (hm : (H.st t i).meets = (H.st t i').meets) : i = i' := by
  have T := H.st_tape t
  have key : ∀ {i i' : Nat} {r r' : Rec} {l o ins}, (H.runs t)[i]? = some r → (H.runs t)[i']? = some r' → MeetR r l o ins → (H.st t i).meets = (H.st t i').meets → ¬i < i' := by
    intro i i' r r' l o ins hr hr' hx hm hlt
    have h1 := T.counts H.setup hr ⟨_, _, _, hx⟩
    have h2 := T.mono H.setup (i := i + 1) (j := i') hlt (List.getElem?_eq_some_iff.1 hr').1.le
    omega
  rcases lt_trichotomy i i' with h | h | h
  · exact (key hr hr' hx hm h).elim
  · exact h
  · exact (key hr' hr hx' hm.symm h).elim

/-- What a lane hears of another is that lane's offer at the same count. -/
theorem heard (hr : (H.runs t)[i]? = some r) {l o ins} (hx : MeetR r l o ins) {q : Fin 32} {o' : Offer} (hq : ins q = some o') :
    ∃ (u : Thread k) (j : Nat) (s : Rec) (l' : Loc) (ins' : Offers), u.1 = t.1 ∧ wp u = wp t ∧ (env k d u).lane = q ∧ (H.runs u)[j]? = some s ∧ MeetR s l' o' ins' ∧ (H.st u j).meets = (H.st t i).meets := by
  obtain ⟨p, a, hs⟩ := H.sent hr hx
  obtain ⟨u, j, p', a', ins', he, rfl⟩ := (H.issued.2.1 _ _ _ _ _ _ _ hs _ _).1 hq
  obtain ⟨s, hs', hx'⟩ := H.got he
  have h1 := (H.offer hr hx).1
  have h2 := (H.offer hs' hx').1
  rw [h1] at h2
  obtain ⟨e1, e2, -, e3⟩ := Loc.meet.inj h2
  exact ⟨u, j, s, _, ins', Fin.ext e1.symm, e2.symm, rfl, hs', hx', e3.symm⟩

/-- The step of a meeting that did not fail. -/
theorem met_step (hr : (H.runs t)[i]? = some r) (hf : r.fails = false) {a : Instr Nat} {arg : Nat} {ord ok : Bool} {u v tail after}
    (hk : a.mask = some (.imm full)) (hs : meetStep (env k d t) (H.st t i) a arg ord u v tail after ok = some (r, H.st t (i + 1))) :
    ∃ y, after = some y ∧ (H.st t (i + 1)).regs = y.regs ∧ MeetR r (.meet t.1 (wp t) full (H.st t i).meets) ⟨(H.st t i).pc, arg⟩ u.ins := by
  obtain ⟨h1, h2⟩ := Walk.meet_result H.setup (pc := (H.st t i).pc) (m := (H.st t i).meets) (b := []) ⟨rfl, rfl, fun _ _ h => by simp at h, trivial⟩ hk hs
  obtain ⟨y, h3, h4⟩ := h2 hf
  refine ⟨y, h3, by rw [h4]; rfl, 0, 0, ?_⟩
  rw [h1]; exact Tree.meetRecord_offer ..

theorem shfl_idx {l b : Nat} : shflSrc .idx l b 31 = (b % 32, true) := by
  have h31 : ∀ x, x &&& 31 = x % 32 := fun x => Nat.and_two_pow_sub_one_eq_mod x 5
  simp only [shflSrc, Nat.zero_div, Nat.zero_mod, Nat.and_zero, Nat.zero_or, show (31 / 256) % 32 = 0 from rfl, Nat.sub_zero, h31, Nat.mod_mod, show 31 % 32 = 31 from rfl, show b % 32 ≤ 31 by omega, decide_true, ite_true]

/-- **A shuffle gives** the value of the lane that it names, at its line of the same count. -/
theorem shfl (hr : (H.runs t)[i]? = some r) (hf : r.fails = false) {x q sh : Nat} {a : Src Nat} {m : Src Nat}
    (hc : line (H.st t i).pc = (none, .shfl .idx x q a (.imm sh) (.imm 31) m)) (hq : x ≠ q) :
    ∃ (u : Thread k) (j v : Nat) (s : Rec), u.1 = t.1 ∧ wp u = wp t ∧ ln u = sh % 32 ∧ (H.runs u)[j]? = some s ∧ (∃ l o ins, MeetR s l o ins) ∧
      (H.st u j).meets = (H.st t i).meets ∧ (H.st u j).pc = (H.st t i).pc ∧ (H.st u j).val (env k d u) a = some v ∧ (H.st t (i + 1)).regs x = some (v % 2 ^ 32) := by
  have T := H.st_tape t
  have hcd := T.fetch H.setup hr
  have hmk := fun h => ((line_pair (T.lt H.setup hr)).1 h).meets
  have hmu := fun h => ((line_pair (T.lt H.setup hr)).2 h).mute
  rw [hc] at hcd hmk hmu
  have hk : m = .imm full := by
    cases ht : together (H.st t i).pc with
    | true => have := hmk ht; simp only [Instr.mask, Option.some.injEq, reduceCtorEq, false_or] at this; exact this.1
    | false => have := hmu ht; simp [Instr.mask] at this
  subst hk
  rcases T.next hr with hv | hn
  · obtain ⟨u, v, hst⟩ := Flow.took hcd rfl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨n, hn, _, hb, _, hb', hst⟩ := hst
    cases hb; cases hb'
    rw [shfl_idx] at hst
    obtain ⟨y, h1, h2, h3⟩ := H.met_step hr hf (by rfl) hst
    simp only [Option.map_eq_some_iff] at h1
    obtain ⟨o, h4, rfl⟩ := h1
    obtain ⟨w, j, s, l', ins', e1, e2, e3, e4, e5, e6⟩ := H.heard hr h3 h4
    have h5 := H.offer e4 e5
    -- the site of what is heard
    have hsite : o.site = (H.st t i).pc := by
      have h6 := Walk.meet_result H.setup (pc := (H.st t i).pc) (m := (H.st t i).meets) (b := []) ⟨rfl, rfl, fun _ _ h => by simp at h, trivial⟩ (by rfl) hst
      have h7 := h6.1 ▸ hf
      have h8 := (Tree.meetRecord_ok h7).1
      obtain ⟨p, hp⟩ : ∃ p, u.ins p = some o := ⟨_, h4⟩
      have := List.all_eq_true.1 h8 p (List.mem_finRange _)
      rw [hp] at this; simpa using this
    have hpc : (H.st w j).pc = (H.st t i).pc := h5.2.1.symm.trans hsite
    have h6 := h5.2.2.2 (by rw [hpc, hc]; rfl)
    rw [hpc, hc] at h6
    obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.1 h6
    refine ⟨w, j, z, s, e1, e2, ?_, e4, ⟨_, _, _, e5⟩, e6, hpc, hz, ?_⟩
    · have := congrArg Fin.val e3
      change ln w = _ at this
      rw [this]; simp
    · rw [h2]; simp only [TState.set, ite_true, hq, ite_false]; rw [hz']
  · rw [hn.fail] at hf; cases hf

theorem elect (hr : (H.runs t)[i]? = some r) (hf : r.fails = false) {x q : Nat} {m : Src Nat}
    (hc : line (H.st t i).pc = (none, .elect x q m)) (hq : x ≠ q) : (H.st t (i + 1)).regs x = some (k.leader t.1 (wp t) full % 32) := by
  have T := H.st_tape t
  have hcd := T.fetch H.setup hr
  have hmk := fun h => ((line_pair (T.lt H.setup hr)).1 h).meets
  have hmu := fun h => ((line_pair (T.lt H.setup hr)).2 h).mute
  rw [hc] at hcd hmk hmu
  have hk : m = .imm full := by
    cases ht : together (H.st t i).pc with
    | true => have := hmk ht; simp only [Instr.mask, Option.some.injEq, reduceCtorEq, false_or] at this; exact this.1
    | false => have := hmu ht; simp [Instr.mask] at this
  subst hk
  rcases T.next hr with hv | hn
  · obtain ⟨u, v, hst⟩ := Flow.took hcd rfl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨_, hb, l, hl, hst⟩ := hst
    cases hb
    have he : l = Fin.ofNat 32 (k.leader t.1 (wp t) full) := by
      have h1 : (env k d t).elected full = _ := k.env_elected d t.1 (t := t.2) (by have := H.setup.tid t; have := H.setup.nthreads; omega)
      exact Option.some.inj (hl.symm.trans h1)
    obtain ⟨y, h1, h2, h3⟩ := H.met_step hr hf (by rfl) hst
    cases h1
    rw [h2, he]; simp only [TState.set, ite_true, hq, ite_false]; rfl
  · rw [hn.fail] at hf; cases hf

theorem parFits_iff {a w n : Nat} (h : parFits a w n = true) : ∃ v, pars[a / 262144 - 1]? = some v ∧ a = 2 ^ 18 * (a / 262144 - 1 + 1) + a % 262144 ∧
    (a % 262144 + w * n ≤ v.size ∧ 0 < w * n ∧ a % 262144 % (w * n) = 0 ∧ v.align % (w * n) = 0 ∧ 2 ^ 18 * (a / 262144 - 1 + 1) % (w * n) = 0) := by
  simp only [parFits, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h0, h⟩ := h
  split at h
  · rename_i size al hs
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hq : a / 262144 - 1 + 1 = a / 262144 := by omega
    refine ⟨⟨parName (a / 262144 - 1), .param, 2 ^ 18 * (a / 262144 - 1 + 1), size, al, []⟩, ?_, by omega, h1, h2, h3, h4, by rw [hq]; exact h5⟩
    unfold pars
    rw [List.getElem?_map, List.getElem?_zipIdx, hs]; simp
  · cases h

/-- **A load of parameters that is performed** gives them. -/
theorem par_at (hr : (H.runs t)[i]? = some r) (hh : H.Here t i) {w a : Nat} {ds : List Nat} {src : Src Nat}
    (hc : line (H.st t i).pc = (none, .ld .weak (.sp .param) w ds src)) (ha : (H.st t i).val (env k d t) src = some a) (hd : ds.Nodup) (hp : parFits a w ds.length = true) {j x : Nat} (hx : ds[j]? = some x) :
    (H.st t (i + 1)).regs x = some ((k.arg (a / 262144 - 1)).field (a % 262144 + j * w) w) := by
  have T := H.st_tape t
  have hcd := T.fetch H.setup hr
  rw [hc] at hcd
  obtain ⟨v, h1, h2, h3⟩ := parFits_iff hp
  have hl := H.setup.parElems t h1 h3
  rw [← h2] at hl
  have hj : j < ds.length := (List.getElem?_eq_some_iff.1 hx).1
  rcases T.next hr with hv | hn
  · obtain ⟨u, z, hst⟩ := Flow.took hcd rfl hv
    simp only [Instr.step, loadStep, ha, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨h4, h5⟩ := hst
    have hv : (H.st t (i + 1)).regs x = some ((u.own j).loaded w (z.num j)) := by
      rw [← h5]
      have key : ∀ (l : List Nat) (n : Nat) (s : State) (j : Nat), l.Nodup → l[j]? = some x → ((l.zipIdx n).foldl (fun (t : State) (p : Nat × Nat) => t.set p.1 ((u.own p.2).loaded w (z.num p.2))) s).regs x = some ((u.own (n + j)).loaded w (z.num (n + j))) := by
        intro l
        induction l with
        | nil => intro _ _ _ _ h; simp at h
        | cons b l ih =>
          intro n s j hnd hj
          rw [List.nodup_cons] at hnd
          cases j with
          | zero =>
            obtain rfl : b = x := by simpa using hj
            rw [List.zipIdx_cons, List.foldl_cons]
            rw [Warp.foldl_set_regs (fun p : Nat × Nat => p.1) (fun p => (u.own p.2).loaded w (z.num p.2)) hnd.1 (l := l.zipIdx (n + 1)) (fun p hp => List.fst_mem_of_mem_zipIdx hp)]
            simp [TState.set]
          | succ j =>
            rw [List.zipIdx_cons, List.foldl_cons, ih (n + 1) _ j hnd.2 (by simpa using hj)]
            rw [show n + 1 + j = n + (j + 1) by omega]
      have := key ds 0 (H.st t i) j hd hx
      rw [Nat.zero_add] at this; exact this
    have hev : ownAt H.runs t i 0 j = some (.acc ⟨parFp (a / 262144 - 1) (a % 262144 + j * w) w, .read .weak .ret (u.own j)⟩) := by
      rw [own_at hr, ← h4]
      simp [parVec, List.getElem?_zipIdx, hj]
    obtain ⟨e, he⟩ := hh i le_rfl hev
    rw [hv, H.param h1 he]
  · exfalso
    have can : Can (env k d t) (H.st t i) (.ld .weak (.sp .param) w ds src) := by
      refine ⟨.all, .all, ?_⟩
      simp only [Instr.step, loadStep, ha, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      exact ⟨_, _, rfl⟩
    obtain ⟨_, _, hz⟩ := can.valid hcd rfl
    exact hn.noStep.2 _ _ hz

theorem par (hr : (H.runs t)[i]? = some r) (hh : H.Here t i) {w a : Nat} {ds : List Nat}
    (hc : line (H.st t i).pc = (none, .ld .weak (.sp .param) w ds (.imm a))) (hd : ds.Nodup) (hp : parFits a w ds.length = true) {j x : Nat} (hx : ds[j]? = some x) :
    (H.st t (i + 1)).regs x = some ((k.arg (a / 262144 - 1)).field (a % 262144 + j * w) w) := H.par_at hr hh hc rfl hd hp hx

end History
end Lachesis.GatedDelta
