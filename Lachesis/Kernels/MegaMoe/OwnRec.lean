import Kernels.MegaMoe.OwnTold

/-! # The events of a copy of bytes, of an arrival, of a wait -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- `z` places from `v` on, each where it is. -/
theorem mem_run {f : Nat → Option Loc} {z : Nat} {ls : List Loc} (h : (List.range z).mapM f = some ls) {l : Loc} : l ∈ ls ↔ ∃ j < z, f j = some l := by
  constructor
  · intro hl
    obtain ⟨j, h1, h2⟩ := mapM_mem h l hl
    exact ⟨j, List.mem_range.1 h1, h2⟩
  · rintro ⟨j, h1, h2⟩
    obtain ⟨hlen, hget⟩ := Front.mapM_getElem? h
    have h3 := hget j
    rw [List.getElem?_range h1, Option.bind_some, h2] at h3
    exact List.mem_of_getElem? h3.symm

/-- A bulk copy of `z` bytes. -/
theorem Nx.rec_bytes {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') {dw sw : Win} {dst src n : Src Nat} {mb : Option (Src Nat)} (hl : line s.pc = (none, .cpBulk dw sw dst src (.bytes n) mb none false)) (hv : Valid e s r s') {z : Nat} (hz : s.val e n = some z) (hz' : z < 2 ^ 32) :
    ∃ vd vs vm ls ld sg u0 u1, s.val e dst = some vd ∧ s.val e src = some vs ∧ mb.mapM (s.val e) = some vm ∧ (List.range z).mapM (fun j => e.locate sw 1 (vs + j)) = some ls ∧ (List.range z).mapM (fun j => e.locate dw 1 (vd + j)) = some ld ∧
      vm.mapM (fun m => (e.mbar dw m).map fun l => Access.signal l (.mb 0 (-(z : Int))) u1) = some sg ∧
      r = ⟨[[.issue (if vm.isSome then .bulkMb else .bulkGroup)]], [[⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩] ++ sg.toList]⟩ := by
  obtain ⟨vd, vs, vm, ps, ls, ld, lf, sg, u0, u1, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := N.rec_bulk hl hv (.inl ⟨n, rfl⟩)
  unfold Env.copies at h4
  replace h4 := bind_iff.1 h4
  obtain ⟨kv, h10, h4⟩ := h4
  rw [hz] at h10; cases h10
  replace h4 := bind_iff.1 h4
  obtain ⟨_, -, h4⟩ := h4
  cases h4
  rw [Nat.mod_eq_of_lt hz'] at h5 h6 h7 h8
  have e1 : ((List.range z).map fun j => (some (vs + j), vd + j)).filter (·.1.isSome) = (List.range z).map fun j => (some (vs + j), vd + j) := List.filter_eq_self.2 fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; rfl
  have e2 : ((List.range z).map fun j => (some (vs + j), vd + j)).filter (!·.1.isSome) = [] := List.filter_eq_nil_iff.2 fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; simp
  rw [e2] at h7; cases h7
  rw [e1, List.filterMap_map] at h5
  rw [e1, List.mapM_map] at h6
  have e3 : ((List.range z).filterMap (Prod.fst ∘ fun j => (some (vs + j), vd + j))) = (List.range z).map fun j => vs + j := by
    rw [← List.filterMap_eq_map]; rfl
  rw [e3, List.mapM_map] at h5
  rw [List.length_map, List.length_range] at h8
  exact ⟨vd, vs, vm, ls, ld, sg, u0, u1, h1, h2, h3, h5, h6, h8, by rw [h9]; simp⟩

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World

/-- What a thread did, it had a step for. -/
theorem done_valid {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hd : W.Done t i) : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have hf := fine_all TN (List.getElem?_eq_getElem hi) hd
  rcases (W.nx (List.getElem?_eq_getElem hi)).next with h | h
  · exact h
  · rw [h.fail] at hf; cases hf

/-- A record of which anything happened is a step's. -/
theorem valid_ev {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i j : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) : Valid (env k d t) (W.st t i) ((W.runs t)[i]'(ev_lt he)) (W.st t (i + 1)) := by
  have hi := ev_lt he
  have hr := List.getElem?_eq_getElem hi
  rcases (W.nx hr).next with h | h
  · exact h
  · have h1 := ((W.nx hr).fails rfl h).1
    refine done_valid TN hi fun {k' j' z} hz => ?_
    obtain ⟨i1, n, rc, h2, h3, h4⟩ := own_pos he
    cases h2
    rw [hr] at h3; cases h3
    rw [own_of hr, h1] at hz
    rw [h1] at h4
    have key : ∀ {a b : Nat} {x : Ev Loc}, (([[.fail]] : List (List (Ev Loc)))[a]?).bind (·[b]?) = some x → a = 0 ∧ x = .fail := fun {a b x} h => by
      match a, b, h with
      | 0, 0, h => exact ⟨rfl, by simpa using h.symm⟩
      | 0, b + 1, h => simp at h
      | a + 1, _, h => simp at h
    obtain ⟨rfl, rfl⟩ := key hz
    obtain ⟨rfl, rfl⟩ := key h4
    exact ⟨e, he⟩

/-- Places from `adr c x` on are the block's own. -/
theorem run_sm {t : Thread k} {sw : Win} (hw : sw = .sp .shared ∨ sw = .cluster) {x z : Nat} (hx : x + z ≤ smBytes) {ls : List Loc} (h : (List.range z).mapM (fun j => (env k d t).locate sw 1 (adr t.1 x + j)) = some ls) (W : World k d C) :
    (∀ l ∈ ls, ∃ o, l = sm t.1 o ∧ x ≤ o ∧ o < x + z) ∧ ∀ o, x ≤ o → o < x + z → sm t.1 o ∈ ls := by
  have hsm : smBytes = 205940 := rfl
  have key : ∀ {j : Nat} {l : Loc}, j < z → (env k d t).locate sw 1 (adr t.1 x + j) = some l → l = sm t.1 (x + j) := fun {j l} hj hl => by
    rw [adr_add] at hl
    rcases hw with rfl | rfl
    · obtain ⟨o, h1, h2, h3⟩ := W.set.own_inv t hl
      rw [adr_def, adr_def] at h2
      rw [h3, show o = x + j by omega]
    · obtain ⟨c', o, h1, -, h2, h3, h4⟩ := W.set.both_inv t hl
      have : c' = t.1 ∧ o = x + j := by rw [adr_def, adr_def] at h3; unfold ld at h1; omega
      rw [h4, this.1, this.2]
  constructor
  · intro l hl
    obtain ⟨j, h1, h2⟩ := (mem_run h).1 hl
    exact ⟨x + j, key h1 h2, by omega, by omega⟩
  · intro o h1 h2
    obtain ⟨hlen, hget⟩ := Front.mapM_getElem? h
    rw [List.length_range] at hlen
    have h3 := hget (o - x)
    rw [List.getElem?_range (by omega), Option.bind_some, List.getElem?_eq_getElem (by omega : o - x < ls.length)] at h3
    have h4 := key (by omega : o - x < z) h3
    rw [show x + (o - x) = o by omega] at h4
    exact h4 ▸ List.getElem_mem _

theorem issue_unit {e e0 : W.E} (h : W.H.issueOf e = some e0) : ∃ b, W.H.ev e = .unit e0 b := by
  unfold Exec.issueOf at h; split at h
  · rename_i b hb; cases h; exact ⟨b, hb⟩
  · cases h

/-- Reading, copying, and the rest. -/
def kindO {R : Type} {p : Perf} : Op R p → Nat | .read .. => 0 | .copy _ => 1 | _ => 2
theorem kindO_mapR {R S : Type} {p : Perf} (f : R → S) (o : Op R p) : kindO (o.mapR f) = kindO o := by cases o <;> rfl

/-- **The events of a copy of bytes**: its issue, its reading, its writing, its signal. -/
theorem bytes_events {t : Thread k} {i j : Nat} {e0 : W.E} {y : Ev Loc} {c0 : AsyncOp} {ls ld : List Loc} {sg : Option (Access Loc Nat .unit)} {u0 u1 : Val} {m : List Loc} {z : Int} (hr : (W.runs t)[i]? = some ⟨[[.issue c0]], [[⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩] ++ sg.toList]⟩) (hsg : ∀ a ∈ sg, a = .signal m (.mb 0 z) u1) (he : W.H.ev e0 = .own t (t, i) j y) :
    j = 0 ∧ y = .issue c0 ∧ (∀ {e : W.E} {j' : Nat} {y' : Ev Loc}, W.H.ev e = .own t (t, i) j' y' → e = e0) ∧ (∃ r w b', W.H.ev r = .unit e0 ⟨ls, .read .weak (.feed .src) u0⟩ ∧ W.H.ev w = .unit e0 ⟨ld, b'⟩ ∧ b' = .copy r ∧ ∀ {e : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit e0 b → e = r ∨ e = w ∨ sg.isSome ∧ b = .signal m (.mb 0 z) u1) ∧
      ∀ {e e' : W.E} {v v' : Val}, W.H.ev e = .unit e0 (.signal m (.mb 0 z) v) → W.H.ev e' = .unit e0 (.signal m (.mb 0 z) v') → e = e' := by
  obtain ⟨name, hi, h2⟩ := W.named
  obtain ⟨i1, n1, h3, h4, h5⟩ := Prog.own_name h2 he
  cases h3
  rw [own_of hr] at h5
  obtain ⟨rfl, rfl, rfl⟩ : j = 0 ∧ n1 = 0 ∧ y = .issue c0 := by
    match j, n1, h5 with
    | 0, 0, h5 => exact ⟨rfl, rfl, by simpa using h5.symm⟩
    | 0, n + 1, h5 => simp at h5
    | j + 1, _, h5 => simp at h5
  refine ⟨rfl, rfl, fun {e j' y'} h => ?_, ?_⟩
  · obtain ⟨i2, n2, rc2, k3, k4, k5⟩ := own_pos h
    cases k3
    rw [hr] at k4; cases k4
    obtain rfl : j' = 0 := by
      match j', k5 with
      | 0, _ => rfl
      | j + 1, k5 => simp at k5
    exact own_one hr rfl h he
  have get : ∀ {j : Nat} {b0 : Access Loc Nat .unit}, (([[⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩] ++ sg.toList] : List (List (Access Loc Nat .unit)))[0]?).bind (·[j]?) = some b0 → j = 0 ∧ b0 = ⟨ls, .read .weak (.feed .src) u0⟩ ∨ j = 1 ∧ b0 = ⟨ld, .copy 0⟩ ∨ j = 2 ∧ sg.isSome ∧ b0 = .signal m (.mb 0 z) u1 := fun {j b0} h => by
    match j, h with
    | 0, h => simp at h; exact .inl ⟨rfl, h.symm⟩
    | 1, h => simp at h; exact .inr (.inl ⟨rfl, h.symm⟩)
    | j + 2, h =>
      cases sg with
      | none => simp at h
      | some a =>
        cases hsg a rfl
        match j, h with
        | 0, h => simp at h; exact .inr (.inr ⟨rfl, rfl, h.symm⟩)
        | j + 1, h => simp at h
  have at_ : ∀ {e : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit e0 b → ∃ j b0, name e = .unit t i 0 j ∧ (([[⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩] ++ sg.toList] : List (List (Access Loc Nat .unit)))[0]?).bind (·[j]?) = some b0 ∧ (⟨b.fp, b.op.mapR name⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t i 0)⟩ := fun {e b} h => by
    obtain ⟨t', n', u', j', rc', b0', q1, q2, q3, q4, q5⟩ := Prog.unit_name h2 h
    rw [h4] at q4; cases q4
    obtain rfl := Option.some.inj (hr.symm.trans q2)
    exact ⟨j', b0', q1, q3, q5⟩
  have ev_ : ∀ {j : Nat} {b0 : Access Loc Nat .unit}, (([[⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩] ++ sg.toList] : List (List (Access Loc Nat .unit)))[0]?).bind (·[j]?) = some b0 → ∃ (e : W.E) (b : Access Loc W.E .unit), W.H.ev e = .unit e0 b ∧ name e = .unit t i 0 j ∧ (⟨b.fp, b.op.mapR name⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t i 0)⟩ := fun {j b0} h => by
    obtain ⟨e', i', b, g1, g2, name', g3⟩ := W.units he hr h ((own_of hr).2 rfl)
    obtain rfl := own_one hr rfl g2 he
    obtain ⟨j', b0', q1, q3, q5⟩ := at_ g1
    have k1 : kindO b0'.op = kindO b0.op := by
      rw [← kindO_mapR (Name.unit t i 0 : Nat → Name (Thread k) Loc) b0'.op, ← kindO_mapR (Name.unit t i 0 : Nat → Name (Thread k) Loc) b0.op, ← (Access.mk.inj q5).2, ← (Access.mk.inj g3).2, kindO_mapR, kindO_mapR]
    have : j' = j ∧ b0' = b0 := by
      rcases get h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -, rfl⟩ <;> rcases get q3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -, rfl⟩ <;> first | exact ⟨rfl, rfl⟩ | (exfalso; simp [kindO, Access.signal] at k1)
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨e', b, g1, q1, q5⟩
  obtain ⟨r, br, r1, r2, r3⟩ := ev_ (j := 0) rfl
  obtain ⟨w, bw, w1, w2, w3⟩ := ev_ (j := 1) rfl
  have rd : ∀ {b : Access Loc W.E .unit}, (⟨b.fp, b.op.mapR name⟩ : Access Loc _ .unit) = ⟨ls, (Op.read .weak (.feed .src) u0 : Op Nat .unit).mapR (.unit t i 0)⟩ → b = ⟨ls, .read .weak (.feed .src) u0⟩ := fun {b} h => by
    obtain ⟨h6, h7⟩ := Access.mk.inj h
    rcases b with ⟨f, op⟩
    simp only at h6 h7
    subst h6
    cases op <;> simp [Op.mapR] at h7
    obtain ⟨rfl, rfl, rfl⟩ := h7; rfl
  have cp : ∀ {b : Access Loc W.E .unit}, (⟨b.fp, b.op.mapR name⟩ : Access Loc _ .unit) = ⟨ld, (Op.copy 0 : Op Nat .unit).mapR (.unit t i 0)⟩ → b = ⟨ld, .copy r⟩ := fun {b} h => by
    obtain ⟨h6, h7⟩ := Access.mk.inj h
    rcases b with ⟨f, op⟩
    simp only at h6 h7
    subst h6
    cases op <;> simp [Op.mapR] at h7
    rw [hi (h7.trans r2.symm)]
  refine ⟨⟨r, w, _, by rw [r1, rd r3], by rw [w1, cp w3], rfl, fun {e b} h => ?_⟩, fun {e e' v v'} h h' => ?_⟩
  swap
  · have two : ∀ {e : W.E} {v : Val}, W.H.ev e = .unit e0 (.signal m (.mb 0 z) v) → name e = .unit t i 0 2 := fun {e v} h => by
      obtain ⟨j', b0', q1, q3, q5⟩ := at_ h
      have k1 : kindO b0'.op = 2 := by
        rw [← kindO_mapR (Name.unit t i 0 : Nat → Name (Thread k) Loc) b0'.op, ← (Access.mk.inj q5).2, kindO_mapR]; rfl
      rcases get q3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -, rfl⟩
      · cases k1
      · cases k1
      · exact q1
    exact hi ((two h).trans (two h').symm)
  obtain ⟨j', b0', q1, q3, q5⟩ := at_ h
  rcases get q3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hs, rfl⟩
  · exact .inl (hi (q1.trans r2.symm))
  · exact .inr (.inl (hi (q1.trans w2.symm)))
  · refine .inr (.inr ⟨hs, ?_⟩)
    obtain ⟨h6, h7⟩ := Access.mk.inj q5
    rcases b with ⟨f, op⟩
    simp only [Access.signal] at h6 h7 ⊢
    subst h6
    cases op <;> simp [Op.mapR] at h7
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h7; rfl
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.bytes_events
