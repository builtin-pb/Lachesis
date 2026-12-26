import Kernels.TopkMask.History
import Kernels.MegaMoeEightGpus.OrderCause

/-! # All earlier calls precede this one

A start in call j+1 requires every thread of call j to have ended.
A single such thread, from its own start to its exit, carries the order
from every preceding call. No row or group in the intervening call
has to touch the location in question. -/

namespace Lachesis.TopkMask
open Front Exec

variable {S : Launches}

set_option maxRecDepth 100000 in
private theorem no_cancel_text : text.program.body.all (fun p => match p.2 with
    | .tryCancel .. => false | _ => true) = true := by decide +kernel

theorem no_cancel (ha : S.Admits [text.program]) (t : S.Thread) : (S.prog.env t).NoCancel := by
  intro g a mb cm h
  obtain ⟨κ, c, u⟩ := t
  have hk : S.launches[κ].d = text.program :=
    List.mem_singleton.mp (ha.2.1 _ (List.getElem_mem κ.isLt)).1
  have hh : (g, Instr.tryCancel a mb cm) ∈ S.launches[κ].d.body := by
    simp only [Launches.prog] at h
    split at h
    · exact h
    · change _ ∈ S.launches[κ].d.body ++ [(none, .asyncWait .start), (none, .bra 0)] at h
      simpa using h
  rw [hk] at hh
  exact Bool.false_ne_true (List.all_eq_true.mp no_cancel_text _ hh)

theorem issued_at {R L : Type} [DecidableEq R] {e : Env R L} {z : TState R} :
    ∀ {rs s}, Issues e s rs z → ∀ {i : Nat} {r}, rs[i]? = some r →
      ∃ a b, Next e a r b
  | [], _, _, _, _, h => by simp at h
  | _ :: _, s, ⟨a, ha, _⟩, 0, _, h => by cases h; exact ⟨s, a, ha⟩
  | _ :: _, _, ⟨_, _, h⟩, _ + 1, _, hi => issued_at h (by simpa using hi)

namespace History
variable (H : History S)

theorem no_request {a : H.E} {t q k r} : H.X.ev a ≠ .own t q k (.issue (.tryCancel r)) := by
  intro ha
  obtain ⟨m, j, rfl, hm⟩ := H.own ha
  simp only [ownAt, Option.bind_eq_some_iff] at hm
  obtain ⟨rec, hr, st, hs, hj⟩ := hm
  obtain ⟨z, hz⟩ := H.issued.1 t
  obtain ⟨s, b, h⟩ := issued_at hz hr
  have hnc : rec.NoCancel := by
    rcases h with h | h
    · exact h.noCancel (no_cancel H.accepts t)
    · cases h with
      | error => intro st hs x; simp [StepOut.fail] at hs; subst hs; simp
      | unset _ _ _ d _ =>
        intro st hs x
        rcases List.mem_append.1 hs with hs | hs
        · exact d.noCancel (no_cancel H.accepts t) st hs x
        · simp at hs; subst hs; simp
  exact hnc st (List.mem_of_getElem? hs) r (List.mem_of_getElem? hj)

include H in
theorem entry {t : S.Thread} (ht : 0 < t.1.val) :
    (S.prog.env t).code[(S.prog.env t).start.pc]? = some (none, .asyncWait .start) := by
  obtain ⟨κ, u⟩ := t
  obtain ⟨_, call⟩ := H.call κ
  have hk : κ.val ≠ 0 := Nat.ne_of_gt ht
  simp only [Launches.prog, call.stream.2.2, ite_eq_right hk, List.isEmpty_cons, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  simp [startAfter, Env.start]

theorem first {t : S.Thread} {r} (ht : 0 < t.1.val) (hr : (H.runs t)[0]? = some r) :
    r = ⟨[[.asyncWait .start]], []⟩ := by
  obtain ⟨z, hz⟩ := H.issued.1 t
  cases hv : H.runs t with
  | nil => simp [hv] at hr
  | cons s rs =>
    rw [hv] at hz hr
    cases hr
    obtain ⟨b, hb, _⟩ := hz
    have v : Valid (S.prog.env t) (S.prog.env t).start ⟨[[.asyncWait .start]], []⟩ (S.prog.env t).start.adv := by
      unfold Valid
      rw [H.entry ht]
      exact ⟨⟨fun _ => .leftover, fun _ _ => .leftover, fun _ => none⟩, ⟨fun _ => 0, fun _ _ _ => none⟩, rfl⟩
    have hv := hb.resolve_right (fun h => h.noStep.2 _ _ v)
    unfold Valid at hv
    rw [H.entry ht] at hv
    obtain ⟨_, _, e⟩ := hv
    cases e
    rfl

/-- In a later launch every thread effect other than the start
has the start event before it, even in the done part of a stall. -/
theorem starts {e : H.E} {t q k x} (he : H.X.ev e = .own t q k x)
    (hn : x ≠ .asyncWait .start) (ht : 0 < t.1.val) :
    ∃ w, H.X.ev w = .own t (t, 0) 0 (.asyncWait .start) ∧ H.X.po w e := by
  obtain ⟨m, j, rfl, hm⟩ := H.own he
  have hm' := hm
  simp only [ownAt, Option.bind_eq_some_iff] at hm'
  obtain ⟨r, hr, st, hs, hj⟩ := hm'
  have pos : 0 < m := by
    by_contra! h
    obtain rfl : m = 0 := by omega
    obtain rfl := H.first ht hr
    rcases k with _ | k <;> simp at hs
    subst hs
    rcases j with _ | j <;> simp at hj
    exact hn hj.symm
  have len : 0 < (H.runs t).length := pos.trans (List.getElem?_eq_some_iff.1 hr).1
  have h0 := List.getElem?_eq_getElem len
  have ha := H.first ht h0
  obtain ⟨w, hw⟩ := H.earlier he (m := 0) (n := 0) (j := 0) (z := .asyncWait .start)
    (.inl pos) (by simp [ownAt, h0, ha])
  exact ⟨w, hw, H.po hw he (.inl pos)⟩

theorem waits {w : H.E} {t u : S.Thread} (hw : H.X.ev w = .own t (t, 0) 0 (.asyncWait .start))
    (h : u.1.val + 1 = t.1.val) : H.X.WaitsFor w u := by
  refine ⟨t, by simp [thOf, hw], .inl ⟨⟨_, _, _, hw⟩, ?_⟩⟩
  show H.X.launchOf u ∈ S.host.prereqs (H.X.launchOf t)
  rw [H.launch, H.launch]
  change u.1.val ∈ (S.launches[t.1.val]?).elim [] (·.prereqs)
  obtain ⟨_, c⟩ := H.call t.1
  rw [List.getElem?_eq_getElem t.1.isLt, Option.elim_some]
  change u.1.val ∈ S.launches[t.1].prereqs
  rw [c.stream.2.2, ite_eq_right (by omega)]
  exact List.mem_singleton.mpr (by omega)

theorem exited {w : H.E} {t : S.Thread} (h : H.X.WaitsFor w t) :
    ∃ q k e, H.X.ev e = .own t q k .exit := by
  obtain ⟨e, _, ⟨q, k, he⟩ | ⟨_, _, _, _, he, _⟩⟩ := H.ok.gridsEnded.1 w t h
  · exact ⟨q, k, e, he⟩
  · exact (H.no_request he).elim

include H in
theorem threadExists (κ : Fin S.launches.length) : ∃ u : S.Thread, u.1 = κ := by
  obtain ⟨_, c⟩ := H.call κ
  have hc : 0 < S.launches[κ].ℓ.nctas := by
    change 0 < PTX.vol S.launches[κ].ℓ.grid
    rw [c.grid]
    have := c.batch
    simp only [PTX.vol, Nat.mul_one]
    omega
  have ht : 0 < S.launches[κ].ℓ.nthreads := by
    change 0 < PTX.vol S.launches[κ].ℓ.block
    rw [c.block.1]
    decide
  exact ⟨⟨κ, ⟨0, hc⟩, ⟨0, ht⟩⟩, rfl⟩

theorem before_start {a : H.E} {u} (ha : H.X.thOf a = some u) :
    ∀ n {w : H.E} {t : S.Thread}, t.1.val = n →
      H.X.ev w = .own t (t, 0) 0 (.asyncWait .start) → u.1.val < n →
      H.X.Come a w ∧ ∃ y, H.X.AfterGrid y w := by
  intro n
  induction n with
  | zero => intro w t hn hw lt; omega
  | succ n ih =>
    intro w t hn hw lt
    by_cases eq : u.1.val = n
    · have h : H.X.AfterGrid a w := ⟨u, ha, H.waits hw (by omega)⟩
      exact ⟨.of h ⟨_, _, _, hw⟩, a, h⟩
    have hn' : n < S.launches.length := by have := t.1.isLt; omega
    obtain ⟨v, hv⟩ := H.threadExists ⟨n, hn'⟩
    have vi : v.1.val = n := congrArg Fin.val hv
    have waits : H.X.WaitsFor w v := H.waits hw (by omega)
    obtain ⟨q, k, e, he⟩ := H.exited waits
    obtain ⟨s, hs, hp⟩ := H.starts he (by simp) (by omega)
    obtain ⟨h, y, hy⟩ := ih vi hs (by omega)
    have after : H.X.AfterGrid e w := ⟨v, by simp [thOf, he], waits⟩
    exact ⟨h.next hy hp ⟨_, _, _, he⟩ after ⟨_, _, _, hw⟩, e, after⟩

/-- Even a change of address cannot defeat the order at a launch start. -/
theorem between {a b : H.E} {u t q k x} (ha : H.X.thOf a = some u)
    (hb : H.X.ev b = .own t q k (.acc x)) (ht : u.1.val < t.1.val)
    (plain : H.X.tcgen05 b = false) (gen : H.X.proxy b = .generic) : H.X.Cause a b := by
  obtain ⟨w, hw, hp⟩ := H.starts hb (by simp) (by omega)
  obtain ⟨h, _⟩ := H.before_start ha _ rfl hw ht
  have ne : a ≠ b := by
    rintro rfl
    have htu : t = u := by simpa [thOf, hb] using ha
    exact Nat.lt_irrefl _ (htu ▸ ht)
  exact .inl (h.generic (.single (CausalPo.ordinary hp h.start.awaits.plain plain).edge) ne gen)

end History
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.between
