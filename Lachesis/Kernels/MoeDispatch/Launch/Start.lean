import Kernels.MoeDispatch.OrderExit
import Kernels.MegaMoeEightGpus.OrderCause

/-! # The ordinary launch prerequisite

A thread of any launch after the first eight starts with an implicit wait.
Its prerequisite launches all end before that event.
-/

namespace Lachesis.Dispatch.History
open Front Exec
variable {S : Launches} {C : Calls} (H : History S C)

theorem prereq {u t : S.Thread} (hp : u.1.val ∈ S.launches[t.1].prereqs) : H.X.Prereq u t := by
  show H.X.launchOf u ∈ S.host.prereqs (H.X.launchOf t)
  rw [H.launch, H.launch]
  simpa [Launches.host] using hp

theorem flight {u t : S.Thread} (hp : u.1.val ∈ S.launches[t.1].inFlight) : H.X.InFlight u t := by
  show H.X.launchOf u ∈ S.host.inFlight (H.X.launchOf t)
  rw [H.launch, H.launch]
  simpa [Launches.host] using hp

theorem prereq_exit {w : H.E} {u t : S.Thread} (hs : H.X.IsStart w) (hw : H.X.thOf w = some t)
    (hp : u.1.val ∈ S.launches[t.1].prereqs) : ∃ q k e, H.X.ev e = .own u q k .exit :=
  H.exited (w := w) ⟨t, hw, .inl ⟨hs, H.prereq hp⟩⟩

include H in
/-- An earlier local launch suffices for the two extra instructions at entry. -/
private theorem entry {t : S.Thread}
    (ht : 8 ≤ t.1.val) :
    (S.prog.env t).code[(S.prog.env t).start.pc]? = some (none, .asyncWait .start) := by
  obtain ⟨κ, u⟩ := t
  have hn := mt (H.contract.immediate κ).mp (Nat.not_lt.mpr ht)
  simp only [Launches.prog, ite_eq_right hn]
  simp [startAfter, Env.start]

theorem first {t : S.Thread} {r}
    (ht : 8 ≤ t.1.val)
    (hr : (H.runs t)[0]? = some r) : r = ⟨[[.asyncWait .start]], []⟩ := by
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

/-- Every thread event in a dependent launch has the start at or before it. -/
theorem starts {e : H.E} {t q k x} (he : H.X.ev e = .own t q k x)
    (ht : 8 ≤ t.1.val) :
    ∃ w, H.X.ev w = .own t (t,0) 0 (.asyncWait .start) ∧ (e = w ∨ H.X.po w e) := by
  obtain ⟨m, j, rfl, hm⟩ := H.own he
  simp only [ownAt, Option.bind_eq_some_iff] at hm
  obtain ⟨r, hr, st, hs, hj⟩ := hm
  cases m with
  | zero =>
    obtain rfl := H.first ht hr
    rcases k with _ | k <;> simp at hs
    subst hs
    rcases j with _ | j <;> simp at hj
    subst x
    exact ⟨e, he, .inl rfl⟩
  | succ m =>
    have len : 0 < (H.runs t).length := lt_trans (Nat.succ_pos _) (List.getElem?_eq_some_iff.1 hr).1
    have h0 := List.getElem?_eq_getElem len
    have ha := H.first ht h0
    obtain ⟨w, hw⟩ := H.earlier he (m := 0) (n := 0) (j := 0) (z := .asyncWait .start)
      (.inl (Nat.succ_pos _)) (by simp [ownAt, h0, ha])
    exact ⟨w, hw, .inr (H.po hw he (.inl (Nat.succ_pos _)))⟩

/-- A unit's issuer cannot be the extra wait at entry, which starts no unit. -/
theorem after_start {e : H.E} {t : S.Thread} (he : H.X.thOf e = some t)
    (ht : 8 ≤ t.1.val) :
    ∃ w, H.X.ev w = .own t (t,0) 0 (.asyncWait .start) ∧ (e = w ∨ H.X.Later w e) := by
  cases hx : H.X.ev e with
  | init => simp [thOf,hx] at he
  | own t' q k x =>
    obtain rfl : t' = t := by simpa [thOf,hx] using he
    obtain ⟨w,hw,ho⟩ := H.starts hx ht
    exact ⟨w,hw,ho.imp_right Or.inl⟩
  | unit i b =>
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    obtain ⟨t',n,u,j,r,_,_,hr,hb,hi,_⟩ := Prog.unit_name hn hx
    cases hi' : H.X.ev i with
    | init | unit => simp [thOf,hx,hi'] at he
    | own v q k x =>
      obtain rfl : v = t := by simpa [thOf,hx,hi'] using he
      obtain ⟨w,hw,rfl | hp⟩ := H.starts hi' ht
      · obtain ⟨m,_,eq,hname,_⟩ := Prog.own_name hn hw
        have zm : m = 0 := (Prod.mk.inj eq).2.symm
        subst zm
        rw [hname] at hi
        cases hi
        obtain rfl := H.first ht hr
        simp at hb
      · exact ⟨w,hw,.inr (.inr ⟨i,by simp [issueOf,hx],hp⟩)⟩

variable {a b w : H.E} {u t : S.Thread}

theorem own_launch {q k x} (hw : H.X.ev w = .own t q k x) :
    H.X.launchAt w = t.1.val := by
  rw [← H.launch t, launchAt, cluOf, ctaOf_own hw]
  rfl

theorem own_device {q k x} (hw : H.X.ev w = .own t q k x) :
    H.X.deviceOf w = t.1.val % 8 := by
  rw [deviceOf, H.own_launch hw]
  change (S.launches[t.1.val]?).elim 0 (·.device) = _
  rw [List.getElem?_eq_getElem t.1.isLt]
  change S.launches[t.1].device = _
  rw [H.contract.call]
  rfl

theorem thread_later (l : H.X.Later w b) : H.X.thOf w = H.X.thOf b := by
  have own {w' b' : H.E} (p : H.X.po w' b') : H.X.thOf w' = H.X.thOf b' := by
    obtain ⟨_,_,_,_,_,_,_,x,y,_⟩ := p
    simp [thOf, x, y]
  rcases l with p | ⟨i, hi, p⟩
  · exact own p
  · obtain ⟨x, hx⟩ := unitOf_some hi
    rw [own p]
    obtain ⟨_,_,_,_,_,_,_,_,y,_⟩ := p
    simp [thOf, hx, y]

theorem prior_ne (ha : H.X.thOf a = some u) (hb : H.X.thOf b = some t)
    (lt : u.1.val < t.1.val) : a ≠ b := by
  rintro rfl
  cases Option.some.inj (ha.symm.trans hb)
  exact Nat.lt_irrefl _ lt

end Lachesis.Dispatch.History
