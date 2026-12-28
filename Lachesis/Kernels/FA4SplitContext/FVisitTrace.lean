import Kernels.FA4SplitContext.FVisitPosition

/-! # Reaching a visible mailbox operation with its actual prior records -/
namespace Lachesis.FA4SplitContext.Tile.Visit
open Front Flow W15
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z u y : State} {r : Record} {H : History c S p f a}
  {i j k n : Nat} {ev : Ev Location} {e : H.E}

private theorem snoc (path : Corr.Route H t i s n z) (step : Next (S.prog.env t) z r y)
    (vis : H.Visible t (i+n) r) : Corr.Route H t i s (n+1) y := by
  induction path with
  | done => exact .step step vis (.done _ _)
  | step h v _ ih => exact .step h v (ih step (by rw [Nat.add_right_comm]; exact vis))

private theorem limit (b : body s.pc) (H : History c S p f a) (ht : t.1.val = 1)
    (step : Next (S.prog.env t) s r z) : s.pc < 5309 := by
  have := (decoded_step H ht step).1
  simp only [body,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at b
  omega

theorem current {s : State} {j : Nat} (ht : t.1.val = 1) (warp : t.2.2.val/32 ≠ 15)
    (pc : u.pc = 31) (kn : Knows u (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)))
    (run : Issues (S.prog.env t) s ((H.runs t).drop j) z)
    (path : Corr.Route H t 33 u (j-33) s) (hj : 33 ≤ j)
    (pos : Position H t j s)
    (vis : H.X.ev e = .own t (t,i) k ev) (hr : (H.runs t)[i]? = some r)
    (le : j ≤ i) : ∃ s, Current H t i s r := by
  have len := le.trans_lt (List.getElem?_eq_some_iff.mp hr).1
  rw [List.drop_eq_getElem_cons len] at run
  obtain ⟨y,step,rest⟩ := run
  rcases le.eq_or_lt with rfl|lt
  · cases Option.some.inj ((List.getElem?_eq_getElem len).symm.trans hr)
    refine ⟨s,pos,hr,verified_route ht pc kn path step,?_,
      heard H ht pos.base step pos.parity,sent H ht pos.base step⟩
    intro bad
    simp only [scheduler,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at bad
    exact warp ((atDispatch ht path pc kn).1 bad.1 bad.2)
  have shown := H.visible_before vis lt (List.getElem?_eq_getElem len)
  have pre := snoc path step (by rwa [Nat.add_sub_of_le hj])
  rw [show j-33+1 = j+1-33 by omega] at pre
  have inside' := inside H ht step pos.body
  have small : y.pc < 5309 := by
    have h : j+1 < (H.runs t).length := Nat.lt_of_le_of_lt lt (List.getElem?_eq_some_iff.mp hr).1
    rw [List.drop_eq_getElem_cons h] at rest
    obtain ⟨_,step',_⟩ := rest
    exact limit inside' H ht step'
  have now : Current H t j s ((H.runs t)[j]) := by
    refine ⟨pos,List.getElem?_eq_getElem len,verified_route ht pc kn path step,?_,
      heard H ht pos.base step pos.parity,sent H ht pos.base step⟩
    intro bad
    simp only [scheduler,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at bad
    exact warp ((atDispatch ht path pc kn).1 bad.1 bad.2)
  exact current ht warp pc kn rest pre (by omega) (now.proceed shown ht step small) vis hr lt
termination_by i-j

variable (F : Frame H) (ht : t.1.val = 1)
include F ht

private theorem quiet (lt : i < 33) (vis : H.X.ev e = .own t (t,i) k ev)
    (hr : (H.runs t)[i]? = some r) (use : ¬ Seed.Quiet r) : False := by
  obtain ⟨_,_,_,le,_⟩ := Seed.boot F ht vis (by
    intro w hw
    cases Option.some.inj (hr.symm.trans hw)
    exact use)
  omega

theorem begin_lane : Prior H t 33 0 := by
  suffices ∀ i ≤ 33, Prior H t i 0 from this 33 le_rfl
  intro i le
  induction i with
  | zero => exact .zero
  | succ i ih =>
    refine (ih (by omega)).silent ?_ ?_ (.inl ⟨rfl,rfl⟩)
    · rintro b e ⟨v,ev⟩
      obtain ⟨_,hr,mem⟩ := Check.occurs ev
      exact quiet F ht le ev hr (Check.observed (Check.here (by decide))
        (.inr (.inl (Check.here (by decide)))) mem)
    rintro ⟨e,v,ev⟩
    obtain ⟨_,hr,mem⟩ := Check.occurs ev
    exact quiet F ht le ev hr (Check.observed (Check.here (by decide))
      (.inr (.inr (Check.here (by decide)))) mem)

theorem zero_ord : ord H t 33 = 0 := by
  have p := begin_lane F ht
  cases v : ord H t 33 with
  | zero => rfl
  | succ n =>
    obtain ⟨_,lt,_,_,⟨_,ev⟩,_⟩ := p.earlier n v
    obtain ⟨_,hr,mem⟩ := Check.occurs ev
    exact (quiet F ht lt ev hr (Check.observed (Check.here (by decide))
      (.inr (.inl (Check.here (by decide)))) mem)).elim

theorem at_record (warp : t.2.2.val/32 ≠ 15)
    (vis : H.X.ev e = .own t (t,i) k ev)
    (hr : (H.runs t)[i]? = some r) (use : ¬ Seed.Quiet r) :
    ∃ s, Current H t i s r := by
  obtain ⟨s,z,hs,le,go⟩ := Seed.boot F ht vis (by
    intro w hw
    cases Option.some.inj (hr.symm.trans hw)
    exact use)
  have pos : Position H t 33 s := by
    refine ⟨by rw [hs.pc]; rfl,seed hs.pc hs.kn,?_,?_,fixedSeed hs.pc hs.kn,?_⟩
    · rw [zero_ord F ht,hs.pc]; rfl
    · rw [zero_ord F ht]
      exact bits_seed hs.pc
    rw [hs.pc]
    exact begin_lane F ht
  exact current ht warp hs.pc hs.kn go (.done _ _) le_rfl pos vis hr le

end Lachesis.FA4SplitContext.Tile.Visit
