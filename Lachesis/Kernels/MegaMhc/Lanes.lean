import Kernels.MegaMhc.Reckon
import Kernels.MegaMhc.Numbers

/-! # A warp's lanes are as the arithmetic takes them

`Ways.runs`: over a leg that a warp's lanes run together, their numbers are `Runs`: each line of floats gives what the model allows, and at a shuffle a lane hears what the lane it asks offers. `Ways.handed`: what a leg leaves in a register is what the next begins with. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

variable {S : Launches} {X : Run S} (W : Ways X) {u v : Threads S} {j : Nat} {x y : Tag × Spot} {it : Item}

/-- What a thread that has left did at an item. -/
theorem Ways.did_item (hL : X.Left u) (hx : W.tag u j = some x) (he : x.1 ≠ .exit) (hit : it ∈ x.1.log.items) :
    ∃ hi : W.base u j + it.o < (X.all u).length, it.Is (S.prog.env u) (W.val u j) (lines it.pc) (W.st u (W.base u j + it.o)) ∧ Next (S.prog.env u) (W.st u (W.base u j + it.o)) (X.all u)[W.base u j + it.o] (W.st u (W.base u j + it.o + 1)) ∧
      X.Here u (W.base u j + it.o + 1) ∧ W.Paid u (W.base u j + it.o) := by
  obtain ⟨n, h1, h2, h3⟩ := Ways.whole_leg (W := W) hL hx he
  have ho := (Tag.item_lt (W.tag_ok u hx) hit : it.o < x.1.log.len)
  have hi : W.base u j + it.o < (X.all u).length := by omega
  have hp := W.paid u _ hi.le (h3.mono (by omega))
  exact ⟨hi, (W.leg u hx (m := it.o) (by omega) hp).item it hit (Nat.le_refl _) hi, W.next u hi, h3.mono (by omega), hp⟩

theorem Ways.gave (hL : X.Left u) (hx : W.tag u j = some x) (he : x.1 ≠ .exit) : x.1.log.Gave (W.val u j) := by
  intro it hit ho
  obtain ⟨hi, I, hn, -, -⟩ := W.did_item hL hx he hit
  have A := I.at_ (W.coded u) hn ho
  have form : formed (lines it.pc).2 = true := by obtain ⟨g, h1, -⟩ := A.here; exact (lineOk_parts (W.coded u _ _ h1).2).1
  have T := fun d n => W.val_told (u := u) hx (o := it.o) (k := 0) (d := d) (n := n) (by decide)
  rw [I.pc] at T
  unfold Item.Gave
  generalize (lines it.pc).2 = l at *
  split
  · obtain ⟨-, y, h1, h2⟩ := A.alu form
    exact (T _ _ rfl h2).symm ▸ h1
  · obtain ⟨-, y, h1, h2⟩ := A.approx (by simpa [formed] using form) (Float.holds_total _ _ _)
    exact (T _ _ rfl h2).symm ▸ h1
  · trivial

/-- What a leg leaves in a register the next begins with. -/
theorem Ways.handed (hL : X.Left u) (hx : W.tag u j = some x) (he : x.1 ≠ .exit) (hy : W.tag u (j + 1) = some y) {k r : Nat} (hk : k < 100) (hr : ((W.who u).leg y).free[k]? = some r) {t : Term} (ht : x.1.log.bank.get r = some t) :
    W.val u (j + 1) (100 + k) = t.eval (W.val u j) := by
  obtain ⟨n, h1, h2, h3⟩ := Ways.whole_leg (W := W) hL hx he
  have hb := W.base_next u hx
  have hs : ∃ l, (S.prog.env u).code[(W.st u (W.base u j + x.1.log.len)).pc]? = some l := next_line ((W.tape u).next (List.getElem?_eq_getElem (show W.base u j + x.1.log.len < (X.all u).length by omega)))
  rcases (W.leg u hx (m := x.1.log.len) (by omega) (W.paid u _ (by omega) (h3.mono h1))).last (Nat.le_refl _) (by omega) with ⟨-, h⟩ | h
  · have hv : W.val u (j + 1) (100 + k) = ((W.st u (W.base u (j + 1))).regs r).getD 0 := by
      change Route.val _ _ _ _ _ = _
      unfold Route.val
      rw [nums_low (by omega), W.route_some u hy]
      simp only [Option.elim_some, Leg.lows]
      rw [ite_eq_right (by simp [sure, Nat.blt_eq]; omega), Nat.add_sub_cancel_left, hr]; rfl
    rw [hv, hb, h ht]; rfl
  · obtain ⟨_, hs⟩ := hs
    rw [h] at hs; simp at hs

/-- Two filtered lists that go by the lists' sites. -/
theorem filter_alike {α β : Type} {f : α → β} {p : β → Bool} : ∀ {A B : List α}, A.map f = B.map f → ∀ {n : Nat} {a b : α}, (A.filter (p ∘ f))[n]? = some a → (B.filter (p ∘ f))[n]? = some b → ∃ m : Nat, A[m]? = some a ∧ B[m]? = some b
  | [], _, _, _, _, _, h, _ => by simp at h
  | a :: A, [], h, _, _, _, _, _ => by simp at h
  | a :: A, b :: B, h, n, a', b', h1, h2 => by
    obtain ⟨h3, h4⟩ := List.cons.inj h
    simp only [List.filter_cons, Function.comp, h3] at h1 h2
    by_cases hp : p (f b) = true
    · rw [ite_eq_left hp] at h1 h2
      cases n with
      | zero => exact ⟨0, h1, h2⟩
      | succ n =>
        obtain ⟨m, h⟩ := filter_alike h4 h1 h2
        exact ⟨m + 1, h⟩
    · rw [ite_eq_right hp] at h1 h2
      obtain ⟨m, h⟩ := filter_alike h4 h1 h2
      exact ⟨m + 1, h⟩

theorem ascends_met : ∀ {l : List Item} {n m : Nat} {it : Item}, ascends n l = true → l[m]? = some it → (l.filter fun i => Nat.blt i.o it.o).length = m
  | a :: l, n, 0, it, h, hm => by
    unfold ascends at h
    rw [Bool.and_eq_true, Nat.ble_eq] at h
    cases hm
    rw [List.filter_eq_nil_iff.2 fun i hi => by
      rw [Nat.blt_eq]
      rcases List.mem_cons.1 hi with rfl | hi
      · omega
      · have := ascends_ge h.2 i hi; omega]
    rfl
  | a :: l, n, m + 1, it, h, hm => by
    unfold ascends at h
    rw [Bool.and_eq_true, Nat.ble_eq] at h
    have h1 := ascends_ge h.2 it (List.mem_of_getElem? hm)
    rw [List.filter_cons, ite_eq_left (by rw [Nat.blt_eq]; omega), List.length_cons, ascends_met h.2 hm]

/-- The shuffles of a leg are meetings, by their lines. -/
theorem Tag.shfls_stops (t : Tag) : t.log.shfls = t.stops.filter ((fun p => match (lines p).2 with | .shfl .. => true | _ => false) ∘ Item.pc) := by
  unfold Log.shfls Tag.stops
  rw [List.filter_filter]
  refine List.filter_congr fun it _ => ?_
  unfold Item.stop
  dsimp only [Function.comp]
  generalize (lines it.pc).2 = l
  cases l <;> rfl

variable {κ : Fin S.launches.length} {c w : Nat}

/-- **A warp's numbers over a leg are what the arithmetic takes**: the lanes' `j`-th legs, of a warp that goes by Tensor Memory, the products or tokens. -/
theorem Ways.runs (h : ∀ u : Threads S, u.1 = κ → X.Left u) (hc : c < 148) (hw : w < 24) (h2 : 2 ≤ w) {P : Nat → Log} (hP : ∀ l < 32, ∃ x, W.tag (W.at_ κ c w l) j = some x ∧ x.1 ≠ .exit ∧ x.1.log = P l) :
    Runs P fun l => W.val (W.at_ κ c w l) j := by
  have hat := fun {l} (hl : l < 32) => W.at_is κ hc hw hl
  have hL := fun {l} (hl : l < 32) => h _ (hat hl).1
  have hlane : ∀ l < 32, (W.at_ κ c w l).2.2.val % 32 = l := fun l hl => (W.isL _).symm.trans (hat hl).2.2.2
  have mate : ∀ l < 32, ∀ l' < 32, Mate (W.at_ κ c w l) (W.at_ κ c w l') := fun l hl l' hl' =>
    ⟨(hat hl').1.trans (hat hl).1.symm, by rw [← W.isB, ← W.isB, (hat hl').2.1, (hat hl).2.1], by rw [← W.isW, ← W.isW, (hat hl').2.2.1, (hat hl).2.2.1]⟩
  refine ⟨fun l hl => ?_, ?_, fun l hl => ?_⟩
  · obtain ⟨x, hx, he, e⟩ := hP l hl
    rw [← e]; exact W.gave (hL hl) hx he
  · intro n l a hl ha md d p x' b c' m hi tb tc tx tm hargs b' hb ty ts hbargs
    dsimp only at hb ⊢
    have hl' : hears md l (tb.eval (W.val (W.at_ κ c w l) j)) (tc.eval (W.val (W.at_ κ c w l) j)) < 32 := Nat.mod_lt _ (by decide)
    obtain ⟨x, hx, he, h1⟩ := hP l hl
    rw [← h1, Tag.shfls_stops] at ha
    generalize hq : hears md l _ _ = l' at *
    obtain ⟨x2, hx2, he2, h12⟩ := hP l' hl'
    rw [← h12, Tag.shfls_stops] at hb
    have m0 := mate l hl l' hl'
    have ok := W.tag_ok _ hx
    have ok2 := W.tag_ok _ hx2
    have hsk : (W.who (W.at_ κ c w l')).skip = (W.who (W.at_ κ c w l)).skip := by unfold Who.skip; rw [(W.who_mate m0).late]
    have hw2 : 2 ≤ (W.who (W.at_ κ c w l)).w := by rw [(hat hl).2.2.1]; exact h2
    have hsites := Who.sites_alike (W.who_mate m0) hw2 (j + (W.who (W.at_ κ c w l)).skip)
    have e1 : (W.who (W.at_ κ c w l)).sched (j + (W.who (W.at_ κ c w l)).skip) = some x := hx
    have e2 : (W.who (W.at_ κ c w l')).sched (j + (W.who (W.at_ κ c w l)).skip) = some x2 := hsk ▸ hx2
    rw [e1, e2] at hsites
    replace hsites : x.1.sites = x2.1.sites := Option.some.inj hsites
    obtain ⟨m', hm1, hm2⟩ := filter_alike (((x.1.stops_eq ok).1.trans hsites).trans (x2.1.stops_eq ok2).1.symm) ha hb
    have ha' := List.mem_of_getElem? hm1
    have hb' := List.mem_of_getElem? hm2
    obtain ⟨hi1, I1, hn1, hh1, hp1⟩ := W.did_item (hL hl) hx he (List.mem_filter.1 ha').1
    obtain ⟨hi2, I2, hn2, hh2, hp2⟩ := W.did_item (hL hl') hx2 he2 (List.mem_filter.1 hb').1
    have c1 := Guide.count (W := W.toGuide) _ hx (W.stops_lt _ hx a ha').le hi1.le hp1
    have c2 := Guide.count (W := W.toGuide) _ hx2 (W.stops_lt _ hx2 b' hb').le hi2.le hp2
    rw [show x.1.met a.o = m' from ascends_met (x.1.stops_eq ok).2.1 hm1] at c1
    rw [show x2.1.met b'.o = m' from ascends_met (x2.1.stops_eq ok2).2.1 hm2, hsk, ← Who.past_alike (W.who_mate m0) hw2] at c2
    have hsite : a.pc = b'.pc := by
      have h3 := congrArg (Option.map Item.pc) hm1
      have h4 := congrArg (Option.map Item.pc) hm2
      rw [← List.getElem?_map, (x.1.stops_eq ok).1] at h3
      rw [← List.getElem?_map, (x2.1.stops_eq ok2).1, ← hsites] at h4
      exact Option.some.inj (h3.symm.trans h4)
    -- what lane `l'` offers
    obtain ⟨pre2, r2, y2, o2, g2, h21, h22, ⟨h23, -⟩, M2⟩ := Item.meets_rec (X.setup _) ((x2.1.stops_eq ok2).2.2 b' hb') I2 (W.coded _) hn2 ((W.val_low _ hx2 rfl).trans (W.isW _)) (fun _ => by rw [W.val_low _ hx2 rfl]; exact W.based _)
    obtain ⟨ins2, h24⟩ := M2.first (X.setup _)
    have h25 := (Guide.own_rec (X := X) (k := pre2.length) (j := 0) hi2).trans ((by rw [h21, List.getElem?_append_right le_rfl, Nat.sub_self] : _ = _).trans h24)
    -- what lane `l` hears
    have hmeets := (x.1.stops_eq ok).2.2 a ha'
    unfold Item.meets at hmeets
    rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at hmeets
    obtain ⟨hon, hmeets⟩ := hmeets
    have A := I1.at_ (W.coded _) hn1 hon
    have T := fun n => W.val_told hx (o := a.o) (k := 0) (d := d) (n := n) (by decide)
    rw [I1.pc, hi] at T
    rw [hi, hargs] at A hmeets
    split at hmeets
    any_goals (first | (cases hmeets; done) | (rename_i he; cases he; done) | (rename_i he _; cases he; done))
    rename_i md1 d1 p1 x0 b0 c0 m1 tx0 bl cl nl e3 e4
    cases e3; cases e4
    have fin : ∀ {q : Fin 32} {o : Bool}, d ≠ p → nl % 2 ^ 32 = full → shflSrc md ((W.at_ κ c w l).2.2.val % 32) bl cl = (q.val, o) → W.val (W.at_ κ c w l) j (told a.o 0) = ty.eval (W.val (W.at_ κ c w l') j) % 2 ^ 32 := by
      intro q o hdp hn hj
      have hql : q.val = l' := by
        rw [← hq, hears, ← hlane l hl]; exact (congrArg (fun p => p.1 % 32) hj).symm.trans rfl |>.symm ▸ (Nat.mod_eq_of_lt q.isLt).symm
      obtain ⟨ins, va, vb, rest, hr, hg⟩ := Guide.goes_well (W := W.toGuide) hi1 hh1 hp1 (fun v _ i' hi' hh' _ => W.paid v i' hi'.le hh') (A.shfl (X.setup _) hdp hn hj) nofun
      obtain ⟨o0, h0⟩ : ∃ o0, ownAt X.all (W.at_ κ c w l) (W.base (W.at_ κ c w l) j + a.o) 0 0 = some (.meet (meetOf (W.at_ κ c w l) (W.st (W.at_ κ c w l) (W.base (W.at_ κ c w l) j + a.o)).meets) o0 ins : Ev Loc) := ⟨_, by rw [Guide.own_rec (X := X) hi1, hr]; rfl⟩
      have hloc : (Job.own ⟨S, (W.at_ κ c w l').1⟩ (.meet (W.at_ κ c w l').2.1.val ((W.at_ κ c w l').2.2.val / 32) full (W.st (W.at_ κ c w l') (W.base (W.at_ κ c w l') j + b'.o)).meets) : Loc) = meetOf (W.at_ κ c w l) (W.st (W.at_ κ c w l) (W.base (W.at_ κ c w l) j + a.o)).meets :=
        Prod.ext (congrArg (fun κ => some κ.val) m0.launch) (by dsimp only [meetOf]; rw [m0.cta, m0.warp, c2, c1])
      have hin := (X.met _ _ 0 0 _ _ ins h0 q _).2 ⟨_, _, _, _, _, h25.trans (congrArg (fun z => some (Ev.meet z _ _)) hloc), Fin.ext ((env_lane (k := ⟨S, _⟩) (t := (W.at_ κ c w l').2)).trans ((hlane l' hl').trans hql.symm))⟩
      rw [hin] at hg
      refine (T _ rfl hg.2.1).trans ?_
      change y2 = _
      rw [h23]
      unfold Item.arg
      rw [← hsite, hi, hbargs]
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq] at hmeets
    obtain ⟨⟨⟨⟨h1', h2'⟩, h3'⟩, rfl⟩, h4'⟩ := hmeets
    split at h4'
    · exact fin h2' h1' (q := ⟨_, h3'⟩) (shfl_idx (Nat.mod_lt _ (by decide)) h3')
    · exact fin h2' h1' (q := ⟨_, Nat.xor_lt_two_pow (n := 5) (Nat.mod_lt _ (by decide)) h3'⟩) (shfl_bfly (Nat.mod_lt _ (by decide)) h3')
    · cases h4'
  · obtain ⟨x, hx, -, -⟩ := hP l hl
    exact (W.val_low _ hx rfl).trans (hat hl).2.2.2
end Lachesis.MegaMhc
