import Kernels.FA4Causal.KeepClear
import Kernels.FA4Causal.RulesOwn

/-! # The few lines that touch the scheduler's words, the handle and the two barriers: their records -/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {s z : State} {r : Rec} {n pt : Nat}

/-- A line without a guard that has a step takes one. -/
theorem takes (h : Setup k d q) {i : Instr Reg} (hp : s.pc < 5840) (hl : line s.pc = (none, i)) (can : Can (env k d t) s i) (hn : Next (env k d t) s r z) : ∃ told pick, Instr.step (env k d t) s told pick i = some (r, z) := by
  have hc := (h.code t (Nat.ble_eq_true_of_le hp)).trans (congrArg some hl)
  rcases hn with hv | hf
  · exact took hc rfl hv
  · obtain ⟨_, _, hv⟩ := can.valid hc rfl; exact (hf.noStep.2 _ _ hv).elim
theorem takes_all (h : Setup k d q) {i : Instr Reg} (hp : s.pc < 5840) (hl : line s.pc = (none, i)) {R : Told → Pick → Rec} {f : Told → Pick → State} {P : Rec → Prop} (key : ∀ told pick, Instr.step (env k d t) s told pick i = some (R told pick, f told pick)) (hn : Next (env k d t) s r z) (hP : ∀ told pick, P (R told pick)) : P r := by
  obtain ⟨told, pick, hr⟩ := takes h hp hl ⟨.all, .all, _, _, key _ _⟩ hn
  rw [← (Prod.mk.inj (Option.some.inj ((key _ _).symm.trans hr))).1]; exact hP _ _

theorem wait_rec (h : Setup k d q) {o m x v : Nat} {a p u : Src Reg} (hp : s.pc < 5840) (hc : line s.pc = (none, .waitLoop .acquire .cta x a .parity p [] x false (some u)))
    (ha : s.val (env k d t) a = some (adr o)) (hb : s.val (env k d t) p = some v) (hu : (s.val (env k d t) u).isSome) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (hv : v = (m + 1) % 2) (hn : Next (env k d t) s r z) : ∃ v u, r = waitRec t.1 o m v u := by
  obtain ⟨u', hu⟩ := Option.isSome_iff_exists.1 hu
  have he := eightOwn h t (.inl rfl) rfl ho
  refine takes_all h (P := fun r => ∃ v u, r = waitRec t.1 o m v u) (R := fun told _ => waitRec t.1 o m (told.own 0) (told.own 1)) (f := fun _ _ => (s.set x 1).adv) hp hc (fun told pick => ?_) hn fun _ _ => ⟨_, _, rfl⟩
  have e2 : (Exits (env k d t) x false (s.set x 1) && (some (s.set x 0)).any (!Exits (env k d t) x false ·)) = true := by simp [Exits, Guard.eval, TState.val, TState.set]
  change ((s.val (env k d t) a).bind fun A => ((env k d t).mbar (.sp .shared) A).bind fun l => ((s.val (env k d t) u).map some).bind fun _ => (some (s.set x 1)).bind fun s1 =>
    (guard ((Exits (env k d t) x false s1 && (some (s.set x 0)).any (!Exits (env k d t) x false ·)) = true) : Option Unit).bind fun _ => (s.val (env k d t) p).bind fun B =>
      some ((⟨[[.acc ⟨l, .read (.strong .relaxed .cta) (.test (.parity (Phase.odd .parity B))) (told.own 0)⟩], [.acc ⟨l, .read (.strong .acquire .cta) (.wait (.parity (Phase.odd .parity B))) (told.own 1)⟩]], []⟩ : Rec), s1.adv)) = _
  rw [ha, Option.bind_some, he, Option.bind_some, hu, Option.map_some, Option.bind_some, Option.bind_some, e2, hb, waitRec, ← par_odd hv]; rfl

theorem arrive_rec (h : Setup k d q) {o x tx : Nat} {w : Win} {a c e : Src Reg} (hp : s.pc < 5840) (hc : line s.pc = (none, .arrive (.strong (.relaxed, .release) .cta) w x a c e)) (hw : w = .sp .shared ∨ w = .cluster)
    (ha : s.val (env k d t) a = some (adr o)) (h1 : s.val (env k d t) c = some 1) (hb : s.val (env k d t) e = some tx) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (ht : tx < 2 ^ 32) (hn : Next (env k d t) s r z) : ∃ v, r = arriveRec t.1 o tx v := by
  refine takes_all h (P := fun r => ∃ v, r = arriveRec t.1 o tx v) (R := fun told _ => arriveRec t.1 o tx (told.own 0)) (f := fun told pick => (s.set x (Phase.state (told.own 0) (pick.num 0))).adv) hp hc (fun told pick => ?_) hn fun _ _ => ⟨_, rfl⟩
  simp only [Instr.step, ha, h1, hb, eightOwn h t hw rfl ho, show mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ from rfl, Option.bind_eq_bind, Option.bind_some, Nat.mod_eq_of_lt ht]; rfl

theorem init_rec (h : Setup k d q) {o cnt : Nat} {a c : Src Reg} (hp : s.pc < 5840) (hc : line s.pc = (none, .mbInit a c)) (ha : s.val (env k d t) a = some (adr o)) (hb : s.val (env k d t) c = some cnt) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0)
    (hv : 0 < cnt ∧ cnt ≤ 512) (hn : Next (env k d t) s r z) : ∃ n : MbCount, n.1 = cnt ∧ r = ⟨[[.acc ⟨mb t.1 o, .fresh n⟩]], []⟩ := by
  have hu : mbCount (cnt % 2 ^ 32) = some ⟨cnt, by omega⟩ := by rw [Nat.mod_eq_of_lt (by omega), mbCount, dite_eq_left (by omega)]
  refine takes_all h (P := fun r => ∃ n : MbCount, n.1 = cnt ∧ r = ⟨[[.acc ⟨mb t.1 o, .fresh n⟩]], []⟩) (R := fun _ _ => ⟨[[.acc ⟨mb t.1 o, .fresh ⟨cnt, by omega⟩⟩]], []⟩) (f := fun _ _ => s.adv) hp hc (fun told pick => ?_) hn fun _ _ => ⟨_, rfl, rfl⟩
  simp only [Instr.step, ha, hb, eightOwn h t (.inl rfl) rfl ho, hu, Option.bind_eq_bind, Option.bind_some]; rfl

theorem fence_rec (h : Setup k d q) {f : Fence} (hp : s.pc < 5840) (hc : line s.pc = (none, .fence f)) (hn : Next (env k d t) s r z) : r = ⟨[[.fence f]], []⟩ := by
  exact takes_all h (P := fun r => r = ⟨[[.fence f]], []⟩) (R := fun _ _ => ⟨[[.fence f]], []⟩) (f := fun _ _ => s.adv) hp hc (fun _ _ => rfl) hn fun _ _ => rfl

theorem told_rec (h : Setup k d q) {x y : Nat} {a : Src Reg} (hp : s.pc < 5840) (hc : line s.pc = (none, .ld .weak (.sp .shared) 8 [x, y] a)) (ha : s.val (env k d t) a = some (adr answerAt)) (hn : Next (env k d t) s r z) : ∃ v v', r = toldRec t.1 v v' := by
  have he : (env k d t).elems (.sp .shared) 8 2 (adr answerAt) = some [by_ t.1 answerAt 8, by_ t.1 (answerAt + 8) 8] := elems_own h t (o := answerAt) (by decide) (by decide) (by decide)
  refine takes_all h (P := fun r => ∃ v v', r = toldRec t.1 v v') (R := fun told _ => toldRec t.1 (told.own 0) (told.own 1)) (f := fun told pick => ((s.set x ((told.own 0).loaded 8 (pick.num 0))).set y ((told.own 1).loaded 8 (pick.num 1))).adv) hp hc (fun told pick => ?_) hn fun _ _ => ⟨_, _, rfl⟩
  simp only [Instr.step, loadStep, ha, List.length_cons, List.length_nil, Nat.zero_add, he, Option.bind_eq_bind, Option.bind_some]; rfl

theorem ask_rec (h : Setup k d q) {a a' : Src Reg} (hp : s.pc < 5840) (hc : line s.pc = (none, .tryCancel a a' true)) (ha : s.val (env k d t) a = some (adr answerAt)) (hb : s.val (env k d t) a' = some (adr answered)) (hn : Next (env k d t) s r z) :
    ∃ x u, r = askRec t.1 x u := by
  have w : (env k d t).dests (.sp .shared) (some (env k d t).everyCta) = [(.cluster, fun n => (guard ((env k d t).locate (.sp .shared) 1 n).isSome : Option Unit).bind fun _ => (env k d t).mapa n 0)] := by
    have m0 : ∀ r < 32, (env k d t).mapa (env k d t).window r = if r = 0 then some 0 else none := fun r _ => by
      rw [h.window]
      change mapaOf (PTX.vol k.cluster) _ _ = _
      rw [h.vol, mapaOf]
      by_cases e : r = 0
      · subst e; simp
      · simp [e]
    have e : (env k d t).everyCta = 1 := by
      unfold Env.everyCta
      rw [List.filter_congr (q := fun r => r == 0) fun r hr => by rw [m0 r (List.mem_range.1 hr)]; by_cases e : r = 0 <;> simp [e]]
      rfl
    rw [e]; rfl
  have own {o : Nat} (ho : o < smBytes) : ((guard ((env k d t).locate (.sp .shared) 1 (adr o)).isSome : Option Unit).bind fun _ => (env k d t).mapa (adr o) 0) = some (adr o) := by
    rw [h.own t (.inl rfl) ho (Nat.mod_one _) (Nat.mod_one _), h.mapa t (by rw [adr_eq]; have : smBytes = 232448 := rfl; omega)]; rfl
  have h16 : (env k d t).bytes .cluster 16 16 (adr answerAt) = some (by_ t.1 answerAt 16) := by rw [by_]; exact h.bytesOwn t (.inr rfl) (by decide) (by decide) (by decide) (by decide)
  have h8 := eightOwn h t (o := answered) (.inr rfl) rfl (by decide)
  refine takes_all h (P := fun r => ∃ x u, r = askRec t.1 x u) (R := fun told pick => askRec t.1 (pick.num 0) (told.unit 0 0)) (f := fun _ _ => s.adv) hp hc (fun told pick => ?_) hn fun _ _ => ⟨_, _, rfl⟩
  simp [Instr.step, ha, hb, w, own (show answerAt < smBytes by decide), own (show answered < smBytes by decide), h16, h8, askRec]

/-! ## Meetings -/

theorem sync_else {μ x : Nat} {ord : Bool} {told : Told} : ∀ st ∈ syncEvs (env k d t) s μ x ord told, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, Else l := fun st hst a ha l hl => by
  have : l = (env k d t).meet μ s.meets := by
    simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl <;> simp [meetEv] at ha <;> subst ha <;> simpa using hl
  rw [this]; exact meet_else (k := k) (d := d) (t := t) _ _

/-- A meeting that goes on in any case makes its record, or it was heard wrongly, and touches nothing. -/
theorem meet_rec (h : Setup k d q) {i : Instr Reg} {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {s' : State} (hr : meetStep (env k d t) s i x ord told pick rest (some s') ok = some (r, z)) :
    r = ⟨syncEvs (env k d t) s (i.maskAt (env k d t) s) x ord told ++ rest, []⟩ ∨ (Clear t.1 r ∧ (i.holds = true → z.pc = 5840)) := by
  rcases meetStep_cases hr with ⟨-, h1, -⟩ | ⟨-, rfl, rfl⟩
  · exact .inl h1
  · exact .inr ⟨⟨by simp [meetEv], by simp⟩, fun e => by simp [TState.past, e, h.length t]⟩

/-- A meeting of the block's barrier `b`. -/
def Cross (c : Nat) (b : BarId) (n n' : Nat) (w : Bool) (r : Rec) : Prop := ∃ (rest : List (List (Ev Loc))) (u v : Val), r.unit = [] ∧ (∀ st ∈ rest, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, Else l) ∧
  r.own = rest ++ [[.acc ⟨[.bar c b], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 n' 1) none u⟩]] ++ if w then [[.acc ⟨[.bar c b], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩]] else []

theorem bar_rec (h : Setup k d q) {i : Fin 16} {cnt : Nat} {f : BarForm Reg} {w : Bool} (hp : s.pc < 5840) (hc : line s.pc = (none, .bar (.imm i.val) (.imm cnt) f)) (hc' : cnt = 0 ∨ cnt = 416)
    (hf : (f = .sync ∧ w = true) ∨ (f = .arrive ∧ w = false ∧ cnt ≠ 0)) (hn : Next (env k d t) s r z) : Cross t.1 i cnt (if cnt = 0 then 512 else cnt) w r ∨ (Clear t.1 r ∧ (w = true → z.pc = 5840)) := by
  have hid : s.barId (env k d t) (.imm i.val) = some i := bar_id i.isLt rfl
  have hsz : (env k d t).ctaSize = 512 := by
    change 32 * ((k.nthreads + 31) / 32) = 512
    rw [h.nthreads]
  have hk : (env k d t).barCount (cnt % 2 ^ 32) (f != .arrive) = some (if cnt = 0 then 512 else cnt) := by
    rcases hf with ⟨rfl, -⟩ | ⟨rfl, -, h0⟩ <;> rcases hc' with rfl | rfl <;> first | exact (h0 rfl).elim | simp [Env.barCount, hsz]
  have hm : cnt % 2 ^ 32 = cnt := by rcases hc' with rfl | rfl <;> rfl
  have key (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.bar (.imm i.val) (.imm cnt) f) =
      meetStep (env k d t) s (.bar (.imm i.val) (.imm cnt) f) i.val false told pick ([[.acc ⟨[.bar t.1 i], .rmw (.strong (.relaxed, .release) .cta) (.bar (cnt, none) 0 (if cnt = 0 then 512 else cnt) 1) none (told.own 2)⟩]] ++
        if w then [[.acc ⟨[.bar t.1 i], .read (.strong .acquire .cta) (.wait (.past (told.own 2).phase)) (told.own 3)⟩]] else []) (some s) (ArgOk i.val told.ins) := by
    change ((s.barId (env k d t) (.imm i.val)).bind fun id => (some cnt).bind fun kk => ((env k d t).barCount (kk % 2 ^ 32) (f != .arrive)).bind fun c => _) = _
    rw [hid, Option.bind_some, Option.bind_some, hk, Option.bind_some]
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> simp only [barEvs, weight_one h, hm] <;> rfl
  obtain ⟨told, pick, hr⟩ := takes h hp hc (let ⟨r, z, e⟩ := meet_can (t := t) (by rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl); ⟨.all, .all, r, z, (key .all .all).trans e⟩) hn
  rw [key] at hr
  rcases meet_rec h hr with rfl | ⟨h1, h2⟩
  · exact .inl ⟨_, _, _, rfl, sync_else, (List.append_assoc ..).symm⟩
  · exact .inr ⟨h1, fun e => h2 (by rcases hf with ⟨rfl, -⟩ | ⟨-, e', -⟩; exacts [rfl, by rw [e] at e'; cases e'])⟩

/-- The allocation of Tensor Memory writes the handle, 0, and touches no word of the scheduler's and no barrier. -/
def Allocs (c : Nat) (r : Rec) : Prop := r.unit = [] ∧ ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → (∀ l ∈ a.fp, Else l) ∨ ∃ b, a = ⟨by_ c handleAt 4, .write .weak (32 * b)⟩ ∧ 32 * b % 2 ^ 32 = 0
theorem alloc_rec (h : Setup k d q) {a a' : Src Reg} (hp : s.pc < 5840) (hc : line s.pc = (none, .alloc a a')) (ha : s.val (env k d t) a = some (adr handleAt)) (hb : s.val (env k d t) a' = some 512) (hn : Next (env k d t) s r z) : Allocs t.1 r ∨ Clear t.1 r := by
  have he : (env k d t).bytes (.sp .shared) 4 4 (adr handleAt) = some (by_ t.1 handleAt 4) := by rw [by_]; exact h.bytesOwn t (.inl rfl) (by decide) (by decide) (by decide) (by decide)
  have key (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.alloc a a') =
      (if ln t = 0 then (guard ((Cond.room 16).eval (told.own 2) = some true → (told.own 2).fits (pick.num 0) 16 = true) : Option Unit).bind fun _ => (env k d t).span (32 * pick.num 0) 128 512 else some []).bind fun cs =>
      meetStep (env k d t) s (.alloc a a') (Nat.pair 512 (adr handleAt)) false told pick ((if ln t = 0 then [[.acc ⟨[.alloc t.1 1], .rmw .weak (.alloc (pick.num 0) 16) (some (.wait (.room 16))) (told.own 2)⟩], [.acc ⟨cs, .rmw .weak (.alloc (pick.num 0) 16) none (told.own 4)⟩],
        [.acc ⟨by_ t.1 handleAt 4, .write .weak (32 * pick.num 0)⟩], allocAgain t.1 (wp t) s.meets (told.own 5)] else []) ++ [allocLast t.1 (wp t) s.meets (told.own 6)]) (some s) (ArgOk (Nat.pair 512 (adr handleAt)) told.ins) := by
    have hm : (env k d t).meet full s.meets = .meet t.1 (wp t) full s.meets := rfl
    simp only [Instr.step, alloc_eq h, side_eq h, no_pair h, sides_eq h, tcStep, leads h, ha, hb, he, hm, h.peers t, show nUnits 512 = some 16 from rfl, show unitCols * 16 = 512 from rfl, show unitCols = 32 from rfl, show tmemLanes = 128 from rfl, Option.bind_eq_bind, Option.bind_some,
      show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.map_nil, List.nil_append, List.append_nil]
    by_cases e : ln t = 0
    · simp only [e, decide_true, ↓reduceIte, List.mapM_cons, List.mapM_nil, Side.own, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      by_cases g : (Cond.room 16).eval (told.own 2) = some true → (told.own 2).fits (pick.num 0) 16 = true
      swap
      · simp only [guard, ite_eq_right g, Option.failure_eq_none, Option.bind_none]
      simp only [guard, ite_eq_left g, Option.pure_def, Option.bind_some]
      cases (env k d t).span (32 * pick.num 0) 128 512 with
      | none => rfl
      | some cs =>
        have : cs.mapM (fun l => some l) = some cs := by simpa using mapM_all (f := fun l : Loc => some l) (g := id) (l := cs) fun _ _ => rfl
        simp [this, allocAgain, allocLast]
    · simp [e, allocLast]
  have can : Can (env k d t) s (.alloc a a') := by
    have k1 := key .all .all
    by_cases e : ln t = 0
    · rw [ite_eq_left e, show (guard ((Cond.room 16).eval (Told.all.own 2) = some true → (Told.all.own 2).fits (Pick.all.num 0) 16 = true) : Option Unit) = some () from rfl, Option.bind_some, show (env k d t).span (32 * Pick.all.num 0) 128 512 = some (cells t.1) from span_all (d := d), Option.bind_some] at k1
      obtain ⟨r, z, e⟩ := meet_can (t := t) (d := d) (s := s) (i := .alloc a a') rfl; exact ⟨_, _, r, z, k1.trans e⟩
    · rw [ite_eq_right e, Option.bind_some] at k1
      obtain ⟨r, z, e⟩ := meet_can (t := t) (d := d) (s := s) (i := .alloc a a') rfl; exact ⟨_, _, r, z, k1.trans e⟩
  obtain ⟨told, pick, hr⟩ := takes h hp hc can hn
  rw [key] at hr
  obtain ⟨cs, hcs, hr⟩ := Option.bind_eq_some_iff.1 hr
  rcases meet_rec h hr with rfl | ⟨h1, -⟩
  · refine .inl ⟨rfl, fun st hst a ha => ?_⟩
    rcases List.mem_append.1 hst with hst | hst
    · exact .inl (sync_else st hst a ha)
    have me : ∀ l ∈ [Loc.meet t.1 (wp t) full s.meets], Else l := fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact .of nofun nofun
    rcases List.mem_append.1 hst with hst | hst
    · by_cases e : ln t = 0
      · rw [ite_eq_left e] at hst hcs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
        obtain ⟨-, -, hcs⟩ := Option.bind_eq_some_iff.1 hcs
        rcases hst with rfl | rfl | rfl | rfl <;> simp only [allocAgain, List.mem_singleton, Ev.acc.injEq] at ha <;> subst ha
        · exact .inl fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact .of nofun nofun
        · refine .inl fun l hl => ?_
          obtain ⟨_, -, hl⟩ := mapM_mem hcs l hl
          exact tmem_else hl
        · exact .inr ⟨_, rfl, span_zero hcs⟩
        · exact .inl me
      · rw [ite_eq_right e] at hst; cases hst
    · obtain rfl := List.mem_singleton.1 hst
      simp only [allocLast, List.mem_singleton, Ev.acc.injEq] at ha; subst ha
      exact .inl me
  · exact .inr h1
end Lachesis.FA4Causal
