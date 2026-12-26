import Kernels.FA4Causal.Noted
import Kernels.FA4Causal.Slim

/-! # The rules again, on the plan that keeps note of the words

A script copied the rules of the lines that are not noted.
-/

namespace Lachesis.FA4Causal.V
open Front Flow

variable {po : Post} {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {n pc m tt j s : Nat} {b b' : Regs} {F : List Entry} {g : Guard Reg} {i : Instr Reg}

/-- A line that makes the next entry's record. -/
theorem Go.actN (h : Setup k d q) {i : Instr Reg} {x : Entry} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, i))
    (can : ∀ s, At s pc m b → Can (env k d t) s i)
    (did : ∀ s r z, At s pc m b → Took (env k d t) s i r z → Shape k q t.1 (wp t) (ln t) m x.act r ∧ (Bad x.act r → r.fails = true) ∧
      (Right t.1 (wp t) m x.act r → Heeds x.act r → Did k q t.1 (wp t) (ln t) m x.act r ∧ ∃ ws po', Then k d q t ⟨x, m⟩ r ws po po' ∧ ∃ pc' b', At z pc' (m + x.act.meets) b' ∧ Go po' k d q t n pc' (m + x.act.meets) b' F)) :
    Go po k d q t (n + 1) pc m b (x :: F) := by
  refine .step (h.text t) hp hc can fun s r z hs ht _ => ?_
  obtain ⟨h1, hb, h2⟩ := did s r z hs ht
  by_cases ho : Right t.1 (wp t) m x.act r ∧ Heeds x.act r
  · obtain ⟨hd, ws, po', hn, pc', b', hz, cont⟩ := h2 ho.1 ho.2
    rw [hz.mt]
    exact .inl ⟨some (⟨x, m⟩, ws), (F, po'), pc', b', Rest, ⟨⟨rfl, rfl, hd, ho, rfl⟩, hn⟩, hz, cont⟩
  · exact .inr ⟨some (⟨x, m⟩, []), ⟨F, rfl⟩, rfl, h1, ho, hb⟩
/-- A line that is no meeting. -/
theorem Go.oneN (h : Setup k d q) {i : Instr Reg} {x : Entry} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, i)) (hsite : x.act.site = none)
    (can : ∀ s, At s pc m b → Can (env k d t) s i)
    (did : ∀ s r z, At s pc m b → Took (env k d t) s i r z → Did k q t.1 (wp t) (ln t) m x.act r ∧ (Heeds x.act r → ∃ ws po', Then k d q t ⟨x, m⟩ r ws po po' ∧ ∃ b', At z (pc + 1) m b' ∧ Go po' k d q t n (pc + 1) m b' F)) :
    Go po k d q t (n + 1) pc m b (x :: F) := by
  have hz : x.act.meets = 0 := by rw [Act.meets, hsite]; rfl
  refine .actN h hp hc can fun s r z hs ht => ?_
  obtain ⟨hd, hk⟩ := did s r z hs ht
  rw [hz]
  exact ⟨.plain hsite hd, fun hb => (by rw [Bad, hsite] at hb; cases hb.1), fun _ hh => ⟨hd, let ⟨ws, po', hn, b', hz', cont⟩ := hk hh; ⟨ws, po', hn, _, b', hz', cont⟩⟩⟩
theorem Go.one (h : Setup k d q) {i : Instr Reg} {x : Entry} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, i)) (hsite : x.act.site = none)
    (can : ∀ s, At s pc m b → Can (env k d t) s i)
    (did : ∀ s r z, At s pc m b → Took (env k d t) s i r z → Did k q t.1 (wp t) (ln t) m x.act r ∧ (Heeds x.act r → ∃ b', At z (pc + 1) m b' ∧ Go po k d q t n (pc + 1) m b' F))
    (hn : worded x.act = false := by rfl) : Go po k d q t (n + 1) pc m b (x :: F) :=
  .oneN h hp hc hsite can fun s r z hs ht => let ⟨h1, h2⟩ := did s r z hs ht
    ⟨h1, fun a => ⟨[], po, by unfold Then; rw [hn]; rfl, h2 a⟩⟩
/-- A noted line that is no meeting, by its step. -/
theorem Go.doesN (h : Setup k d q) {i : Instr Reg} {x : Entry} {R : Told → Pick → Rec} {f : Told → Pick → State → State} {ws : Told → Pick → List Nat} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, i)) (hsite : x.act.site = none) (hw : worded x.act = true)
    (key : ∀ s, At s pc m b → ∀ told pick, Instr.step (env k d t) s told pick i = some (R told pick, f told pick s))
    (did : ∀ told pick, Did k q t.1 (wp t) (ln t) m x.act (R told pick)) (fits : ∀ told pick, Fits k q t.1 (wp t) (ln t) m x.act (R told pick) (ws told pick))
    (hz : ∀ s told pick, At s pc m b → ∃ b', At (f told pick s) (pc + 1) m b' ∧ Go (fun ns => po (⟨x.t, x.j, x.s, ws told pick⟩ :: ns)) k d q t n (pc + 1) m b' F) :
    Go po k d q t (n + 1) pc m b (x :: F) :=
  .oneN h hp hc hsite (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨told, pick, hr⟩ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs _ _).symm.trans hr))
    exact ⟨did _ _, fun _ => ⟨ws told pick, _, by unfold Then; rw [hw]; exact ⟨fits told pick, rfl⟩, hz s told pick hs⟩⟩

theorem Go.meetN (h : Setup k d q) {i : Instr Reg} {a : Act} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, i)) (hsite : a.site = some pc)
    (hk : i.mask = some (.imm full)) (hn : a.issues = none) (hh : ∀ r, Heeds a r)
    (step : ∀ s, At s pc m b → (∃ (told : Told) (pick : Pick) (x : Nat) (ord ok : Bool) (rest : List (List (Ev Loc))) (s' : Option State), Instr.step (env k d t) s told pick i = meetStep (env k d t) s i x ord told pick rest s' ok) ∧
      ∀ told pick r z, Instr.step (env k d t) s told pick i = some (r, z) → ∃ (x : Nat) (ord ok : Bool) (rest : List (List (Ev Loc))) (s' : Option State), meetStep (env k d t) s i x ord told pick rest s' ok = some (r, z) ∧
        (∀ v ∈ a.off (wp t) (ln t), x = v) ∧ ord = a.ord ∧ (Fine (wp t) a told.ins → ok = true) ∧
        ((∀ i : Fin 32, ∃ o', told.ins i = some o' ∧ a.site = some o'.site ∧ ∀ v ∈ a.off (wp t) i, o'.arg = v) → a.Says told.ins →
          Did k q t.1 (wp t) (ln t) m a ⟨met t.1 (wp t) m pc x ord told ++ rest, []⟩ ∧ ∃ s'', s' = some s'' ∧ ∃ ws po', Then k d q t ⟨⟨tt, j, s_, a⟩, m⟩ ⟨met t.1 (wp t) m pc x ord told ++ rest, []⟩ ws po po' ∧
            ∃ pc' b', At { s''.adv with meets := s.meets + 1 } pc' (m + 1) b' ∧ Go po' k d q t n pc' (m + 1) b' F)) :
    Go po k d q t (n + 1) pc m b (⟨tt, j, s_, a⟩ :: F) := by
  have hmt : a.meets = 1 := by rw [Act.meets, hsite]; rfl
  refine .actN h hp hc (fun s hs => ?_) fun s r z hs ⟨told, pick, hr⟩ => ?_
  · obtain ⟨⟨told, pick, x, ord, ok, rest, s', e⟩, -⟩ := step s hs
    obtain ⟨r, z, hr⟩ := meet_can (t := t) (d := d) (s := s) (x := x) (ord := ord) (ok := ok) (told := told) (pick := pick) (rest := rest) (s' := s') hk
    exact ⟨told, pick, r, z, e.trans hr⟩
  · obtain ⟨x, ord, ok, rest, s', hr, ha, hd, hok, hgo⟩ := (step s hs).2 told pick r z hr
    rcases meet_split h hs hk hr with ⟨rfl, hbad⟩ | ⟨rest', rfl, hz⟩
    · have hb : ¬Fine (wp t) a told.ins := fun hf => by
        rw [hok hf, Bool.and_true, hf.ok (by rw [hs.pc]; exact hsite)] at hbad
        cases hbad
      exact ⟨.bad hsite ha hb hn, fun _ => rfl, fun ho _ => (hb (fine_of (ho _ (.head _) _ _ (.head _)))).elim⟩
    · subst hd
      refine ⟨.met hsite ha hn, fun hb => (hb.2 _ (.head _) _ (.tail _ (.head _))).elim, fun ho _ => ?_⟩
      obtain ⟨hd, s'', hs'', ws, po', ht, pc', b', hz', cont⟩ := hgo ho.met.1 ho.met.2
      obtain ⟨rfl, rfl⟩ := hz s'' hs''
      rw [hmt]
      exact ⟨hd, ws, po', ht, pc', b', hz', cont⟩
theorem Go.meet (h : Setup k d q) {i : Instr Reg} {a : Act} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, i)) (hsite : a.site = some pc)
    (hk : i.mask = some (.imm full)) (hn : a.issues = none) (hh : ∀ r, Heeds a r)
    (step : ∀ s, At s pc m b → (∃ (told : Told) (pick : Pick) (x : Nat) (ord ok : Bool) (rest : List (List (Ev Loc))) (s' : Option State), Instr.step (env k d t) s told pick i = meetStep (env k d t) s i x ord told pick rest s' ok) ∧
      ∀ told pick r z, Instr.step (env k d t) s told pick i = some (r, z) → ∃ (x : Nat) (ord ok : Bool) (rest : List (List (Ev Loc))) (s' : Option State), meetStep (env k d t) s i x ord told pick rest s' ok = some (r, z) ∧
        (∀ v ∈ a.off (wp t) (ln t), x = v) ∧ ord = a.ord ∧ (Fine (wp t) a told.ins → ok = true) ∧
        ((∀ i : Fin 32, ∃ o', told.ins i = some o' ∧ a.site = some o'.site ∧ ∀ v ∈ a.off (wp t) i, o'.arg = v) → a.Says told.ins →
          Did k q t.1 (wp t) (ln t) m a ⟨met t.1 (wp t) m pc x ord told ++ rest, []⟩ ∧ ∃ s'', s' = some s'' ∧ ∃ pc' b', At { s''.adv with meets := s.meets + 1 } pc' (m + 1) b' ∧ Go po k d q t n pc' (m + 1) b' F))
    (hq : worded a = false := by rfl) : Go po k d q t (n + 1) pc m b (⟨tt, j, s_, a⟩ :: F) :=
  .meetN h hp hc hsite hk hn hh fun s hs => ⟨(step s hs).1, fun told pick r z hr =>
    let ⟨x, ord, ok, rest, s', h1, h2, h3, h5, h6⟩ := (step s hs).2 told pick r z hr
    ⟨x, ord, ok, rest, s', h1, h2, h3, h5, fun a b => let ⟨h7, s'', h8, h9⟩ := h6 a b; ⟨h7, s'', h8, [], po, by unfold Then; rw [hq]; rfl, h9⟩⟩⟩

/-- A line under a guard that holds is as one without; under one that fails nothing happens. -/
theorem Go.no {r : Reg} (h : Setup k d q) (hp : Nat.blt pc 5840 = true) (hc : line pc = (some (r, true), i)) (hr : b.lookup r = some 0)
    (cont : Go po k d q t n (pc + 1) m b F) : Go po k d q t (n + 1) pc m b F := .skip (h.text t) hp hc (fun s hs => by rw [hs.guard hr]; rfl) cont
/-- Keep some registers, each by `rfl`. -/
theorem Go.keep (hb : Keeps b b') (h : Go po k d q t n pc m b' F) : Go po k d q t n pc m b F := .sel hb h
/-- A field of a parameter. -/
theorem Go.par (h : Setup k d q) {w x a i o : Nat} {v : Var} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .ld .weak (.sp .param) w [x] (.imm a))) (ea : a = 2 ^ 18 * (i + 1) + o) (hv : pars[i]? = some v)
    (ho : o + w ≤ v.size ∧ 0 < w ∧ o % w = 0 ∧ v.align % w = 0 ∧ 2 ^ 18 * (i + 1) % w = 0) (hw : w = 1 ∨ w = 4 ∨ w = 8) (cont : Go po k d q t n (pc + 1) m ((x, (k.arg i).field o w) :: b) F) : Go po k d q t (n + 1) pc m b F := by
  subst ea
  obtain ⟨h1, h2, h3, h4, h5⟩ := ho
  have he : (env k d t).bytes (.sp .param) w w (2 ^ 18 * (i + 1) + o) = some (parFp i o w) := h.parBytes t v hv h1 h2 h3 h4 h5
  have key : ∀ s told pick, Instr.step (env k d t) s told pick (.ld .weak (.sp .param) w [x] (.imm (2 ^ 18 * (i + 1) + o))) =
      some (⟨[[.acc ⟨parFp i o w, .read .weak .ret (told.own 0)⟩]], []⟩, (s.set x ((told.own 0).loaded w (pick.num 0))).adv) := fun s told pick => by
    simp only [Instr.step, loadStep, show s.val (env k d t) (.imm (2 ^ 18 * (i + 1) + o)) = some (2 ^ 18 * (i + 1) + o) from rfl, List.length_singleton, Env.elems_one, he, Option.bind_eq_bind, Option.bind_some, Option.map_some]; rfl
  refine .step (h.text t) hp hc (fun s _ => ⟨.all, .all, _, _, key s _ _⟩) fun s r z hs ⟨told, pick, hr⟩ _ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s told pick).symm.trans hr))
  have quiet : Quiet ⟨[[.acc ⟨parFp i o w, .read .weak .ret (told.own 0)⟩]], []⟩ := ⟨rfl, .inr ⟨_, rfl, fun y hy => by
    cases List.mem_singleton.1 hy
    exact ⟨by simp [parFp]; omega, parFp_fixed hv h1⟩⟩⟩
  by_cases hh : Heard k d ⟨[[.acc ⟨parFp i o w, .read .weak .ret (told.own 0)⟩]], []⟩
  · refine .inl ⟨none, (F, po), pc + 1, _, Rest, ⟨quiet, hh, hs.mt, rfl⟩, ?_, by change Go po k d q t n (pc + 1) s.meets _ F; rw [hs.mt]; exact cont⟩
    · have := (hs.set x ((told.own 0).loaded w (pick.num 0))).next
      rw [heard_par h hv h1 hh (.head _) (.head _)] at this ⊢
      exact ⟨this.pc, rfl, this.kn, this.rest⟩
  · exact .inr ⟨none, quiet, hh⟩
/-- Two bytes of a parameter. -/
theorem Go.par2 (h : Setup k d q) {x y a i o : Nat} {v : Var} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .ld .weak (.sp .param) 1 [x, y] (.imm a))) (ea : a = 2 ^ 18 * (i + 1) + o) (hv : pars[i]? = some v)
    (ho : o + 2 ≤ v.size ∧ o % 2 = 0) (hxy : x ≠ y) (cont : Go po k d q t n (pc + 1) m ((y, (k.arg i).field (o + 1) 1) :: (x, (k.arg i).field o 1) :: b) F) : Go po k d q t (n + 1) pc m b F := by
  subst ea
  obtain ⟨h1, h2⟩ := ho
  have al : v.align % 2 = 0 := (by decide : ∀ v ∈ pars, v.align % 2 = 0) v (List.mem_of_getElem? hv)
  have he : (env k d t).elems (.sp .param) 1 2 (2 ^ 18 * (i + 1) + o) = some [parFp i o 1, parFp i (o + 1) 1] := by
    have e0 := h.par t v hv (show o < v.size by omega) (al := 2) h2 al (by omega)
    have e1 := h.par t v hv (show o < v.size by omega) (al := 1) (Nat.mod_one _) (Nat.mod_one _) (Nat.mod_one _)
    have e2 := h.par t v hv (show o + 1 < v.size by omega) (al := 1) (Nat.mod_one _) (Nat.mod_one _) (Nat.mod_one _)
    rw [← Nat.add_assoc] at e2
    generalize 2 ^ 18 * (i + 1) + o = A at e0 e1 e2 ⊢
    simp [Env.elems, e0, e1, e2, List.range_succ, parFp, guard]
  have key : ∀ s told pick, Instr.step (env k d t) s told pick (.ld .weak (.sp .param) 1 [x, y] (.imm (2 ^ 18 * (i + 1) + o))) =
      some (⟨[[.acc ⟨parFp i o 1, .read .weak .ret (told.own 0)⟩, .acc ⟨parFp i (o + 1) 1, .read .weak .ret (told.own 1)⟩]], []⟩, ((s.set x ((told.own 0).loaded 1 (pick.num 0))).set y ((told.own 1).loaded 1 (pick.num 1))).adv) := fun s told pick => by
    simp only [Instr.step, loadStep, show s.val (env k d t) (.imm (2 ^ 18 * (i + 1) + o)) = some (2 ^ 18 * (i + 1) + o) from rfl, List.length_cons, List.length_nil, Nat.zero_add, he, Option.bind_eq_bind, Option.bind_some]; rfl
  refine .step (h.text t) hp hc (fun s _ => ⟨.all, .all, _, _, key s _ _⟩) fun s r z hs ⟨told, pick, hr⟩ _ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s told pick).symm.trans hr))
  have quiet : Quiet ⟨[[.acc ⟨parFp i o 1, .read .weak .ret (told.own 0)⟩, .acc ⟨parFp i (o + 1) 1, .read .weak .ret (told.own 1)⟩]], []⟩ := ⟨rfl, .inr ⟨_, rfl, fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨by simp [parFp], parFp_fixed hv (by omega)⟩
    · exact ⟨by simp [parFp], parFp_fixed hv (by omega)⟩⟩⟩
  by_cases hh : Heard k d ⟨[[.acc ⟨parFp i o 1, .read .weak .ret (told.own 0)⟩, .acc ⟨parFp i (o + 1) 1, .read .weak .ret (told.own 1)⟩]], []⟩
  · refine .inl ⟨none, (F, po), pc + 1, _, Rest, ⟨quiet, hh, hs.mt, rfl⟩, ?_, by change Go po k d q t n (pc + 1) s.meets _ F; rw [hs.mt]; exact cont⟩
    · have := ((hs.set x ((told.own 0).loaded 1 (pick.num 0))).set y ((told.own 1).loaded 1 (pick.num 1))).next
      rw [heard_par h hv (by omega) hh (.head _) (.head _), heard_par h hv (by omega) hh (.head _) (.tail _ (.head _))] at this ⊢
      exact ⟨this.pc, rfl, this.kn, this.rest⟩
  · exact .inr ⟨none, quiet, hh⟩
/-- A line that makes no record, by its step. -/
theorem Go.quiet (h : Setup k d q) {i : Instr Reg} {b' : Regs} {f : State → State} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, i))
    (key : ∀ s, At s pc m b → ∀ told pick, Instr.step (env k d t) s told pick i = some (⟨[], []⟩, f s)) (hf : ∀ s, At s pc m b → At (f s) (pc + 1) m b')
    (cont : Go po k d q t n (pc + 1) m b' F) : Go po k d q t (n + 1) pc m b F :=
  .silent (h.text t) hp hc (fun _ _ => rfl) (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨_, _, hr⟩ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs _ _).symm.trans hr))
    exact ⟨rfl, b', hf s hs, cont⟩
/-- `mapa` to the only block of the cluster. -/
theorem Go.mapa (h : Setup k d q) {x v : Nat} {a : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .mapa x a (.imm 0))) (ha : opd 0 b a = some v) (hv : v < 2 ^ 24)
    (cont : Go po k d q t n (pc + 1) m ((x, v) :: b) F) : Go po k d q t (n + 1) pc m b F :=
  .quiet h (f := fun s => (s.set x v).adv) hp hc (fun s hs _ _ => by
    simp only [Instr.step, hs.kn.opd (h.text t) ha, show s.val (env k d t) (.imm 0) = some 0 from rfl, Option.bind_eq_bind, Option.bind_some, h.mapa t hv]; rfl) (fun _ hs => (hs.set _ _).next) cont
theorem Go.prefetch (h : Setup k d q) {a : Src Reg} {i : Nat} (hi : i < 4) (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .prefetchMap a)) (ha : opd 0 b a = some (mapAt i)) (cont : Go po k d q t n (pc + 1) m b F) : Go po k d q t (n + 1) pc m b F := by
  have hm : ((env k d t).tmap (mapAt i)).isSome = true := by
    have : (q.placed.lookup (mapAt i)).isSome = true := by interval_cases i <;> rfl
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 this
    rw [h.tmap t hu]; rfl
  exact .quiet h (f := TState.adv) hp hc (fun s hs _ _ => by
    simp only [Instr.step, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some, guard, hm, true_or, ↓reduceIte]; rfl) (fun _ hs => hs.next) cont
/-- Was a block cancelled? -/
theorem Go.query (h : Setup k d q) {x v : Nat} {a : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .clcQuery x a 64 none)) (ha : opd 0 b a = some v)
    (cont : Go po k d q t n (pc + 1) m ((x, (v.testBit 64).toNat) :: b) F) : Go po k d q t (n + 1) pc m b F :=
  .quiet h (f := fun s => (s.set x (v.testBit 64).toNat).adv) hp hc (fun s hs _ _ => by
    simp only [Instr.step, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some]; rfl) (fun _ hs => (hs.set _ _).next) cont
/-- And which. The register keeps the 0 that it had if none was. -/
theorem Go.which (h : Setup k d q) {x v g w pos len : Nat} {a : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (some (g, true), .clcQuery x a 64 (some (pos, len)))) (ha : opd 0 b a = some v)
    (hg : b.lookup g = some w) (hw : w ≠ 0 → v.testBit 64 = true) (hx : b.lookup x = some 0)
    (cont : Go po k d q t n (pc + 1) m ((x, if w = 0 then 0 else bits v pos len) :: b) F) : Go po k d q t (n + 1) pc m b F := by
  by_cases h0 : w = 0
  · rw [ite_eq_left h0] at cont
    refine .skip (h.text t) hp hc (fun s hs => by rw [hs.guard hg, h0]; rfl) fun s hs => cont s ⟨hs.pc, hs.mt, fun r u hr => ?_, hs.rest⟩
    rw [List.lookup_cons] at hr
    split at hr
    · rename_i e; cases hr; cases beq_iff_eq.1 e; exact hs.kn hx
    · exact hs.kn hr
  · rw [ite_eq_right h0] at cont
    have key : ∀ s, At s pc m b → ∀ told pick, Instr.step (env k d t) s told pick (.clcQuery x a 64 (some (pos, len))) = some (⟨[], []⟩, (s.set x (bits v pos len)).adv) := fun s hs _ _ => by
      simp only [Instr.step, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some, guard, hw h0, ↓reduceIte]; rfl
    refine .silent (pc' := pc + 1) (h.text t) hp hc (fun s hs => by rw [hs.guard hg]; simp [h0]) (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨_, _, hr⟩ => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs _ _).symm.trans hr))
    exact ⟨rfl, _, (hs.set _ _).next, cont⟩
/-- The end. -/
theorem Go.exit (h : Setup k d q) (hc : line pc = (none, .exit)) (hp : Nat.blt pc 5840 = true) (h0 : po []) : Go po k d q t (n + 2) pc m b [] := by
  refine .step (h.text t) hp hc (fun s _ => ⟨.all, .all, _, _, rfl⟩) fun s r z hs ⟨_, _, hr⟩ _ => ?_
  cases hr
  refine .inl ⟨none, ([], po), _, [], (fun _ => True), ⟨⟨rfl, .inr ⟨_, rfl, fun x hx => (by cases List.mem_singleton.1 hx; trivial)⟩⟩, fun _ h => ?_, hs.mt, rfl⟩, ⟨rfl, rfl, nofun, trivial⟩, fun s' hs' => .inl ⟨⟨rfl, ?_, h0⟩, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 h
    intro _ _ h; cases List.mem_singleton.1 h
  · simp [Exited, hs'.pc]
  · exact Exited.stuck (by simp [Exited, hs'.pc])
/-- A line that is no meeting, by its step. -/
theorem Go.does (h : Setup k d q) {i : Instr Reg} {x : Entry} {R : Told → Pick → Rec} {f : Told → Pick → State → State} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, i)) (hsite : x.act.site = none)
    (key : ∀ s, At s pc m b → ∀ told pick, Instr.step (env k d t) s told pick i = some (R told pick, f told pick s))
    (did : ∀ told pick, Did k q t.1 (wp t) (ln t) m x.act (R told pick)) (hz : ∀ s told pick, At s pc m b → Heeds x.act (R told pick) → ∃ b', At (f told pick s) (pc + 1) m b' ∧ Go po k d q t n (pc + 1) m b' F) (hn : worded x.act = false := by rfl) :
    Go po k d q t (n + 1) pc m b (x :: F) :=
  .one (hn := hn) h hp hc hsite (fun s hs => ⟨.all, .all, _, _, key s hs _ _⟩) fun s r z hs ⟨told, pick, hr⟩ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((key s hs _ _).symm.trans hr))
    exact ⟨did _ _, hz s told pick hs⟩
theorem Go.fence (h : Setup k d q) {f : Fence} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .fence f)) (cont : Go po k d q t n (pc + 1) m b F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .fence f⟩ :: F) := by
  exact .does h (R := fun _ _ => _) (f := fun _ _ s => s.adv) hp hc rfl (fun _ _ _ _ => rfl) (fun _ _ => .fence) fun s _ _ hs _ => ⟨b, hs.next, cont⟩
theorem Go.init (h : Setup k d q) {o o' cnt cnt' : Nat} {a c : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .mbInit a c)) (ha : opd 0 b a = some (adr o)) (hb : opd 0 b c = some cnt) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0)
    (hv : 0 < cnt ∧ cnt ≤ 512) (e : o' = o) (e' : cnt' = cnt) (cont : Go po k d q t n (pc + 1) m b F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .init o' cnt'⟩ :: F) := by
  subst e e'
  have hu : mbCount (cnt' % 2 ^ 32) = some ⟨cnt', by omega⟩ := by rw [Nat.mod_eq_of_lt (by omega), mbCount, dite_eq_left (by omega)]
  refine .does h (R := fun _ _ => ⟨[[.acc ⟨mb t.1 o', .fresh ⟨cnt', by omega⟩⟩]], []⟩) (f := fun _ _ s => s.adv) hp hc rfl (fun s hs _ _ => ?_) (fun _ _ => .init _ rfl) fun s _ _ hs _ => ⟨b, hs.next, cont⟩
  simp only [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hb, eightOwn h t (.inl rfl) rfl ho, hu, Option.bind_eq_bind, Option.bind_some]; rfl
theorem Go.wait (h : Setup k d q) {o o' x v : Nat} {a p u : Src Reg} {od : Bool} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .waitLoop .acquire .cta x a .parity p [] x false (some u)))
    (ha : opd 0 b a = some (adr o)) (hb : opd 0 b p = some v) (hu : (opd 0 b u).isSome) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e : o' = o) (hv : Phase.odd .parity v = od) (cont : Go po k d q t n (pc + 1) m ((x, 1) :: b) F) :
    Go po k d q t (n + 1) pc m b (⟨tt, j, s, .wait o' od⟩ :: F) := by
  subst e hv
  obtain ⟨u', hu⟩ := Option.isSome_iff_exists.1 hu
  have he := eightOwn h t (.inl rfl) rfl ho
  refine .does h (R := fun told _ => ⟨[[.acc ⟨mb t.1 o', .read (.strong .relaxed .cta) (.test (.parity (Phase.odd .parity v))) (told.own 0)⟩], [.acc ⟨mb t.1 o', .read (.strong .acquire .cta) (.wait (.parity (Phase.odd .parity v))) (told.own 1)⟩]], []⟩)
    (f := fun _ _ s => (s.set x 1).adv) hp hc rfl (fun s hs told pick => ?_) (fun _ _ => .wait) fun s _ _ hs _ => ⟨_, (hs.set _ _).next, cont⟩
  have h1 := hs.kn.opd (h.text t) ha
  have h2 := hs.kn.opd (h.text t) hb
  have h3 := hs.kn.opd (h.text t) hu
  have e2 : (Exits (env k d t) x false (s.set x 1) && (some (s.set x 0)).any (!Exits (env k d t) x false ·)) = true := by simp [Exits, Guard.eval, TState.val, TState.set]
  change ((s.val (env k d t) a).bind fun A => ((env k d t).mbar (.sp .shared) A).bind fun l => ((s.val (env k d t) u).map some).bind fun _ => (some (s.set x 1)).bind fun s1 =>
    (guard ((Exits (env k d t) x false s1 && (some (s.set x 0)).any (!Exits (env k d t) x false ·)) = true) : Option Unit).bind fun _ => (s.val (env k d t) p).bind fun B =>
      some ((⟨[[.acc ⟨l, .read (.strong .relaxed .cta) (.test (.parity (Phase.odd .parity B))) (told.own 0)⟩], [.acc ⟨l, .read (.strong .acquire .cta) (.wait (.parity (Phase.odd .parity B))) (told.own 1)⟩]], []⟩ : Rec), s1.adv)) = _
  rw [h1, Option.bind_some, he, Option.bind_some, h3, Option.map_some, Option.bind_some, Option.bind_some, e2, h2]; rfl
theorem Go.arrive (h : Setup k d q) {o o' x tx tx' : Nat} {w : Win} {a c e : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .arrive (.strong (.relaxed, .release) .cta) w x a c e)) (hw : w = .sp .shared ∨ w = .cluster)
    (ha : opd 0 b a = some (adr o)) (h1 : opd 0 b c = some 1) (hb : opd 0 b e = some tx) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (e2 : o' = o) (e3 : tx' = tx) (ht : tx < 2 ^ 32) (cont : ∀ v, Go po k d q t n (pc + 1) m ((x, v) :: b) F) :
    Go po k d q t (n + 1) pc m b (⟨tt, j, s, .arrive o' tx'⟩ :: F) := by
  subst e2 e3
  refine .does h (R := fun told _ => ⟨[[.acc ⟨mb t.1 o', .rmw (.strong (.relaxed, .release) .cta) (.mb 1 (tx' : Nat)) (some .ret) (told.own 0)⟩]], []⟩)
    (f := fun told pick s => (s.set x (Phase.state (told.own 0) (pick.num 0))).adv) hp hc rfl (fun s hs told pick => ?_) (fun _ _ => .arrive) fun s _ _ hs _ => ⟨_, (hs.set _ _).next, cont _⟩
  simp only [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) h1, hs.kn.opd (h.text t) hb, eightOwn h t hw rfl ho, show mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ from rfl, Option.bind_eq_bind, Option.bind_some, Nat.mod_eq_of_lt ht]; rfl
/-- The answer, in two registers. -/
theorem Go.told (h : Setup k d q) {r x y : Nat} {a : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .ld .weak (.sp .shared) 8 [x, y] a)) (hxy : x ≠ y) (ha : opd 0 b a = some (adr answerAt))
    (cont : Go po k d q t n (pc + 1) m ((y, r / 2 ^ 64 % 2 ^ 64) :: (x, r % 2 ^ 64) :: b) F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .told r⟩ :: F) := by
  have he : (env k d t).elems (.sp .shared) 8 2 (adr answerAt) = some [by_ t.1 answerAt 8, by_ t.1 (answerAt + 8) 8] := elems_own h t (o := answerAt) (by decide) (by decide) (by decide)
  refine .does h (R := fun told _ => ⟨[[.acc ⟨by_ t.1 answerAt 8, .read .weak .ret (told.own 0)⟩, .acc ⟨by_ t.1 (answerAt + 8) 8, .read .weak .ret (told.own 1)⟩]], []⟩)
    (f := fun told pick s => ((s.set x ((told.own 0).loaded 8 (pick.num 0))).set y ((told.own 1).loaded 8 (pick.num 1))).adv) hp hc rfl (fun s hs told pick => ?_) (fun _ _ => .told) fun s told pick hs hh => ⟨_, ((hs.set _ _).set _ _).next, ?_⟩
  · simp only [Instr.step, loadStep, hs.kn.opd (h.text t) ha, List.length_cons, List.length_nil, Nat.zero_add, he, Option.bind_eq_bind, Option.bind_some]; rfl
  · obtain ⟨u, hu, h0⟩ := hh 0 _ _ rfl
    obtain ⟨u', hu', h1⟩ := hh 1 _ _ rfl
    rw [hu, hu', Val.loaded, Val.loaded, h0, h1]; simpa using cont
theorem Go.shfl (h : Setup k d q) {x p v : Nat} {f : Nat → Nat} {a : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .shfl .idx x p a (.imm 0) (.imm 31) (.imm 4294967295))) (hxp : x ≠ p) (ha : opd 0 b a = some v) (hv : v % 2 ^ 32 = f (ln t))
    (cont : Go po k d q t n (pc + 1) (m + 1) ((p, 1) :: (x, f 0) :: b) F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .shfl pc f 0⟩ :: F) := by
  have hsrc : shflSrc .idx (env k d t).lane 0 31 = (0, true) := by simp [shflSrc]
  have key (s : State) (hs : At s pc m b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.shfl .idx x p a (.imm 0) (.imm 31) (.imm 4294967295)) =
      meetStep (env k d t) s (.shfl .idx x p a (.imm 0) (.imm 31) (.imm 4294967295)) (f (ln t)) false told pick [] ((told.ins 0).map fun o => (s.set x o.arg).set p 1) := by
    change ((s.val (env k d t) a).bind fun A => _) = _
    simp only [hs.kn.opd (h.text t) ha, Option.bind_some, hv, show s.val (env k d t) (.imm 0) = some 0 from rfl, show s.val (env k d t) (.imm 31) = some 31 from rfl, Option.bind_eq_bind, hsrc, ↓reduceIte]
    rfl
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, _, _, true, _, _, key s hs _ _⟩, fun told pick r z hr => ?_⟩
  rw [key s hs] at hr
  refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun _ => rfl, fun ho _ => ?_⟩
  obtain ⟨o', ho', -, harg⟩ := ho 0
  rw [ho']
  refine ⟨by rw [List.append_nil]; exact .shfl, _, rfl, _, _, At.meet ((hs.set x o'.arg).set p 1), ?_⟩
  rw [harg (f 0) (by simp [Act.off])]; exact cont
theorem Go.elect (h : Setup k d q) {r p x : Nat} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .elect r p (.imm 4294967295))) (hrp : r ≠ p) (hx : x = k.leader t.1 (wp t) full % 32)
    (cont : Go po k d q t n (pc + 1) (m + 1) ((p, ind (ln t = x)) :: (r, x) :: b) F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .elect pc⟩ :: F) := by
  have key (s : State) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.elect r p (.imm 4294967295)) =
      meetStep (env k d t) s (.elect r p (.imm 4294967295)) 0 false told pick [] (some ((s.set r x).set p (if x = ln t then 1 else 0))) := by
    subst hx
    change ((env k d t).elected full).bind _ = _
    rw [show (env k d t).elected full = _ from k.env_elected d t.1 (by have := h.tid t; have := h.nthreads; omega)]
    exact congrArg (fun v => meetStep _ s _ 0 false told pick [] (some ((s.set r _).set p v))) (by simp only [Fin.ext_iff]; rfl)
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, _, _, true, _, _, key s _ _⟩, fun told pick r' z hr => ?_⟩
  rw [key] at hr
  refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun _ => rfl, fun _ _ => ⟨by rw [List.append_nil]; exact .elect, _, rfl, _, _, At.meet ((hs.set r x).set p _), ?_⟩⟩
  rw [show (if x = ln t then 1 else 0) = ind (ln t = x) by unfold ind; simp only [eq_comm]]
  exact cont
/-- A named barrier: 0 of all 512 threads, 2 of 416, the others of 64. -/
theorem Go.bar (h : Setup k d q) {a : Src Reg} {i : Fin 16} {cnt : Nat} {f : BarForm Reg} {w : Bool} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .bar a (.imm cnt) f)) (ha : opd 0 b a = some i.val) (hn : cnt = 0 ∨ cnt = 64 ∨ cnt = 416)
    (hf : (f = .sync ∧ w = true) ∨ (f = .arrive ∧ w = false ∧ cnt ≠ 0)) (cont : Go po k d q t n (pc + 1) (m + 1) b F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .bar pc i cnt w⟩ :: F) := by
  have hid (s : State) (hs : At s pc m b) : s.barId (env k d t) a = some i := by
    have e : i.val % 2 ^ 32 = i.val := Nat.mod_eq_of_lt (by omega)
    simp only [TState.barId, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some, e, i.isLt, ↓reduceDIte]
  have hsz : (env k d t).ctaSize = 512 := by
    change 32 * ((k.nthreads + 31) / 32) = 512
    rw [h.nthreads]
  have hk : (env k d t).barCount (cnt % 2 ^ 32) (f != .arrive) = some (if cnt = 0 then 512 else cnt) := by
    rcases hf with ⟨rfl, -⟩ | ⟨rfl, -, h0⟩ <;> rcases hn with rfl | rfl | rfl <;> first | exact (h0 rfl).elim | simp [Env.barCount, hsz]
  have hm : cnt % 2 ^ 32 = cnt := by rcases hn with rfl | rfl | rfl <;> rfl
  have key (s : State) (hs : At s pc m b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.bar a (.imm cnt) f) =
      meetStep (env k d t) s (.bar a (.imm cnt) f) i.val false told pick ([[.acc ⟨[.bar t.1 i], .rmw (.strong (.relaxed, .release) .cta) (.bar (cnt, none) 0 (if cnt = 0 then 512 else cnt) 1) none (told.own 2)⟩]] ++
        if w then [[.acc ⟨[.bar t.1 i], .read (.strong .acquire .cta) (.wait (.past (told.own 2).phase)) (told.own 3)⟩]] else []) (some s) (ArgOk i.val told.ins) := by
    change ((s.barId (env k d t) a).bind fun id => (some cnt).bind fun kk => ((env k d t).barCount (kk % 2 ^ 32) (f != .arrive)).bind fun c => _) = _
    rw [hid s hs, Option.bind_some, Option.bind_some, hk, Option.bind_some]
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> simp only [barEvs, weight_one h, hm] <;> rfl
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, _, _, _, _, _, key s hs _ _⟩, fun told pick r z hr => ?_⟩
  rw [key s hs] at hr
  refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun hf => hf.arg fun _ => rfl, fun _ _ => ⟨?_, _, rfl, _, _, hs.meet, cont⟩⟩
  rw [← List.append_assoc]; exact .bar
theorem Go.wbar (h : Setup k d q) (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .barWarp (.imm 4294967295))) (cont : Go po k d q t n (pc + 1) (m + 1) b F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .wbar pc⟩ :: F) := by
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, 0, true, true, _, _, rfl⟩, fun told pick r z hr => ?_⟩
  exact ⟨0, true, true, [], some s, hr, by simp [Act.off], rfl, fun _ => rfl, fun _ _ => ⟨by rw [List.append_nil]; exact .wbar, _, rfl, _, _, hs.meet, cont⟩⟩
theorem Go.regs (h : Setup k d q) (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .setmaxnreg)) (cont : Go po k d q t n (pc + 1) (m + 1) b F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .regs pc⟩ :: F) := by
  have hl : (env k d t).wgLanes = 2 ^ 128 - 1 := by
    change (((List.range wgThreads).filter fun i => decide (t.2.val / wgThreads * wgThreads + i < k.nthreads)).map (2 ^ ·)).sum = _
    rw [List.filter_eq_self.2 fun i hi => ?_]
    · decide +kernel
    · have h1 := h.tid t; have h2 : i < 128 := List.mem_range.1 hi
      rw [decide_eq_true_eq, show wgThreads = 128 from rfl]; have h3 : k.nthreads = 512 := h.nthreads; omega
  have key (s : State) (hs : At s pc m b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick .setmaxnreg =
      meetStep (env k d t) s .setmaxnreg 0 false told pick [[.acc ⟨[.wg t.1 (wp t / 4)], .rmw .weak (.wg pc (32 * (wp t % 4) + ln t) (2 ^ 128 - 1)) none (told.own 2)⟩]] (some s) := by
    have e1 : (env k d t).wg = some (.wg t.1 (wp t / 4)) := by
      change some (Loc.wg t.1 (t.2.val / wgThreads)) = _
      rw [show t.2.val / wgThreads = t.2.val / 32 / 4 by rw [Nat.div_div_eq_div_mul]]
    have e2 : (env k d t).tid % wgThreads = 32 * (wp t % 4) + ln t := by change t.2.val % 128 = 32 * (t.2.val / 32 % 4) + t.2.val % 32; omega
    simp only [Instr.step, e1, e2, hl, hs.pc, Option.bind_eq_bind, Option.bind_some]
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, 0, false, true, _, _, key s hs _ _⟩, fun told pick r z hr => ?_⟩
  rw [key s hs] at hr
  exact ⟨0, false, true, _, some s, hr, by simp [Act.off], rfl, fun _ => rfl, fun _ _ => ⟨.regs, _, rfl, _, _, hs.meet, cont⟩⟩
theorem Go.tcwait (h : Setup k d q) {st : Bool} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .tcWait st)) (cont : Go po k d q t n (pc + 1) (m + 1) b F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .tcwait pc st⟩ :: F) := by
  refine .meet h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, 0, false, true, _, _, rfl⟩, fun told pick r z hr => ?_⟩
  exact ⟨0, false, true, _, some s, hr, by simp [Act.off], rfl, fun _ => rfl, fun _ _ => ⟨.tcwait, _, rfl, _, _, hs.meet, cont⟩⟩
/-- **An answer read**: the 16 lines from its load on (as at 266-281, 658-673, 1330-1345, 4378-4393, 5783-5798), every line by `rfl`, `hd` by `decide`. -/
theorem Go.answer (h : Setup k d q) {t : Thread k} {n pc m tt j sn : Nat} {b : Regs} {F : List Entry} {a : Src Reg} {r lo hi v0 c s v1 g1 x v2 g2 y v3 g3 z : Nat} (hp : Nat.blt (pc + 15) 5840 = true)
    (c0 : line pc = (none, .ld .weak (.sp .shared) 8 [lo, hi] a)) (c1 : line (pc + 1) = (none, .alu (.pack 64) v0 [.reg lo, .reg hi])) (c2 : line (pc + 2) = (none, .clcQuery c (.reg v0) 64 none))
    (c3 : line (pc + 3) = (none, .alu .selp s [.imm 1, .imm 0, .reg c]))
    (c4 : line (pc + 4) = (none, .alu (.pack 64) v1 [.reg lo, .reg hi])) (c5 : line (pc + 5) = (none, .alu (.setp .ne 32 false) g1 [.reg s, .imm 0])) (c6 : line (pc + 6) = (none, .alu .mov x [.imm 0]))
    (c7 : line (pc + 7) = (some (g1, true), .clcQuery x (.reg v1) 64 (some (0, 32))))
    (c8 : line (pc + 8) = (none, .alu (.pack 64) v2 [.reg lo, .reg hi])) (c9 : line (pc + 9) = (none, .alu (.setp .ne 32 false) g2 [.reg s, .imm 0])) (c10 : line (pc + 10) = (none, .alu .mov y [.imm 0]))
    (c11 : line (pc + 11) = (some (g2, true), .clcQuery y (.reg v2) 64 (some (32, 16))))
    (c12 : line (pc + 12) = (none, .alu (.pack 64) v3 [.reg lo, .reg hi])) (c13 : line (pc + 13) = (none, .alu (.setp .ne 32 false) g3 [.reg s, .imm 0])) (c14 : line (pc + 14) = (none, .alu .mov z [.imm 0]))
    (c15 : line (pc + 15) = (some (g3, true), .clcQuery z (.reg v3) 64 (some (48, 16))))
    (hd : [lo, hi, v0, c, s, v1, g1, x, v2, g2, y, v3, g3, z].Nodup) (ha : opd 0 b a = some (adr answerAt))
    (cont : Go po k d q t n (pc + 16) m ((z, crd r 48 16) :: (z, 0) :: (g3, flagOf r) :: (v3, r % 2 ^ 128) :: (y, crd r 32 16) :: (y, 0) :: (g2, flagOf r) :: (v2, r % 2 ^ 128) :: (x, crd r 0 32) :: (x, 0) :: (g1, flagOf r) :: (v1, r % 2 ^ 128) ::
      (s, flagOf r) :: (c, flagOf r) :: (v0, r % 2 ^ 128) :: (hi, r / 2 ^ 64 % 2 ^ 64) :: (lo, r % 2 ^ 64) :: b) F) :
    Go po k d q t (n + 16) pc m b (⟨tt, j, sn, .told r⟩ :: F) := by
  have hp' : ∀ i ≤ 15, Nat.blt (pc + i) 5840 = true := fun i hi => by rw [Nat.blt_eq] at hp ⊢; omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hd
  have nb : ∀ {a b : Nat}, (¬a = b) ↔ (a == b) = false := fun {a b} => by simp
  have lh := hd.1.1
  simp only [nb] at hd
  have sw := flag_which (v := r % 2 ^ 128)
  have fs : AluOp.apply .selp [1, 0, flagOf r] = flagOf r := flag_sel _
  have fn : AluOp.apply (.setp .ne 32 false) [flagOf r, 0] = flagOf r := flag_ne _
  have T := h.text t
  refine Go.told h (hp' 0 (by decide)) c0 lh ha ?_
  refine Flow.Go.alu T (hp' 1 (by decide)) c1 (ns := [r % 2 ^ 64, r / 2 ^ 64 % 2 ^ 64]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl (told_pack r) ?_
  refine Go.query h (v := r % 2 ^ 128) (hp' 2 (by decide)) c2 (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) ?_
  rw [← flagOf.eq_1]
  refine Flow.Go.alu T (hp' 3 (by decide)) c3 (ns := [1, 0, flagOf r]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl fs ?_
  refine Flow.Go.alu T (hp' 4 (by decide)) c4 (ns := [r % 2 ^ 64, r / 2 ^ 64 % 2 ^ 64]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl (told_pack r) ?_
  refine Flow.Go.alu T (hp' 5 (by decide)) c5 (ns := [flagOf r, 0]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl fn ?_
  refine Flow.Go.alu T (hp' 6 (by decide)) c6 (ns := [0]) rfl rfl rfl (w := 0) rfl ?_
  refine Go.which h (v := r % 2 ^ 128) (w := flagOf r) (hp' 7 (by decide)) c7 (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) sw (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) ?_
  refine Flow.Go.alu T (hp' 8 (by decide)) c8 (ns := [r % 2 ^ 64, r / 2 ^ 64 % 2 ^ 64]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl (told_pack r) ?_
  refine Flow.Go.alu T (hp' 9 (by decide)) c9 (ns := [flagOf r, 0]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl fn ?_
  refine Flow.Go.alu T (hp' 10 (by decide)) c10 (ns := [0]) rfl rfl rfl (w := 0) rfl ?_
  refine Go.which h (v := r % 2 ^ 128) (w := flagOf r) (hp' 11 (by decide)) c11 (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) sw (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) ?_
  refine Flow.Go.alu T (hp' 12 (by decide)) c12 (ns := [r % 2 ^ 64, r / 2 ^ 64 % 2 ^ 64]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl (told_pack r) ?_
  refine Flow.Go.alu T (hp' 13 (by decide)) c13 (ns := [flagOf r, 0]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) rfl rfl fn ?_
  refine Flow.Go.alu T (hp' 14 (by decide)) c14 (ns := [0]) rfl rfl rfl (w := 0) rfl ?_
  refine Go.which h (v := r % 2 ^ 128) (w := flagOf r) (hp' 15 (by decide)) c15 (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) sw (by simp only [vals, opd, List.lookup_cons, hd, beq_self_eq_true]) ?_
  exact cont
/-! ## The noted lines -/

theorem Go.ld (h : Setup k d q) {o x : Nat} {f : Nat → Nat} {a : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .ld .weak (.sp .shared) 4 [x] a)) (ha : opd 0 b a = some (adr o)) (ho : o + 4 ≤ smBytes ∧ o % 4 = 0) (e : f (ln t) = o)
    (cont : ∀ v, Go (fun ns => po (⟨tt, j, s, [v % 2 ^ 32]⟩ :: ns)) k d q t n (pc + 1) m ((x, v) :: b) F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .ld f⟩ :: F) := by
  subst e
  refine .doesN h (R := fun told _ => ⟨[[.acc ⟨by_ t.1 (f (ln t)) 4, .read .weak .ret (told.own 0)⟩]], []⟩) (f := fun told pick s => (s.set x ((told.own 0).loaded 4 (pick.num 0))).adv) (ws := fun told pick => [(told.own 0).loaded 4 (pick.num 0) % 2 ^ 32]) hp hc rfl rfl
    (fun s hs told pick => ?_) (fun _ _ => .ld) (fun told pick => .ld fun n e => by rw [e]; exact Nat.mod_mod _ _) fun s told pick hs => ⟨_, (hs.set _ _).next, cont _⟩
  simp only [Instr.step, loadStep, hs.kn.opd (h.text t) ha, List.length_singleton, Env.elems_one, fourOwn h t ho, Option.bind_eq_bind, Option.bind_some, Option.map_some]; rfl
theorem Go.st (h : Setup k d q) {o v : Nat} {f : Nat → Nat} {a x : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .st .weak (.sp .shared) 4 a [x])) (ha : opd 0 b a = some (adr o)) (hv : opd 0 b x = some v) (ho : o + 4 ≤ smBytes ∧ o % 4 = 0)
    (e : f (ln t) = o) (cont : Go (fun ns => po (⟨tt, j, s, [v]⟩ :: ns)) k d q t n (pc + 1) m b F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .st f⟩ :: F) := by
  subst e
  refine .doesN h (R := fun told _ => ⟨[[.acc ⟨by_ t.1 (f (ln t)) 4, .write .weak (v % 2 ^ (8 * 4))⟩]], []⟩) (f := fun _ _ s => s.adv) (ws := fun _ _ => [v]) hp hc rfl rfl (fun s hs told pick => ?_) (fun _ _ => .st) (fun _ _ => .st) fun s _ _ hs => ⟨b, hs.next, cont⟩
  simp [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hv, Env.elems_one, fourOwn h t ho]
theorem Go.stv (h : Setup k d q) {o : Nat} {vs : List Nat} {f : Nat → Nat} {a : Src Reg} {xs : List (Src Reg)} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .st .weak (.sp .shared) 4 a xs)) (hl : xs.length = 4) (ha : opd 0 b a = some (adr o)) (hv : vals 0 b xs = some vs) (hn : vs.length = 4)
    (ho : o + 16 ≤ smBytes ∧ o % 16 = 0) (e : f (ln t) = o) (cont : Go (fun ns => po (⟨tt, j, s, vs⟩ :: ns)) k d q t n (pc + 1) m b F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .stv f⟩ :: F) := by
  subst e
  refine .doesN h (R := fun told _ => ⟨[((List.range 4).zip (vs.map (· % 2 ^ (8 * 4)))).map fun (i, v) => .acc ⟨by_ t.1 (f (ln t) + 4 * i) 4, .write .weak v⟩], []⟩) (f := fun _ _ s => s.adv) (ws := fun _ _ => vs) hp hc rfl rfl (fun s hs told pick => ?_) (fun _ _ => .stv (by simpa using hn)) (fun _ _ => .stv hn)
    fun s _ _ hs => ⟨b, hs.next, cont⟩
  simp only [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opds (h.text t) hv, hl, elems_own h t (w := 4) (c := 4) ho (by decide) (by decide), Option.bind_eq_bind, Option.bind_some]
  simp [List.zip_map_left, List.zip_map_right, Function.comp_def]
theorem Go.vote (h : Setup k d q) {x r v : Nat} {hot : Bool} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .vote .ballot x (.reg r) false (.imm 4294967295))) (hv : b.lookup r = some v)
    (cont : ∀ v', v' < 2 ^ 32 → (v' ≠ 0 ↔ hot = true) → Go (fun ns => po (⟨tt, j, s, [if (v != 0) != false then 1 else 0]⟩ :: ns)) k d q t n (pc + 1) (m + 1) ((x, v') :: b) F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .vote pc hot⟩ :: F) := by
  have key (s : State) (hs : At s pc m b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.vote .ballot x (.reg r) false (.imm 4294967295)) =
      meetStep (env k d t) s (.vote .ballot x (.reg r) false (.imm 4294967295)) (if (v != 0) != false then 1 else 0) false told pick [] (some (s.set x (voteOf .ballot told.ins))) := by
    change ((s.val (env k d t) (.reg r)).bind fun A => _) = _
    rw [hs.kn.opd (h.text t) (show opd 0 b (.reg r) = some v from hv)]; rfl
  refine .meetN h hp hc rfl rfl rfl (fun _ => trivial) fun s hs => ⟨⟨.all, .all, _, _, true, _, _, key s hs _ _⟩, fun told pick r z hr => ?_⟩
  rw [key s hs] at hr
  refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun _ => rfl, fun _ hsay => ⟨by rw [List.append_nil]; exact .vote, _, rfl, _, _, ⟨by rw [List.append_nil]; exact .vote, rfl⟩, _, _, At.meet (hs.set x _), cont _ (ballot_lt _) hsay⟩⟩
/-- A log-sum-exp, where the row is one of the tile's queries. -/
theorem Go.stl (h : Setup k d q) {v hh bb r u : Nat} {a x : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .st .weak (.sp .global) 4 a [x])) (ha : opd 0 b a = some v) (hv : v = q.lse + 4 * ((bb * q.heads + hh) * q.queries + r)) (hu : opd 0 b x = some u)
    (hr : r < q.queries ∧ hh < q.heads ∧ bb < q.batches) (cont : Go (fun ns => po (⟨tt, j, s, [u]⟩ :: ns)) k d q t n (pc + 1) m b F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .stl hh bb r⟩ :: F) := by
  subst hv
  obtain ⟨g, hg, hg'⟩ : ∃ g, (env k d t).bytes (.sp .global) 4 4 (q.lse + 4 * ((bb * q.heads + hh) * q.queries + r)) = some g ∧ (g.length = 4 ∧ ∀ (j : Nat) l, g[j]? = some l → k.allocLoc 1 (q.lse + 4 * ((bb * q.heads + hh) * q.queries + r) + j) = some l) := by
    obtain ⟨-, ⟨A, hA, h1, h2⟩, h4, -⟩ := h.host.outputs
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hA
    have dis := fun j B hB (hne : j ≠ i) => h.admits.apart j i B A hB hi hne
    have le : 4 * ((bb * q.heads + hh) * q.queries + r) + 4 ≤ q.lseSize := by
      have e1 : (bb + 1) * q.heads ≤ q.batches * q.heads := Nat.mul_le_mul_right _ hr.2.2
      have e2 : (bb * q.heads + hh + 1) * q.queries ≤ q.batches * q.heads * q.queries := Nat.mul_le_mul_right _ (by rw [Nat.add_one_mul] at e1; omega)
      rw [Nat.add_one_mul] at e2
      rw [show q.lseSize = 4 * (q.batches * q.heads * q.queries) by unfold Call.lseSize; ring]; omega
    generalize (bb * q.heads + hh) * q.queries + r = D at le ⊢
    have at_ : ∀ al j, 0 < al → (q.lse + 4 * D + j) % al = 0 → j + al ≤ 4 → k.allocLoc al (q.lse + 4 * D + j) = some (.heap i (q.lse + 4 * D + j - A.base)) := fun al j h0 ha hj =>
      Front.allocLoc_eq k hi (by omega) (by omega) ha h0 dis
    have h0 := at_ 4 0 (by decide) (by omega) (by decide)
    refine ⟨(List.range 4).map fun j => .heap i (q.lse + 4 * D + j - A.base), ?_, by simp, fun j l hl => ?_⟩
    · simp only [Env.bytes, h.global t, show k.allocLoc 4 (q.lse + 4 * D) = _ from h0, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
      exact mapM_all fun j hj => at_ 1 j (by decide) (Nat.mod_one _) (by have := List.mem_range.1 hj; omega)
    · simp only [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.getElem_range] at hl
      obtain ⟨_, ⟨hj, rfl⟩, rfl⟩ := hl
      exact at_ 1 _ (by decide) (Nat.mod_one _) (by have := hj; simp at this; omega)
  refine .doesN h (R := fun told _ => ⟨[[.acc ⟨g, .write .weak (u % 2 ^ (8 * 4))⟩]], []⟩) (f := fun _ _ s => s.adv) (ws := fun _ _ => [u]) hp hc rfl rfl (fun s hs told pick => ?_) (fun _ _ => .stl hg') (fun _ _ => .stl hg') fun s _ _ hs => ⟨b, hs.next, cont⟩
  simp [Instr.step, hs.kn.opd (h.text t) ha, hs.kn.opd (h.text t) hu, Env.elems_one, hg]

/-- A load or store of Tensor Memory, whose accesses are issued before the meeting. -/
theorem Go.tc (h : Setup k d q) {i : Instr Reg} {ac : Act} {op : AsyncOp} {a c : Nat} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, i)) (hsite : ac.site = some pc) (hk : i.mask = some (.imm full)) (hi : ac.issues = some (op, a, c))
    (hoff : ∀ w j, ac.off w j = some (Act.tcAdr w a)) (hown : ac.ord = false) (hh : ∀ r, Heeds ac r)
    (step : ∀ s, At s pc m b → ∀ told pick, ∃ (u : List (Access Loc Nat .unit)) (s' : State), Instr.step (env k d t) s told pick i = tcIssue (env k d t) s i (Act.tcAdr (wp t) a) told pick op u s' ∧ u.flatMap (·.fp) = rowCells t.1 (wp t) (ln t) a c ∧
      Did k q t.1 (wp t) (ln t) m ac ⟨[.issue op] :: met t.1 (wp t) m pc (Act.tcAdr (wp t) a) false told, [u]⟩ ∧ ∃ ws po', Then k d q t ⟨⟨tt, j, s_, ac⟩, m⟩ ⟨[.issue op] :: met t.1 (wp t) m pc (Act.tcAdr (wp t) a) false told, [u]⟩ ws po po' ∧ ∃ b', At s' pc m b' ∧ Go po' k d q t n (pc + 1) (m + 1) b' F) :
    Go po k d q t (n + 1) pc m b (⟨tt, j, s_, ac⟩ :: F) := by
  have hmt : ac.meets = 1 := by rw [Act.meets, hsite]; rfl
  refine .actN h hp hc (fun s hs => ?_) fun s r z hs ⟨told, pick, hr⟩ => ?_
  · obtain ⟨u, s', e, -⟩ := step s hs .all .all
    obtain ⟨r, z, hr⟩ := meet_can (t := t) (d := d) (s := s) (x := Act.tcAdr (wp t) a) (ord := false) (ok := ArgOk (Act.tcAdr (wp t) a) Told.all.ins) (told := .all) (pick := .all) (rest := []) (s' := some s') hk
    exact ⟨_, _, _, _, e.trans (by unfold tcIssue; rw [hr]; rfl)⟩
  · obtain ⟨u, s', e, hu, hd, ws, po', ht, b', hz', cont⟩ := step s hs told pick
    rw [e] at hr
    obtain ⟨⟨r', z'⟩, hr', hr⟩ := Option.bind_eq_some_iff.1 hr
    cases hr
    rcases meet_split h hs hk hr' with ⟨rfl, hbad⟩ | ⟨rest', rfl, hz⟩
    · have hb : ¬Fine (wp t) ac told.ins := fun hf => by
        rw [hf.arg (hoff _), Bool.and_true, hf.ok (by rw [hs.pc]; exact hsite)] at hbad
        cases hbad
      exact ⟨.tcBad hsite hi hb hu, fun _ => rfl, fun ho _ => (hb (fine_of (ho _ (.tail _ (.head _)) _ _ (.head _)))).elim⟩
    · obtain ⟨rfl, rfl⟩ := hz _ rfl
      rw [List.append_nil]
      refine ⟨.tc hsite hi hu, fun hb => (hb.2 _ (.tail _ (.head _)) _ (.tail _ (.head _))).elim, fun _ _ => ⟨hd, ws, po', ht, pc + 1, b', ?_, by rw [hmt]; exact cont⟩⟩
      rw [hmt]
      exact ⟨by simp [TState.adv, hz'.pc], by simp [TState.adv, hs.mt], hz'.kn, hz'.rest⟩

/-- A load of the lane's row of Tensor Memory: `v` is the address, column `a` of the warp's rows. -/
theorem Go.tcld (h : Setup k d q) {v a c : Nat} {xs : List Nat} {r : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .tcLd .s32x32b false xs r 0 0)) (hl : xs.length = c) (hd : xs.Nodup) (hr : opd 0 b r = some v) (hv : v = Act.tcAdr (wp t) a) (ha : a + c ≤ 512) (h0 : 0 < c)
    (cont : ∀ f : Nat → Nat, Go (fun ns => po (⟨tt, j, s, xs.map (f · % 2 ^ 32)⟩ :: ns)) k d q t n (pc + 1) (m + 1) (xs.map (fun r => (r, f r)) ++ b) F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .tcld pc a c⟩ :: F) := by
  subst hl
  have hcells := row_cells (d := d) h hv ha h0
  have hlen : (rowCells t.1 (wp t) (ln t) a xs.length).length = xs.length := by simp [rowCells]
  have e0 : tmemAt v 0 0 = Act.tcAdr (wp t) a := by subst hv; unfold tmemAt Act.tcAdr; omega
  rw [e0] at hcells
  refine .tc h (ac := .tcld pc a xs.length) (op := .tcLd) hp hc rfl rfl rfl (fun _ _ => rfl) rfl (fun _ => trivial) fun s hs told pick => ?_
  let f : Nat → Nat := fun r => (told.unit 0 (xs.idxOf r)).loaded 4 (pick.num (xs.idxOf r))
  have hz : xs.zip ((List.range xs.length).map fun j => (told.unit 0 j).loaded 4 (pick.num j)) = xs.map fun r => (r, f r) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < xs.length := by simpa using h2
    simp [f, hd.idxOf_getElem i hi]
  refine ⟨((rowCells t.1 (wp t) (ln t) a xs.length).zip ((List.range xs.length).map (told.unit 0))).map fun (x, v) => ⟨[x], .read .weak (.feed .tmem) v⟩, _, ?_, ?_, .tcld (by simp), xs.map (f · % 2 ^ 32), _, ⟨.tcld (by simp) (by simp) fun i v hv => ?_, rfl⟩, _, hs.sets f xs, cont f⟩
  · simp only [Instr.step, hs.kn.opd (h.text t) hr, Option.bind_eq_bind, Option.bind_some, e0, hcells, hlen, pack_false]
    rw [hz]
    congr 1
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    simp
  · rw [List.flatMap_map, ← List.map_eq_flatMap]
    exact List.map_fst_zip (by simp [hlen])

  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hv
    have hi : i < xs.length := by simpa using hi
    refine ⟨f xs[i] % 2 ^ 32, by simp [hi], fun n hn => ?_⟩
    rw [List.getElem_map, List.getElem_range] at hn
    simp only [f, hd.idxOf_getElem i hi, hn]; exact Nat.mod_mod _ _
/-- A store of Tensor Memory. -/
theorem Go.tcst (h : Setup k d q) {v a c : Nat} {ns : List Nat} {xs : List (Src Reg)} {r : Src Reg} (hp : Nat.blt pc 5840 = true) (hc : line pc = (none, .tcSt .s32x32b false r 0 0 xs)) (hl : xs.length = c) (hns : vals 0 b xs = some ns) (hr : opd 0 b r = some v) (hv : v = Act.tcAdr (wp t) a) (ha : a + c ≤ 512) (h0 : 0 < c)
    (cont : Go (fun z => po (⟨tt, j, s, ns⟩ :: z)) k d q t n (pc + 1) (m + 1) b F) : Go po k d q t (n + 1) pc m b (⟨tt, j, s, .tcst pc a c⟩ :: F) := by
  subst hl
  have hcells := row_cells (d := d) h hv ha h0
  have hlen : (rowCells t.1 (wp t) (ln t) a xs.length).length = xs.length := by simp [rowCells]
  have e0 : tmemAt v 0 0 = Act.tcAdr (wp t) a := by subst hv; unfold tmemAt Act.tcAdr; omega
  rw [e0] at hcells
  refine .tc h (ac := .tcst pc a xs.length) (op := .tcSt) hp hc rfl rfl rfl (fun _ _ => rfl) rfl (fun _ => trivial) fun s hs told pick => ?_
  have hm := hs.kn.opds (h.text t) hns
  have hnl : ns.length = xs.length := (Front.mapM_getElem? hm).1
  refine ⟨((rowCells t.1 (wp t) (ln t) a xs.length).zip (ns.map (· % 2 ^ 32))).map fun (x, v) => ⟨[x], .write .weak v⟩, s, ?_, ?_, .tcst (by simp [hnl]), ns, _, ⟨.tcst hnl, rfl⟩, _, hs, cont⟩
  · simp only [Instr.step, hs.kn.opd (h.text t) hr, hm, Option.bind_eq_bind, Option.bind_some, e0, hcells, flatMap_tcUnpack_false]
  · rw [List.flatMap_map, ← List.map_eq_flatMap]
    exact List.map_fst_zip (by simp [hlen, hnl])
end Lachesis.FA4Causal.V
