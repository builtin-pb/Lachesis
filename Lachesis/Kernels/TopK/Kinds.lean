import Kernels.TopK.Block

/-! # What each event of a phase is -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

/-- The effects of each record. -/
theorem Log.table {M : Mem} {Pa : E → Prop} {rd : Loc → Prop} {t : Thread k} {I c0 j : Nat} {es : List Eff} (h : Log d runs G n M Pa rd t I c0 j es) :
    ∃ xs : Nat → List Eff, (∀ i, I ≤ i → i < j → ∃ r, (runs t)[i]? = some r ∧ i < n t ∧ (Quiet r ∧ xs i = [] ∨ ∃ a ans, Did (env k d t) (mc (runs t) i) c0 a ans r ∧ cc (runs t) i = c0 ∧ a.ends = false ∧ Effs (env k d t) a ans (xs i) ∧ Fed d G Pa rd t i a ∧ ∀ x ∈ xs i, Held M x)) ∧
      (∀ i, I ≤ i → i < j → ∀ y ∈ xs i, y ∈ es) ∧ ∀ P : Eff → Eff → Prop, es.Pairwise P → ∀ i i', I ≤ i → i < i' → i' < j → ∀ y ∈ xs i, ∀ z ∈ xs i', P y z := by
  induction h with
  | nil => exact ⟨fun _ => [], fun i h1 h2 => by omega, fun i h1 h2 => by omega, fun _ _ i i' h1 h2 h3 => by omega⟩
  | @skip j es r h hj hr hq ih =>
    obtain ⟨xs, h1, h2, h3⟩ := ih
    have ne {i : Nat} (hi : i < j) : Function.update xs j [] i = xs i := Function.update_of_ne (by omega) _ _
    refine ⟨Function.update xs j [], fun i g1 g2 => ?_, fun i g1 g2 y hy => ?_, fun P hP i i' g1 g2 g3 y hy z hz => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 g2 with g2 | rfl
      · rw [ne g2]; exact h1 i g1 g2
      · exact ⟨r, hr, hj, .inl ⟨hq, Function.update_self ..⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 g2 with g2 | rfl
      · rw [ne g2] at hy; exact h2 i g1 g2 y hy
      · rw [Function.update_self] at hy; cases hy
    · rcases Nat.lt_succ_iff_lt_or_eq.1 g3 with g3 | rfl
      · rw [ne (by omega)] at hy; rw [ne g3] at hz; exact h3 P hP i i' g1 g2 g3 y hy z hz
      · rw [Function.update_self] at hz; cases hz
  | @act j es r a ans xs' h hj hr hd hc he hx hl hh ih =>
    obtain ⟨xs, h1, h2, h3⟩ := ih
    have ne {i : Nat} (hi : i < j) : Function.update xs j xs' i = xs i := Function.update_of_ne (by omega) _ _
    refine ⟨Function.update xs j xs', fun i g1 g2 => ?_, fun i g1 g2 y hy => ?_, fun P hP i i' g1 g2 g3 y hy z hz => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 g2 with g2 | rfl
      · rw [ne g2]; exact h1 i g1 g2
      · rw [Function.update_self]; exact ⟨r, hr, hj, .inr ⟨a, ans, hd, hc, he, hx, hl, hh⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 g2 with g2 | rfl
      · rw [ne g2] at hy; exact List.mem_append.2 (.inl (h2 i g1 g2 y hy))
      · rw [Function.update_self] at hy; exact List.mem_append.2 (.inr hy)
    · have hPp := List.pairwise_append.1 hP
      rcases Nat.lt_succ_iff_lt_or_eq.1 g3 with g3 | rfl
      · rw [ne (by omega)] at hy; rw [ne g3] at hz; exact h3 P hPp.1 i i' g1 g2 g3 y hy z hz
      · rw [ne (by omega)] at hy; rw [Function.update_self] at hz; exact hPp.2.2 y (h2 i g1 g2 y hy) z hz

/-- The value an operation read. -/
def _root_.Lachesis.Op.rvd (o : Op Empty .thread) : Val := o.rv?.getD (.num 0)

/-- What an event at byte `l` is, of a record with the effects `xs`: a load, or what one of the effects tells of. -/
inductive Kind (d : KDecoded) (G : Exec (ids (Thread k) Nat Nat Loc) E) (Pa : E → Prop) (rd : Loc → Prop) (t : Thread k) (i : Nat) (xs : List Eff) (e : E) (l : Loc) : Prop
  | load {fp v} (hx : xs = []) (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, .read .weak .ret v⟩)) (hl : l ∈ fp) (hr : rd l) (hs : ∀ w l, G.rf w l e → ∃ x, G.wv w = .num x) (hp : ∀ w, Pa w → G.Writes w → G.In w l → G.IsInit w ∨ G.Cause w e)
  | put {fp v} (hx : .put fp v ∈ xs) (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, .write .weak v⟩)) (hl : l ∈ fp)
  | tick {fp op a v y} (hx : .tick fp op a y ∈ xs) (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, atomOp op a v⟩)) (hl : l ∈ fp)
  | mbI {fp cnt} (hx : .mbI fp cnt.1 ∈ xs) (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, .fresh cnt⟩)) (hl : l ∈ fp)
  | exp {fp v} {tx : Nat} (hx : .exp fp tx ∈ xs) (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .cta) (.mb 1 (tx : Int)) (some .ret) v⟩)) (hl : l ∈ fp)
  | pol {fp k' o} (hx : .pol fp ∈ xs) (he : G.ev e = .own t (t, i) k' (.acc ⟨fp, o⟩)) (hk : k' < 2) (ho : o = .read (.strong .relaxed .cta) (.test (.parity false)) o.rvd ∨ o = .read (.strong .acquire .cta) (.wait (.parity false)) o.rvd) (hl : l ∈ fp) (hr : rd l)
  | rd {ls ld mb j v} (hx : .cpy ls ld mb ∈ xs) (hj : G.ev j = .own t (t, i) 0 (.issue .bulkMb)) (he : G.ev e = .unit j ⟨ls, .read .weak (.feed .src) v⟩) (hl : l ∈ ls)
  | cp {ls ld mb j rd} (hx : .cpy ls ld mb ∈ xs) (hj : G.ev j = .own t (t, i) 0 (.issue .bulkMb)) (he : G.ev e = .unit j ⟨ld, .copy rd⟩) (hl : l ∈ ld)
  | sg {ls ld mb j v} (hx : .cpy ls ld mb ∈ xs) (hj : G.ev j = .own t (t, i) 0 (.issue .bulkMb)) (he : G.ev e = .unit j (.signal mb (.mb 0 (-(ld.length : Int))) v)) (hl : l ∈ mb)

theorem World.kind (W : World k d T0 runs G n) {Pa : E → Prop} {rd : Loc → Prop} {t : Thread k} {i : Nat} {r : Rec} {a : Act} {ans : List Nat} {xs : List Eff} (hr : (runs t)[i]? = some r) (hi : i < n t) {m c : Nat} (hd : Did (env k d t) m c a ans r)
    (hx : Effs (env k d t) a ans xs) (hf : Fed d G Pa rd t i a) {e : E} {l : Loc} (hO : Of G e t i) (hl : G.In e l) (hB : IsB l) : Kind d G Pa rd t i xs e l := by
  rcases hO with ⟨k', y, he⟩ | ⟨j, b, k', y, he, hj⟩
  · obtain ⟨_, q, _, h0, -, hr', hx', -⟩ := W.own he
    obtain ⟨-, rfl⟩ := Prod.mk.inj h0
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    have hl' : l ∈ y.fp := by simpa [Exec.In, Exec.fp, he] using hl
    cases hx with
    | ld =>
      cases hd with
      | ldNot => rcases k' with _ | k' <;> rcases q with _ | q <;> simp [failRec] at hx'; subst hx'; cases hl'
      | @ld _ _ _ _ fps cs hf' _ _ =>
        rcases k' with _ | k'
        · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx'
          obtain ⟨⟨f, v, z⟩, h1, rfl⟩ := hx'
          obtain ⟨g1, g2⟩ := hf _ hf'
          have hfm := (List.of_mem_zip (List.mem_of_getElem? h1)).1
          obtain ⟨g3, g4⟩ := g2 e f v he
          exact .load rfl he hl' (g1 f hfm l hl') g3 fun w h2 h3 h4 => g4 w l hl' h2 h3 h4
        · simp at hx'
    | @st sp w a vs fps hf' _ =>
      cases hd with
      | stNot h => rw [hf'] at h; cases h
      | st h =>
        rw [hf'] at h; cases h
        rcases k' with _ | k'
        · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx'
          obtain ⟨⟨f, v⟩, h1, rfl⟩ := hx'
          exact .put (List.mem_map.2 ⟨(f, v), List.mem_of_getElem? h1, rfl⟩) he hl'
        · simp at hx'
    | atom hby =>
      cases hd with
      | atomNot h => rw [hby] at h; cases h
      | atom h =>
        rw [hby] at h; cases h
        rcases k' with _ | k' <;> rcases q with _ | q <;> simp at hx'
        subst hx'; exact .tick (.head _) he hl'
    | coll =>
      cases hd
      rcases k' with _ | _ | k' <;> rcases q with _ | _ | q <;> simp [meetRec, Warp.env_meet] at hx' <;> subst hx' <;> simp [Ev.fp] at hl' <;> subst hl' <;> exact hB.elim
    | pick => cases hd; simp at hx'
    | mapa => cases hd <;> [simp at hx'; (rcases k' with _ | k' <;> rcases q with _ | q <;> simp [failRec] at hx'; subst hx'; cases hl')]
    | @mbInit a m fp hby hm =>
      obtain ⟨cnt, h1, h2⟩ := mbCount_some hm
      cases hd with
      | mbInitNot h => rcases h with h | h
                       · rw [hby] at h; cases h
                       · rw [h1] at h; cases h
      | mbInit h h' =>
        rw [hby] at h; cases h
        rw [h1] at h'; cases h'
        rcases k' with _ | k' <;> rcases q with _ | q <;> simp at hx'
        subst hx'; exact .mbI (cnt := cnt) (by rw [h2]; exact .head _) he hl'
    | @expect a tx fp x hby hxx =>
      obtain ⟨cnt, h1, h2⟩ := mbCount_some (m := 1) (by decide)
      generalize hone : (1 : Nat) = one at hd
      cases hd with
      | expectNot h => subst hone; rcases h with h | h
                       · rw [hby] at h; cases h
                       · rw [h1] at h; cases h
      | expect h h' =>
        subst hone
        rw [hby] at h; cases h
        rw [h1] at h'; cases h'
        rcases k' with _ | k' <;> rcases q with _ | q <;> simp at hx'
        subst hx'
        rw [h2, show (tx : Int) % 4294967296 = tx by omega] at he
        exact .exp (.head _) he hl'
    | copy => cases hd with
      | copyNot => rcases k' with _ | k' <;> rcases q with _ | q <;> simp [failRec] at hx'; subst hx'; cases hl'
      | copy => rcases k' with _ | k' <;> rcases q with _ | q <;> simp [tileRec] at hx'; subst hx'; cases hl'
    | poll hby =>
      generalize hz : (0 : Nat) = z at hd
      cases hd with
      | pollNot h => rw [hby] at h; cases h
      | poll h =>
        subst hz
        rw [hby] at h; cases h
        rcases k' with _ | _ | k' <;> rcases q with _ | q <;> simp at hx' <;> subst hx'
        · exact .pol (.head _) he (by decide) (.inl rfl) hl' (hf _ hby l hl')
        · exact .pol (.head _) he (by decide) (.inr rfl) hl' (hf _ hby l hl')
  · -- a copy's
    obtain ⟨name, -, -, hn, -⟩ := id W.up
    obtain ⟨t', i', u, q, r', b0, -, hr', hb, hj', -⟩ := Prog.unit_name hn he
    rcases W.every e with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨t1, i1, j1, rd1, cp, sg, dst, src, m1, mb, ls, ld, lm, v, w, hlt, hr1, hd1, e1, e2, e3, e4, hc⟩
    · rw [he] at h; cases h
    · rw [he] at h; cases h
    have hjj : j1 = j := by
      rcases hc with rfl | rfl | rfl
      · rw [he] at e2; exact (Event.unit.inj e2).1.symm
      · rw [he] at e3; exact (Event.unit.inj e3).1.symm
      · rw [he] at e4; exact (Event.unit.inj e4).1.symm
    subst hjj
    rw [hj] at e1; simp only [Event.own.injEq, Prod.mk.injEq] at e1
    obtain ⟨rfl, ⟨-, rfl⟩, rfl, rfl⟩ := e1
    obtain rfl := Option.some.inj (hr1.symm.trans hr)
    obtain ⟨dst', src', q', mb', ls', ld', lm', v', w', rfl, h2, h3, h4, h5⟩ := hd.unit (by simp [tileRec])
    obtain ⟨rfl, rfl, rfl, hq, -⟩ := tile_inj h2
    cases hx with
    | copy g1 g2 g3 g4 =>
      have hq2 : q' % 2 ^ 32 = q' := Nat.mod_eq_of_lt (by omega)
      rw [hq2] at h3 h4 hq
      rw [g1] at h3; cases h3
      rw [g2] at h4; cases h4
      rw [g3] at h5; cases h5
      have hlen : ld.length = q' := by
        simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at g2
        obtain ⟨_, -, g2⟩ := g2
        simpa using (mapM_getElem? g2).1
      rcases hc with rfl | rfl | rfl
      · exact .rd (.head _) hj e2 (by simpa [Exec.In, Exec.fp, e2] using hl)
      · exact .cp (.head _) hj e3 (by simpa [Exec.In, Exec.fp, e3] using hl)
      · refine .sg (.head _) hj (v := w) ?_ (by simpa [Exec.In, Exec.fp, e4, Access.signal] using hl)
        rw [e4, hlen, hq]

/-- A byte of the parameter. -/
def IsPar (l : Loc) : Prop := ∃ b, l = .byte parameter.name none b

/-- A meeting's events are at no byte. -/
theorem World.sync_at (W : World k d T0 runs G n) {t : Thread k} {i : Nat} {r : Rec} {a : Act} {ans : List Nat} (hr : (runs t)[i]? = some r) {m c : Nat} (hd : Did (env k d t) m c a ans r) (ha : a.meets = 1) {e : E} {l : Loc} (hO : Of G e t i) (hl : G.In e l) : ¬IsB l := by
  intro hB
  rcases hO with ⟨k', y, he⟩ | ⟨j, b, k', y, he, hj⟩
  · obtain ⟨_, q, _, h0, -, hr', hx', -⟩ := W.own he
    obtain ⟨-, rfl⟩ := Prod.mk.inj h0
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    have hl' : l ∈ y.fp := by simpa [Exec.In, Exec.fp, he] using hl
    cases hd with
    | coll => rcases k' with _ | _ | k' <;> rcases q with _ | _ | q <;> simp [meetRec, Warp.env_meet] at hx' <;> subst hx' <;> simp [Ev.fp] at hl' <;> subst hl' <;> exact hB
    | bar => rcases k' with _ | _ | _ | _ | k' <;> rcases q with _ | _ | q <;> simp [barRec, Warp.env_meet, Warp.env_bar] at hx' <;> subst hx' <;> simp [Ev.fp] at hl' <;> subst hl' <;> exact hB
    | arr => rcases k' with _ | _ | _ | k' <;> rcases q with _ | _ | q <;> simp [arrRec, meetRec, Warp.env_meet, W.set.round] at hx' <;> subst hx' <;> simp [Ev.fp] at hl' <;> subst hl' <;> exact hB
    | await => rcases k' with _ | _ | _ | k' <;> rcases q with _ | _ | q <;> simp [awaitRec, meetRec, Warp.env_meet, W.set.round] at hx' <;> subst hx' <;> simp [Ev.fp] at hl' <;> subst hl' <;> exact hB
    | _ => simp [Act.meets] at ha
  · rcases W.every e with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨t1, i1, j1, rd1, cp, sg, dst, src, m1, mb, ls, ld, lm, v, w, hlt, hr1, hd1, e1, e2, e3, e4, hc⟩
    · rw [he] at h; cases h
    · rw [he] at h; cases h
    have hjj : j1 = j := by
      rcases hc with rfl | rfl | rfl
      · rw [he] at e2; exact (Event.unit.inj e2).1.symm
      · rw [he] at e3; exact (Event.unit.inj e3).1.symm
      · rw [he] at e4; exact (Event.unit.inj e4).1.symm
    subst hjj
    rw [hj] at e1; simp only [Event.own.injEq, Prod.mk.injEq] at e1
    obtain ⟨rfl, ⟨-, rfl⟩, rfl, rfl⟩ := e1
    obtain rfl := Option.some.inj (hr1.symm.trans hr)
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := hd.unit (by simp [tileRec])
    simp [Act.meets] at ha

/-- A quiet record's events are at the parameter's bytes, and write nothing. -/
theorem World.quiet_at (W : World k d T0 runs G n) {t : Thread k} {i : Nat} {r : Rec} (hr : (runs t)[i]? = some r) (hq : Quiet r) {e : E} {l : Loc} (hO : Of G e t i) (hl : G.In e l) : IsPar l ∧ ¬G.Writes e ∧ ∃ k' fp v, G.ev e = .own t (t, i) k' (.acc ⟨fp, .read .weak .ret v⟩) := by
  rcases hO with ⟨k', y, he⟩ | ⟨j, b, k', y, he, hj⟩
  · obtain ⟨_, q, _, h0, -, hr', hx', -⟩ := W.own he
    obtain ⟨-, rfl⟩ := Prod.mk.inj h0
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    have hl' : l ∈ y.fp := by simpa [Exec.In, Exec.fp, he] using hl
    obtain ⟨-, h1 | ⟨xs, h1, hq⟩⟩ := hq
    · simp [h1] at hx'
    · rw [h1] at hx'
      rcases k' with _ | k'
      · have := hq _ (List.mem_of_getElem? (by simpa using hx'))
        unfold QuietEv at this
        split at this
        · exact ⟨this.2 l hl', by simp [Exec.Writes, Exec.acc?, he, Op.writes], _, _, _, he⟩
        · cases hl'
        · cases hl'
        · exact this.elim
      · simp at hx'
  · rcases W.every e with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨t1, i1, j1, rd1, cp, sg, dst, src, m1, mb, ls, ld, lm, v, w, hlt, hr1, hd1, e1, e2, e3, e4, hc⟩
    · rw [he] at h; cases h
    · rw [he] at h; cases h
    have hjj : j1 = j := by
      rcases hc with rfl | rfl | rfl
      · rw [he] at e2; exact (Event.unit.inj e2).1.symm
      · rw [he] at e3; exact (Event.unit.inj e3).1.symm
      · rw [he] at e4; exact (Event.unit.inj e4).1.symm
    subst hjj
    rw [hj] at e1; simp only [Event.own.injEq, Prod.mk.injEq] at e1
    obtain ⟨rfl, ⟨-, rfl⟩, rfl, rfl⟩ := e1
    obtain rfl := Option.some.inj (hr1.symm.trans hr)
    have := hq.1; simp [tileRec] at this

variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r w : Nat}

instance : Inhabited Tree := ⟨.done⟩

/-- All threads of a block at one barrier, or at their end. -/
def Sites (Tr : Nat → Tree) : Prop := (∀ q < 1024, Tr q = .done) ∨ (∃ s, ∀ q < 1024, ∃ K, Tr q = .act (.bar s) K) ∨ ∃ s, ∀ q < 1024, ∃ K K', Tr q = .act (.arr s) K ∧ K [] = .act (.await (s + 1)) K'

section
variable {c : Fin k.nctas} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r)
include H

/-- **What a halted lane's records in the phase still are**: quiet, or a barrier's. -/
theorem Hyp.rest {C : Nat} {Tr : Nat → Tree} (hs : Sites Tr) {m' : Nat → Nat} {es ex : Nat → List Eff} (hL : ∀ q < 1024, H.LaneAt (th H.ru.world.set c q) (Tr q) (m' (q / 32)) (es q) (ex q) C) {q0 : Nat} (hq : q0 < 1024) :
    ∃ j es0, es q0 = es0 ++ ex q0 ∧ Log d runs G n M (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x (th H.ru.world.set c q0)) (th H.ru.world.set c q0) (I (th H.ru.world.set c q0)) (2 * σ) j es0 ∧
      (∀ i r, j ≤ i → i < n (th H.ru.world.set c q0) → rnd (runs (th H.ru.world.set c q0)) i = b → cr (runs (th H.ru.world.set c q0)) i = σ → (runs (th H.ru.world.set c q0))[i]? = some r →
        Quiet r ∨ ∃ a ans, Did (env k d (th H.ru.world.set c q0)) (mc (runs (th H.ru.world.set c q0)) i) (cc (runs (th H.ru.world.set c q0)) i) a ans r ∧ a.meets = 1) := by
  have W := H.ru.world
  have hmt : 32 * (q0 / 32) + q0 % 32 = q0 := by omega
  cases hL q0 hq with
  | @gone j es0 h hl hd _ _ => exact ⟨j, es0, h, hl, fun i r h1 h2 _ _ h3 => .inl (hd.quiet i r h1 h2 h3)⟩
  | @live j hb hSt hx =>
    refine ⟨j, es q0, by rw [hx]; simp, hSt.log, fun i r h1 h2 h3 h4 hr => ?_⟩
    set t := th H.ru.world.set c q0
    -- the barrier's record, where the lanes stand at `a`
    have go {a : Nat → Act} {K : Nat → List Nat → Tree} {s : Nat} (hT : ∀ q < 1024, Tr q = .act (a q) (K q)) (ho : ∀ q < 1024, (a q).offer = some ⟨s, 0⟩) (hout : ∀ q < 1024, ¬Out (2 * σ) (a q)) (hnc : ∀ q < 1024, ∀ s g f, a q ≠ .coll s g f) :
        Quiet r ∨ (∃ j1 r0 ans, (runs t)[j1]? = some r0 ∧ j1 < n t ∧ mc (runs t) j1 = m' (q0 / 32) ∧ cc (runs t) j1 = 2 * σ ∧ j ≤ j1 ∧ j1 ≤ i ∧ Did (env k d t) (m' (q0 / 32)) (2 * σ) (a q0) ans r0 ∧ Cur' k d runs n t (j1 + 1) (K q0 ans) (m' (q0 / 32) + 1) (2 * σ + (a q0).clus) (C + (Qb + 1))) := by
      have hS : ∀ q < 32, H.LaneAt (th H.ru.world.set c (32 * (q0 / 32) + q)) (.act (a (32 * (q0 / 32) + q)) (K (32 * (q0 / 32) + q))) (m' (q0 / 32)) (es (32 * (q0 / 32) + q)) (ex (32 * (q0 / 32) + q)) C := fun q hq' => by
        have := hL (32 * (q0 / 32) + q) (by omega)
        rw [hT _ (by omega), show (32 * (q0 / 32) + q) / 32 = q0 / 32 by omega] at this; exact this
      have hSt' : Stood k d runs G n M Gx D c b σ I R A x H.Vs (th H.ru.world.set c (32 * (q0 / 32) + q0 % 32)) (.act (a (32 * (q0 / 32) + q0 % 32)) (K (32 * (q0 / 32) + q0 % 32))) (m' (q0 / 32)) j (es (32 * (q0 / 32) + q0 % 32)) C := by
        rw [hmt]; rw [← hT q0 hq]; exact hSt
      have := H.meets (w := q0 / 32) (by omega) (a := fun q => a (32 * (q0 / 32) + q)) (K := fun q => K (32 * (q0 / 32) + q)) (o := fun _ => ⟨s, 0⟩) (s := s) (es := fun q => es (32 * (q0 / 32) + q)) (ex := fun q => ex (32 * (q0 / 32) + q)) hS
        (fun q hq' => ho _ (by omega)) (fun _ _ => rfl) (fun q hq' => hout _ (by omega)) (q0 := q0 % 32) (Nat.mod_lt _ (by decide)) (fun s g f h => (hnc _ (by omega) s g f h).elim) (fun _ _ _ _ => rfl) (by rw [hmt]; exact hb.le) hSt'
      simp only [hmt] at this
      rcases this with ⟨h, -⟩ | ⟨j1, r0, ⟨g1, -⟩, g2, g3, g4, g5, g6, g7⟩
      · exact .inl ((h i r h1 h2.le hr).2 h2)
      rcases Nat.lt_or_ge i j1 with h | h
      · exact .inl (g6 i h1 h r hr)
      rcases g7 with ⟨g7, -⟩ | ⟨g7, -, ans, g8, g9, -⟩
      · have : j1 = n t := g7
        omega
      · exact .inr ⟨j1, r0, ans, g2, g7, g3, g5, g1, h, g8, g9⟩
    rcases hs with hs | ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs q0 hq] at hSt; exact .inl (hSt.cur.toCur.spent (.inl rfl) i r h1 hr)
    · choose! K hK using hs
      rcases go (a := fun _ => .bar s) (K := K) (s := s) hK (fun _ _ => rfl) (fun _ _ => by rintro (⟨⟨_, h⟩, -⟩ | ⟨⟨_, h⟩, -⟩) <;> cases h) (fun _ _ _ _ _ h => by cases h) with h | ⟨j1, r0, ans, g1, g2, g3, g4, g5, g6, g7, g8⟩
      · exact .inl h
      · rcases Nat.eq_or_lt_of_le g6 with rfl | g6
        · obtain rfl := Option.some.inj (hr.symm.trans g1)
          exact .inr ⟨_, ans, by rw [g3, g4]; exact g7, rfl⟩
        · have h5 := rnd_mono (runs t) (show j1 + 1 ≤ i by omega)
          rw [rnd_succ g1, (g7.shape (words W.set t)).2.2.2.2 ⟨_, rfl⟩] at h5
          have h6 := rnd_mono (runs t) g5; have h7 := (hSt.log.counts W).1; have h8 := hb.bars
          simp at h5; omega
    · choose! K K' hK using hs
      rcases go (a := fun _ => .arr s) (K := K) (s := s) (fun q hq => (hK q hq).1) (fun _ _ => rfl) (fun _ _ => by rintro (⟨⟨_, h⟩, h'⟩ | ⟨⟨_, h⟩, -⟩) <;> [omega; cases h]) (fun _ _ _ _ _ h => by cases h) with h | ⟨j1, r0, ans, g1, g2, g3, g4, g5, g6, g7, g8⟩
      · exact .inl h
      · rcases Nat.eq_or_lt_of_le g6 with rfl | g6
        · obtain rfl := Option.some.inj (hr.symm.trans g1)
          exact .inr ⟨_, ans, by rw [g3, g4]; exact g7, rfl⟩
        · have hans := g7.answers
          obtain rfl := List.length_eq_zero_iff.1 hans
          rw [(hK q0 hq).2] at g8
          rcases g8.step W.set with ⟨h, hnx⟩ | ⟨j2, r2, k1, k2, k3, k4, k5, hw⟩
          · exact .inl (h i r (by omega) hr)
          rcases Nat.lt_trichotomy i j2 with h | rfl | h
          · exact .inl (k3 i (by omega) h r hr)
          · obtain rfl := Option.some.inj (hr.symm.trans k2)
            cases hw with
            | did hd => exact .inr ⟨_, _, by rw [k4, k5]; exact hd, rfl⟩
            | out ho => exact (not_out_await (by omega) ho).elim
            | bad hb2 =>
              obtain ⟨L, hv⟩ := hSt.vis
              rw [(hK q0 hq).1] at hv
              have h9 : (th H.ru.world.set c q0).2.val / 32 = q0 / 32 := by rw [th_val _ hq]
              exact (W.await_good H.ru.told (Begin.start H.bg rfl) hb.stand (by omega) hv g1 g2 g7 hr h2.le hb2).elim
          · have h5 := cc_mono (rs := runs t) (show j2 + 1 ≤ i by omega)
            have hcr := W.cr_eq (t := t) (i := i)
            cases hw with
            | did hd hcu => have := hcu.cc; simp [Act.clus] at this; omega
            | out ho => exact (not_out_await (by omega) ho).elim
            | bad hb2 =>
              obtain ⟨L, hv⟩ := hSt.vis
              rw [(hK q0 hq).1] at hv
              exact (W.await_good H.ru.told (Begin.start H.bg rfl) hb.stand (by omega) hv g1 g2 g7 k2 (by omega) hb2).elim
/-- **A halted lane's records in the phase are few.** -/
theorem Hyp.few {C : Nat} {Tr : Nat → Tree} (hs : Sites Tr) {m' : Nat → Nat} {es ex : Nat → List Eff} (hL : ∀ q < 1024, H.LaneAt (th H.ru.world.set c q) (Tr q) (m' (q / 32)) (es q) (ex q) C) {q0 : Nat} (hq : q0 < 1024) :
    ∀ i r, i < n (th H.ru.world.set c q0) → rnd (runs (th H.ru.world.set c q0)) i = b → cr (runs (th H.ru.world.set c q0)) i = σ → (runs (th H.ru.world.set c q0))[i]? = some r → i ≤ C + (Qb + 1) := by
  have W := H.ru.world
  have hmt : 32 * (q0 / 32) + q0 % 32 = q0 := by omega
  cases hL q0 hq with
  | gone _ _ _ _ hk => intro i r h1 _ _ h4; have := hk i h1 (List.getElem?_eq_some_iff.1 h4).1; omega
  | @live j hb hSt hx =>
    intro i r h2 h3 h4 hr
    have hil := (List.getElem?_eq_some_iff.1 hr).1
    have hjC := hSt.cur.le
    rcases Nat.lt_or_ge i j with h1 | h1
    · omega
    set t := th H.ru.world.set c q0
    -- the barrier's record, where the lanes stand at `a`
    have go {a : Nat → Act} {K : Nat → List Nat → Tree} {s : Nat} (hT : ∀ q < 1024, Tr q = .act (a q) (K q)) (ho : ∀ q < 1024, (a q).offer = some ⟨s, 0⟩) (hout : ∀ q < 1024, ¬Out (2 * σ) (a q)) (hnc : ∀ q < 1024, ∀ s g f, a q ≠ .coll s g f) :
        i ≤ C ∨ (∃ j1 r0 ans, (runs t)[j1]? = some r0 ∧ j1 < n t ∧ mc (runs t) j1 = m' (q0 / 32) ∧ cc (runs t) j1 = 2 * σ ∧ j ≤ j1 ∧ j1 ≤ i ∧ Did (env k d t) (m' (q0 / 32)) (2 * σ) (a q0) ans r0 ∧ Cur' k d runs n t (j1 + 1) (K q0 ans) (m' (q0 / 32) + 1) (2 * σ + (a q0).clus) (C + (Qb + 1)) ∧ j1 ≤ C) := by
      have hS : ∀ q < 32, H.LaneAt (th H.ru.world.set c (32 * (q0 / 32) + q)) (.act (a (32 * (q0 / 32) + q)) (K (32 * (q0 / 32) + q))) (m' (q0 / 32)) (es (32 * (q0 / 32) + q)) (ex (32 * (q0 / 32) + q)) C := fun q hq' => by
        have := hL (32 * (q0 / 32) + q) (by omega)
        rw [hT _ (by omega), show (32 * (q0 / 32) + q) / 32 = q0 / 32 by omega] at this; exact this
      have hSt' : Stood k d runs G n M Gx D c b σ I R A x H.Vs (th H.ru.world.set c (32 * (q0 / 32) + q0 % 32)) (.act (a (32 * (q0 / 32) + q0 % 32)) (K (32 * (q0 / 32) + q0 % 32))) (m' (q0 / 32)) j (es (32 * (q0 / 32) + q0 % 32)) C := by
        rw [hmt]; rw [← hT q0 hq]; exact hSt
      have := H.meets (w := q0 / 32) (by omega) (a := fun q => a (32 * (q0 / 32) + q)) (K := fun q => K (32 * (q0 / 32) + q)) (o := fun _ => ⟨s, 0⟩) (s := s) (es := fun q => es (32 * (q0 / 32) + q)) (ex := fun q => ex (32 * (q0 / 32) + q)) hS
        (fun q hq' => ho _ (by omega)) (fun _ _ => rfl) (fun q hq' => hout _ (by omega)) (q0 := q0 % 32) (Nat.mod_lt _ (by decide)) (fun s g f h => (hnc _ (by omega) s g f h).elim) (fun _ _ _ _ => rfl) (by rw [hmt]; exact hb.le) hSt'
      simp only [hmt] at this
      rcases this with ⟨-, -, h⟩ | ⟨j1, r0, ⟨g1, g1'⟩, g2, g3, g4, g5, g6, g7⟩
      · exact .inl (h i h2 hil)
      rcases Nat.lt_or_ge i j1 with h | h
      · exact .inl (by omega)
      rcases g7 with ⟨g7, -⟩ | ⟨g7, -, ans, g8, g9, -⟩
      · have : j1 = n t := g7
        omega
      · exact .inr ⟨j1, r0, ans, g2, g7, g3, g5, g1, h, g8, g9, g1'⟩
    rcases hs with hs | ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs q0 hq] at hSt
      obtain ⟨-, -, q, T', m1, c1, hp, hq', -⟩ := hSt.cur
      have := hp.done_len (.inl rfl)
      simp at this; omega
    · choose! K hK using hs
      rcases go (a := fun _ => .bar s) (K := K) (s := s) hK (fun _ _ => rfl) (fun _ _ => by rintro (⟨⟨_, h⟩, -⟩ | ⟨⟨_, h⟩, -⟩) <;> cases h) (fun _ _ _ _ _ h => by cases h) with h | ⟨j1, r0, ans, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
      · omega
      · rcases Nat.eq_or_lt_of_le g6 with rfl | g6
        · omega
        · have h5 := rnd_mono (runs t) (show j1 + 1 ≤ i by omega)
          rw [rnd_succ g1, (g7.shape (words W.set t)).2.2.2.2 ⟨_, rfl⟩] at h5
          have h6 := rnd_mono (runs t) g5; have h7 := (hSt.log.counts W).1; have h8 := hb.bars
          simp at h5; omega
    · choose! K K' hK using hs
      rcases go (a := fun _ => .arr s) (K := K) (s := s) (fun q hq => (hK q hq).1) (fun _ _ => rfl) (fun _ _ => by rintro (⟨⟨_, h⟩, h'⟩ | ⟨⟨_, h⟩, -⟩) <;> [omega; cases h]) (fun _ _ _ _ _ h => by cases h) with h | ⟨j1, r0, ans, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
      · omega
      · rcases Nat.eq_or_lt_of_le g6 with rfl | g6
        · omega
        · have hans := g7.answers
          obtain rfl := List.length_eq_zero_iff.1 hans
          rw [(hK q0 hq).2] at g8
          rcases g8.step W.set with ⟨h, hnx⟩ | ⟨j2, r2, k1, k2, k3, k4, k5, hw⟩
          · have := hnx.2; omega
          have hjC2 := hw.le
          rcases Nat.lt_trichotomy i j2 with h | rfl | h
          · omega
          · omega
          · have h5 := cc_mono (rs := runs t) (show j2 + 1 ≤ i by omega)
            have hcr := W.cr_eq (t := t) (i := i)
            cases hw with
            | did hd hcu => have := hcu.cc; simp [Act.clus] at this; omega
            | out ho => exact (not_out_await (by omega) ho).elim
            | bad hb2 =>
              obtain ⟨L, hv⟩ := hSt.vis
              rw [(hK q0 hq).1] at hv
              exact (W.await_good H.ru.told (Begin.start H.bg rfl) hb.stand (by omega) hv g1 g2 g7 k2 (by omega) hb2).elim
end
end Lachesis.TopK
