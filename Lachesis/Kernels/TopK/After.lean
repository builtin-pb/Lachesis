import Kernels.TopK.Peace

/-! # What a phase leaves in memory -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

/-- The accesses after the phase. -/
def Aft (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (c b σ : Nat) (e : E) : Prop := ∃ (t : Thread k) (i k' : Nat) (fp : Fp) (o : Op Empty .thread), G.ev e = .own t (t, i) k' (.acc ⟨fp, o⟩) ∧ (t.1.val = c ∧ b < rnd (runs t) i ∧ σ ≤ cr (runs t) i ∨ rw_ k t.1 = rw_ k c ∧ σ < cr (runs t) i)

/-- The events up to its end. -/
def UpTo (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (c b σ : Nat) (w : E) : Prop := Past runs G c b σ w ∨ ∃ (t : Thread k) (i : Nat), t.1.val = c ∧ Of G w t i ∧ i < n t ∧ rnd (runs t) i = b ∧ cr (runs t) i = σ

theorem Aft.later {c b σ : Nat} {e : E} (h : Aft runs G c b σ e) : Later runs G c b σ e := by
  obtain ⟨t, i, k', fp, o, he, h | h⟩ := h
  · exact ⟨t, i, k', fp, o, he, .inl ⟨h.1, h.2.1.le, h.2.2⟩⟩
  · exact ⟨t, i, k', fp, o, he, .inr h⟩

variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r w : Nat}

/-- An mbarrier is begun at eight bytes of shared memory. -/
theorem World.fresh_by (W : World k d T0 runs G n) {e : E} {t : Thread k} {i : Nat} {fp : Fp} {cnt : MbCount} (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, .fresh cnt⟩)) : ∃ a, (env k d t).mbar (.sp .shared) a = some fp := by
  obtain ⟨_, p, r1, h0', -, hr1, hx, hd⟩ := W.own he
  obtain ⟨-, rfl⟩ := Prod.mk.inj h0'
  rcases hd with h | h | h | h
  · obtain ⟨-, h1 | ⟨xs, h1, hq⟩⟩ := h
    · simp [h1] at hx
    · rw [h1] at hx; have := hq _ (List.mem_of_getElem? (by simpa using hx)); exact this.elim
  · cases h with
    | mbInit hby => rcases p with _ | p <;> simp at hx; obtain ⟨rfl, -⟩ := hx; exact ⟨_, hby⟩
    | ld => simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx; obtain ⟨_, _, h⟩ := hx; simp at h
    | st => simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx; obtain ⟨_, _, h⟩ := hx; simp at h
    | pick | mapa => simp at hx
    | _ => rcases p with _ | _ | p <;> simp [meetRec, arrRec, awaitRec, barRec, failRec, tileRec] at hx
  · subst h; rcases p with _ | p <;> simp [failRec] at hx
  · cases h <;> rcases p with _ | _ | p <;> simp [meetRec, StepOut.fail] at hx

theorem World.fresh_isB (W : World k d T0 runs G n) {e : E} {t : Thread k} {i : Nat} {fp : Fp} {cnt : MbCount} (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, .fresh cnt⟩)) : ∀ l ∈ fp, IsB l :=
  let ⟨_, h⟩ := W.fresh_by he
  bytes_isB W.set h

theorem World.fresh_ne (W : World k d T0 runs G n) {e : E} {t : Thread k} {i : Nat} {fp : Fp} {cnt : MbCount} (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, .fresh cnt⟩)) : ∃ l, l ∈ fp :=
  let ⟨_, h⟩ := W.fresh_by he
  List.exists_mem_of_ne_nil _ (bytes_ne h)

/-- A record issues one copy. -/
theorem World.issue_one (W : World k d T0 runs G n) {t : Thread k} {i : Nat} {j j' w : E} {a} (hj : G.ev j = .own t (t, i) 0 (.issue .bulkMb)) (hj' : G.ev j' = .own t (t, i) 0 (.issue .bulkMb)) (hw : G.ev w = .unit j' a) : j' = j := by
  rcases W.every w with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨t1, i1, j1, rd1, cp1, sg1, _, _, _, _, ls, ld, lm, _, _, _, hr1, _, f1, f2, f3, f4, hc⟩
  · rw [hw] at h; cases h
  · rw [hw] at h; cases h
  have hjj : j1 = j' := by
    rcases hc with rfl | rfl | rfl
    · rw [hw] at f2; exact (Event.unit.inj f2).1.symm
    · rw [hw] at f3; exact (Event.unit.inj f3).1.symm
    · rw [hw] at f4; exact (Event.unit.inj f4).1.symm
  subst hjj
  rw [hj'] at f1; simp only [Event.own.injEq, Prod.mk.injEq] at f1
  obtain ⟨rfl, ⟨-, rfl⟩, -, -⟩ := f1
  exact W.place (x := .issue .bulkMb) (by simp [ownAt, hr1, tileRec]) (fun q y hq => by rcases q with _ | q <;> simp [ownAt, hr1, tileRec] at hq ⊢) hj' hj

theorem World.sig_one (W : World k d T0 runs G n) {t : Thread k} {i : Nat} {j e f : E} {x y z x' y' z'} (hj : G.ev j = .own t (t, i) 0 (.issue .bulkMb)) (he : G.ev e = .unit j (.signal x y z)) (hf : G.ev f = .unit j (.signal x' y' z')) : e = f := by
  rcases W.every e with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨t1, i1, j1, rd1, cp1, sg1, _, _, _, _, ls, ld, lm, _, _, hlt, hr1, hd1, f1, f2, f3, f4, hc'⟩
  · rw [he] at h; cases h
  · rw [he] at h; cases h
  have hjj : j1 = j := by
    rcases hc' with rfl | rfl | rfl
    · rw [he] at f2; exact (Event.unit.inj f2).1.symm
    · rw [he] at f3; exact (Event.unit.inj f3).1.symm
    · rw [he] at f4; exact (Event.unit.inj f4).1.symm
  subst hjj
  obtain ⟨j2, rd2, cp2, sg2, e1, e2, e3, e4, -, e5⟩ := W.copy hlt hr1
  obtain rfl : j2 = j1 := W.issue_one f1 e1 e2
  have sgn {f : E} {x y z} (hf : G.ev f = .unit j2 (.signal x y z)) : f = sg2 := by
    rcases e5 f _ hf with rfl | rfl | rfl
    · rw [hf] at e2; simp [Access.signal] at e2
    · rw [hf] at e3; simp [Access.signal] at e3
    · rfl
  rw [sgn he, sgn hf]

section
variable {c : Fin k.nctas} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r)
include H

/-- The phase's writes are its movers'. -/
theorem Hyp.mover {es : Nat → List Eff} {xs : Nat → Nat → List Eff} (hxs : ∀ q < 1024, H.Tells es q (xs q)) {l : Loc} (hB : IsB l) {q i : Nat} {e : E} (hq : q < 1024) (hi : i < n (th H.ru.world.set c q)) (h1 : rnd (runs (th H.ru.world.set c q)) i = b)
    (h2 : cr (runs (th H.ru.world.set c q)) i = σ) (he : Of G e (th H.ru.world.set c q) i) (hel : G.In e l) (hw : G.Writes e) : ∃ y ∈ xs q i, Mover G (th H.ru.world.set c q) i e l y ∧ cc (runs (th H.ru.world.set c q)) i = 2 * σ := by
  rcases (hxs q hq).kind i e l hi h1 h2 he hel hB with ⟨-, h, -⟩ | ⟨hk, hcc⟩
  · exact (h hw).elim
  · rcases hk.sort with ⟨fp, v', -, hfe, -⟩ | ⟨fp, k', o, -, hfe, -, -, ho | ho⟩ | ⟨ls, ld, mb, j, v', -, -, hfe, -⟩ | ⟨y, hy, h⟩
    · exact (reads_only hfe hw).elim
    · rw [ho] at hfe; exact (reads_only hfe hw).elim
    · rw [ho] at hfe; exact (reads_only hfe hw).elim
    · exact (by simp [Exec.Writes, Exec.acc?, hfe, Op.writes] at hw)
    · exact ⟨y, hy, h, hcc⟩

/-- An own event of the phase comes before what is after it. -/
theorem Hyp.then {q i : Nat} {e : E} {fp : Fp} {o : Op Empty .thread} (he : G.ev e = .own (th H.ru.world.set c q) (th H.ru.world.set c q, i) 0 (.acc ⟨fp, o⟩)) (h1 : rnd (runs (th H.ru.world.set c q)) i = b) (hcc : cc (runs (th H.ru.world.set c q)) i = 2 * σ) :
    ∀ f, Aft runs G c b σ f → G.Cause e f := by
  have W := H.ru.world
  rintro f ⟨t, j, k', fp', o', hf, ⟨h3, h4, -⟩ | ⟨h3, h4⟩⟩
  · exact W.cause_bar he hf (by decide) (Fin.ext h3.symm) (by omega)
  · have := W.cr_eq (t := th H.ru.world.set c q) (i := i)
    exact W.cause_clu he hf (by decide) h3.symm (by omega) (by omega)

/-- An atomic's event writes a number. -/
theorem Hyp.atom_num {q i : Nat} {e : E} {fp : Fp} {op a v'} (he : G.ev e = .own (th H.ru.world.set c q) (th H.ru.world.set c q, i) 0 (.acc ⟨fp, atomOp op a v'⟩)) (hi : i < n (th H.ru.world.set c q)) (h1 : rnd (runs (th H.ru.world.set c q)) i = b)
    (h2 : cr (runs (th H.ru.world.set c q)) i = σ) {v0 : Nat} (hv : M.word [] fp = some v0) : AtomAt runs G n c b σ fp e ∧ ∃ z, G.wv e = .num z := by
  have W := H.ru.world
  have hat : AtomAt runs G n c b σ fp e := by
    refine ⟨_, i, op, a, v', he, rfl, h1, h2, hi, ?_⟩
    obtain ⟨_, p, r0, h0, -, hr, hx, hd⟩ := W.own he
    obtain ⟨-, rfl⟩ := Prod.mk.inj h0
    rw [hr]; congr 1
    rcases hd with h | h | h | h
    · obtain ⟨-, h1 | ⟨xs, h1, hq⟩⟩ := h
      · simp [h1] at hx
      · rw [h1] at hx; have := hq _ (List.mem_of_getElem? (by simpa using hx)); exact this.elim
    · cases h with
      | atom => rcases p with _ | p <;> simp at hx; obtain ⟨rfl, hx⟩ := hx; exact congrArg (fun o => (⟨[[.acc ⟨_, o⟩]], []⟩ : Rec)) hx
      | ld => simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx; obtain ⟨_, _, h⟩ := hx; simp [atomOp] at h
      | st => simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx; obtain ⟨_, _, h⟩ := hx; simp [atomOp] at h
      | pick | mapa => simp at hx
      | _ => rcases p with _ | _ | p <;> simp [meetRec, arrRec, awaitRec, barRec, failRec, tileRec, atomOp] at hx
    · subst h; rcases p with _ | p <;> simp [failRec] at hx
    · cases h <;> rcases p with _ | _ | p <;> simp [meetRec, StepOut.fail, atomOp] at hx
  obtain ⟨Sx, hS, hl, -⟩ := H.line hv hat
  have hm := (hS e).2 hat
  obtain ⟨z, _, hz, hlt, -⟩ := hl.value W.adm e hm
  exact ⟨hat, _, (hl.facts hm).2.2.2 z hlt hz⟩

/-- What is in a log was done. -/
theorem Hyp.real {q j : Nat} {es : List Eff} (hL : Log d runs G n M (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x (th H.ru.world.set c q)) (th H.ru.world.set c q) (I (th H.ru.world.set c q)) (2 * σ) j es) (hb : rnd (runs (th H.ru.world.set c q)) (I (th H.ru.world.set c q)) = b)
    {y : Eff} (hy : y ∈ es) {l : Loc} (hl : l ∈ y.locs) : ∃ i e, i < n (th H.ru.world.set c q) ∧ rnd (runs (th H.ru.world.set c q)) i = b ∧ cr (runs (th H.ru.world.set c q)) i = σ ∧ cc (runs (th H.ru.world.set c q)) i = 2 * σ ∧ Mover G (th H.ru.world.set c q) i e l y := by
  have W := H.ru.world
  set t := th H.ru.world.set c q
  obtain ⟨i, h1, h2, h3, r0, a, ans, xs, hr, hd, hcc, he, hx, hm, -⟩ := hL.of_mem hy
  have hcr := W.cr_eq (t := t) (i := i)
  have hrn : rnd (runs t) i = b := by have := (hL.counts W).1; have := rnd_mono (runs t) h1; have := rnd_mono (runs t) h2.le; omega
  suffices h : ∃ e, Mover G t i e l y by obtain ⟨e, h⟩ := h; exact ⟨i, e, h3, hrn, by omega, hcc, h⟩
  cases hx with
  | @st sp w a vs fps hf hdj =>
    cases hd with
    | stNot h => rw [hf] at h; cases h
    | st h =>
      rw [hf] at h; cases h
      obtain ⟨⟨fp, u⟩, g1, rfl⟩ := List.mem_map.1 hm
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 g1
      obtain ⟨e, he⟩ := W.event (k' := 0) (j := p) h3 (show ownAt runs t i 0 p = some (.acc ⟨fp, .write .weak (u % 2 ^ (8 * w))⟩) by simp [ownAt, hr, hp])
      exact ⟨e, .put he hl⟩
  | atom hby =>
    obtain rfl := List.mem_singleton.1 hm
    cases hd with
    | atomNot h => rw [hby] at h; cases h
    | atom h => rw [hby] at h; cases h; obtain ⟨e, he⟩ := W.event (k' := 0) (j := 0) h3 (by simp only [ownAt, hr]; rfl); exact ⟨e, .tick he hl⟩
  | @mbInit a m fp hby hmm =>
    obtain rfl := List.mem_singleton.1 hm
    obtain ⟨cnt, g1, g2⟩ := mbCount_some hmm
    cases hd with
    | mbInitNot h => rcases h with h | h
                     · rw [hby] at h; cases h
                     · rw [g1] at h; cases h
    | mbInit h h' => rw [hby] at h; cases h; rw [g1] at h'; cases h'; obtain ⟨e, he⟩ := W.event (k' := 0) (j := 0) h3 (by simp only [ownAt, hr]; rfl); exact ⟨e, by rw [← g2]; exact .mbI he hl⟩
  | @expect a tx fp x hby hxx =>
    obtain rfl := List.mem_singleton.1 hm
    obtain ⟨cnt, g1, g2⟩ := mbCount_some (m := 1) (by decide)
    generalize hone : (1 : Nat) = one at hd
    cases hd with
    | expectNot h => subst hone; rcases h with h | h
                     · rw [hby] at h; cases h
                     · rw [g1] at h; cases h
    | expect h h' =>
      subst hone; rw [hby] at h; cases h; rw [g1] at h'; cases h'
      obtain ⟨e, he⟩ := W.event (k' := 0) (j := 0) h3 (by simp only [ownAt, hr]; rfl)
      refine ⟨e, .exp (v := ‹_›) ?_ hl⟩
      rw [he, g2, show ((tx % 2 ^ 32 : Nat) : Int) = tx by omega]
  | @copy dst src m' a ls ld fp g1 g2 g3 g4 =>
    obtain rfl := List.mem_singleton.1 hm
    cases hd with
    | copyNot h => rw [Nat.mod_eq_of_lt (g4.2.2.trans (by decide))] at h; simp [g1, g2, g3, g4.1] at h
    | @copy _ _ _ _ ls ld lm v w h1' h2' h3' =>
      have hq2 : m' % 2 ^ 32 = m' := Nat.mod_eq_of_lt (by omega)
      rw [hq2, g1] at h1'; cases h1'
      rw [hq2, g2] at h2'; cases h2'
      rw [g3] at h3'; cases h3'
      obtain ⟨j, rd, cp, sg, e1, e2, e3, e4, -, -⟩ := W.copy h3 hr
      have hlen : ld.length = m' := by
        simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at g2
        obtain ⟨_, -, g2⟩ := g2
        simpa using (mapM_getElem? g2).1
      rcases List.mem_append.1 hl with hl | hl
      · exact ⟨cp, .cp e1 e3 hl⟩
      · exact ⟨sg, .sg (v := w) e1 (by rw [e4, hlen, hq2]) hl⟩
  | ld | coll | pick | mapa => cases hm
  | poll => obtain rfl := List.mem_singleton.1 hm; cases hl
end
end Lachesis.TopK
