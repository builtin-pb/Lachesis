import Kernels.TopK.Kinds

/-! # No two events of a phase quarrel, nor one with what came before -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

/-- Two events that make no race. -/
def Peace (G : Exec (ids (Thread k) Nat Nat Loc) E) (e f : E) : Prop := G.SameUnit e f ∨ G.AtomicWith e f ∨ G.Cause e f ∨ G.Cause f e ∨ G.SameWrite e f

theorem Peace.symm {e f : E} (h : Peace G e f) : Peace G f e := by
  rcases h with ⟨i, h1, h2⟩ | h | h | h | ⟨h1, h2, h3, h4, h5⟩
  · exact .inl ⟨i, h2, h1⟩
  · exact .inr (.inl h.symm)
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr ⟨h2, h1, h3.symm, h4.symm, by rw [← h4]; exact h5⟩)))

theorem together_meet {y z : Eff} {l : Loc} (h : Together y z) (hy : l ∈ y.locs) (hz : l ∈ z.locs) :
    (∃ fp o a x o' a' x', y = .tick fp o a x ∧ z = .tick fp o' a' x') ∨ ∃ fp v, y = .put fp v ∧ z = .put fp v := by
  cases y <;> cases z <;> simp only [Together, Eff.locs] at h hy hz <;>
    first
    | exact (h l hy hz).elim
    | (rcases h with rfl | h
       · exact .inl ⟨_, _, _, _, _, _, _, rfl, rfl⟩
       · exact (h l hy hz).elim)
    | (rcases h with h | ⟨rfl, rfl⟩
       · exact (h l hy hz).elim
       · exact .inr ⟨_, _, rfl, rfl⟩)
    | cases hy
    | cases hz

/-- The effects that change places: what their events at `l` are. -/
inductive Mover (G : Exec (ids (Thread k) Nat Nat Loc) E) (t : Thread k) (i : Nat) (e : E) (l : Loc) : Eff → Prop
  | put {fp v} (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, .write .weak v⟩)) (hl : l ∈ fp) : Mover G t i e l (.put fp v)
  | tick {fp op a v y} (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, atomOp op a v⟩)) (hl : l ∈ fp) : Mover G t i e l (.tick fp op a y)
  | mbI {fp cnt} (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, .fresh cnt⟩)) (hl : l ∈ fp) : Mover G t i e l (.mbI fp cnt.1)
  | exp {fp v} {tx : Nat} (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .cta) (.mb 1 (tx : Int)) (some .ret) v⟩)) (hl : l ∈ fp) : Mover G t i e l (.exp fp tx)
  | cp {ls ld mb j rd} (hj : G.ev j = .own t (t, i) 0 (.issue .bulkMb)) (he : G.ev e = .unit j ⟨ld, .copy rd⟩) (hl : l ∈ ld) : Mover G t i e l (.cpy ls ld mb)
  | sg {ls ld mb j v} (hj : G.ev j = .own t (t, i) 0 (.issue .bulkMb)) (he : G.ev e = .unit j (.signal mb (.mb 0 (-(ld.length : Int))) v)) (hl : l ∈ mb) : Mover G t i e l (.cpy ls ld mb)

theorem Mover.locs {t : Thread k} {i : Nat} {e : E} {l : Loc} {y : Eff} (h : Mover G t i e l y) : l ∈ y.locs := by
  cases h <;> first | assumption | exact List.mem_append.2 (.inl ‹_›) | exact List.mem_append.2 (.inr ‹_›)

theorem Mover.writes {t : Thread k} {i : Nat} {e : E} {l : Loc} {y : Eff} (h : Mover G t i e l y) : G.Writes e := by
  cases h <;> simp [Exec.Writes, Exec.acc?, *, Op.writes, atomOp, Access.signal]

theorem Mover.of {t : Thread k} {i : Nat} {e : E} {l : Loc} {y : Eff} (h : Mover G t i e l y) : Of G e t i := by
  cases h <;> first | exact .inl ⟨_, _, ‹_›⟩ | exact .inr ⟨_, _, _, _, ‹_›, ‹_›⟩

/-- Its event is the thread's own. -/
theorem Mover.own {t : Thread k} {i : Nat} {e : E} {l : Loc} {y : Eff} (h : Mover G t i e l y) (hy : ∀ a b c, y ≠ .cpy a b c) : ∃ fp o, G.ev e = .own t (t, i) 0 (.acc ⟨fp, o⟩) := by
  cases h <;> first | exact ⟨_, _, ‹_›⟩ | exact (hy _ _ _ rfl).elim

theorem Mover.fp {t : Thread k} {i : Nat} {e : E} {l : Loc} {y : Eff} (h : Mover G t i e l y) (hy : ∀ a b c, y ≠ .cpy a b c) : G.fp e = y.locs := by
  cases h <;> first | exact (hy _ _ _ rfl).elim | simp [Exec.fp, *, Ev.fp, Eff.locs]

theorem Mover.unit {t : Thread k} {i : Nat} {e : E} {l : Loc} {a b c : Fp} (h : Mover G t i e l (.cpy a b c)) : ∀ x, G.ev e ≠ .own t (t, i) 0 x := by
  intro x hx; cases h with
  | cp _ h => rw [hx] at h; cases h
  | sg _ h => rw [hx] at h; cases h

/-- An event at a byte loads, waits, reads a copy's source, or moves something. -/
theorem Kind.sort {Pa : E → Prop} {rd : Loc → Prop} {t : Thread k} {i : Nat} {xs : List Eff} {e : E} {l : Loc} (h : Kind d G Pa rd t i xs e l) :
    (∃ fp v, xs = [] ∧ G.ev e = .own t (t, i) 0 (.acc ⟨fp, .read .weak .ret v⟩) ∧ l ∈ fp ∧ rd l ∧ (∀ w l, G.rf w l e → ∃ x, G.wv w = .num x) ∧ ∀ w, Pa w → G.Writes w → G.In w l → G.IsInit w ∨ G.Cause w e) ∨
    (∃ fp k' o, .pol fp ∈ xs ∧ G.ev e = .own t (t, i) k' (.acc ⟨fp, o⟩) ∧ k' < 2 ∧ l ∈ fp ∧ (o = .read (.strong .relaxed .cta) (.test (.parity false)) o.rvd ∨ o = .read (.strong .acquire .cta) (.wait (.parity false)) o.rvd)) ∨
    (∃ ls ld mb j v, .cpy ls ld mb ∈ xs ∧ G.ev j = .own t (t, i) 0 (.issue .bulkMb) ∧ G.ev e = .unit j ⟨ls, .read .weak (.feed .src) v⟩ ∧ l ∈ ls) ∨
    ∃ y ∈ xs, Mover G t i e l y := by
  cases h with
  | load hx he hl hr hs hp => exact .inl ⟨_, _, hx, he, hl, hr, hs, hp⟩
  | pol hx he hk ho hl _ => exact .inr (.inl ⟨_, _, _, hx, he, hk, hl, ho⟩)
  | rd hx hj he hl => exact .inr (.inr (.inl ⟨_, _, _, _, _, hx, hj, he, hl⟩))
  | put hx he hl => exact .inr (.inr (.inr ⟨_, hx, .put he hl⟩))
  | tick hx he hl => exact .inr (.inr (.inr ⟨_, hx, .tick he hl⟩))
  | mbI hx he hl => exact .inr (.inr (.inr ⟨_, hx, .mbI he hl⟩))
  | exp hx he hl => exact .inr (.inr (.inr ⟨_, hx, .exp he hl⟩))
  | cp hx hj he hl => exact .inr (.inr (.inr ⟨_, hx, .cp hj he hl⟩))
  | sg hx hj he hl => exact .inr (.inr (.inr ⟨_, hx, .sg hj he hl⟩))

theorem reads_only {e : E} {t : Thread k} {q k' fp s u v} (he : G.ev e = .own t q k' (.acc ⟨fp, .read s u v⟩)) : ¬G.Writes e := by simp [Exec.Writes, Exec.acc?, he, Op.writes]

/-- What a phase's logs have been shown to be. -/
structure Good (M : Mem) (Inp D : Loc → Prop) (early : Prop) (es : Nat → List Eff) : Prop where
  fits : Compat es
  plain : ∀ q < 1024, ∀ fp v, .put fp v ∈ es q → (∀ l ∈ fp, (M l).plain) ∧ (early → ∀ l ∈ fp, ¬D l)
  src : ∀ q < 1024, ∀ ls ld mb, .cpy ls ld mb ∈ es q → ∀ l ∈ ls, Inp l

/-- Same-thread accesses of one place are strong together. -/
theorem same_thread {e f : E} {t : Thread k} {q q' k1 k2 fp o o'} (he : G.ev e = .own t q k1 (.acc ⟨fp, o⟩)) (hf : G.ev f = .own t q' k2 (.acc ⟨fp, o'⟩)) (ho : ∀ v, o ≠ .nc v) (ho' : ∀ v, o' ≠ .nc v) : G.AtomicWith e f :=
  .inl (.of_acc he hf (.inl rfl) ho ho')

theorem ticks_atomic {e f : E} {t t' : Thread k} {q q' fp op a v op' a' v'} (he : G.ev e = .own t q 0 (.acc ⟨fp, atomOp op a v⟩)) (hf : G.ev f = .own t' q' 0 (.acc ⟨fp, atomOp op' a' v'⟩)) : G.AtomicWith e f :=
  .inl (.of_acc he hf (.inr ⟨by simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, he, atomOp, Op.scope?, Exec.deviceOf], by simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, hf, atomOp, Op.scope?, Exec.deviceOf]⟩) (by simp [atomOp]) (by simp [atomOp]))

/-- Two movers in different threads. -/
theorem Mover.peace_apart {t t' : Thread k} {i i' : Nat} {e f : E} {l : Loc} {y z : Eff} (he : Mover G t i e l y) (hf : Mover G t' i' f l z) (h : Together y z) : Peace G e f := by
  rcases together_meet h he.locs hf.locs with ⟨fp, o, a, x, o', a', x', rfl, rfl⟩ | ⟨fp, v, rfl, rfl⟩
  · cases he with | tick he _ => cases hf with | tick hf _ => exact .inr (.inl (ticks_atomic he hf))
  · cases he with | put he _ => cases hf with | put hf _ =>
      refine .inr (.inr (.inr (.inr ⟨⟨by simp [Exec.Writes, Exec.acc?, he, Op.writes], by simp [Exec.Reads, Exec.acc?, he, Op.reads]⟩, ⟨by simp [Exec.Writes, Exec.acc?, hf, Op.writes], by simp [Exec.Reads, Exec.acc?, hf, Op.reads]⟩, by simp [Exec.fp, he, hf, Ev.fp], by simp [Exec.wv, Exec.acc?, he, hf], by simp [Exec.wv, Exec.acc?, he]⟩)))

/-- Two movers in one thread, one record after the other. -/
theorem Mover.peace_after (W : World k d T0 runs G n) {t : Thread k} {i i' : Nat} (hi : i < i') {e f : E} {l : Loc} {y z : Eff} (he : Mover G t i e l y) (hf : Mover G t i' f l z) (h : Follow y z) : Peace G e f := by
  by_cases hy : ∃ a b c, y = .cpy a b c
  · obtain ⟨ls, ld, mb, rfl⟩ := hy
    cases hf with
    | exp hf hl' =>
      obtain ⟨h1, h2⟩ := h
      cases he with
      | cp _ _ hl => exact (h1 l hl' hl).elim
      | sg hj he hl =>
        rcases h2 with ⟨rfl, -⟩ | h2
        · obtain ⟨-, -, g1, g2, -⟩ := sig_facts he
          exact .inr (.inl (.inr ⟨g2, by simp [Exec.obj, Exec.acc?, hf, Op.obj, Upd.obj], fun l => by rw [Exec.In, Exec.In, g1]; simp [Exec.fp, hf, Ev.fp]⟩))
        · exact (h2 l hl' hl).elim
    | _ => exact (h l he.locs (by first | assumption | exact List.mem_append.2 (.inl ‹_›) | exact List.mem_append.2 (.inr ‹_›))).elim
  · by_cases hz : ∃ a b c, z = .cpy a b c
    · obtain ⟨ls, ld, mb, rfl⟩ := hz
      cases he with
      | exp he hl =>
        obtain ⟨h1, h2⟩ := h
        cases hf with
        | cp _ _ hl' => exact (h1 l hl hl').elim
        | sg hj hf hl' =>
          rcases h2 with ⟨rfl, -⟩ | h2
          · obtain ⟨-, -, g1, g2, -⟩ := sig_facts hf
            exact .inr (.inl (.inr ⟨by simp [Exec.obj, Exec.acc?, he, Op.obj, Upd.obj], g2, fun l => by rw [Exec.In, Exec.In, g1]; simp [Exec.fp, he, Ev.fp]⟩))
          · exact (h2 l hl hl').elim
      | cp | sg => exact (hy ⟨_, _, _, rfl⟩).elim
      | _ => exact (h l (by assumption) hf.locs).elim
    · obtain ⟨_, _, he'⟩ := he.own fun a b c h => hy ⟨a, b, c, h⟩
      obtain ⟨_, _, hf'⟩ := hf.own fun a b c h => hz ⟨a, b, c, h⟩
      exact .inr (.inr (.inl (W.cause_po he' hf' (.inl hi))))

variable {M0 : Mem} {Inp : Loc → Prop} {Gx D : Nat → Loc → Prop} {X : Loc → Prop} {S : Nat → Nat → Option (List Nat)} {b σ : Nat} {I : Thread k → Nat} {L0 : Nat → List Nat} {m0 : Nat → Nat} {Ts : Thread k → Tree} {M : Mem}
  {R : Thread k → Loc → Prop} {A : Loc → Prop} {x : Fp} {v r w : Nat}

/-- What came before a phase, at bytes: the parameter's and the input's are only read; other accesses are at rest of the cluster's barrier, or a copy's; and before copies come, where they go, only mbarriers are begun. -/
structure Tidy (k : KLaunch) (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (n : Thread k → Nat) (Inp : Loc → Prop) (D : Nat → Loc → Prop) (c b σ : Nat) : Prop where
  own : ∀ (t : Thread k) (i : Nat) (f : E) (l : Loc), Of G f t i → i < n t → Old k runs c b σ t i → G.In f l → IsB l → (IsPar l ∨ Inp l) ∧ ¬G.Writes f ∨ (∃ k' fp o, G.ev f = .own t (t, i) k' (.acc ⟨fp, o⟩) ∧ k' < 2 ∧ cc (runs t) i % 2 = 0) ∨ G.Writes f
  fresh : σ = 0 → b ≤ 1 → ∀ (t : Thread k) (i : Nat) (f : E) (l : Loc), Of G f t i → i < n t → Old k runs c b σ t i → G.In f l → IsB l → D c l → IsPar l ∨ ∃ fp cnt, G.ev f = .own t (t, i) 0 (.acc ⟨fp, .fresh cnt⟩)

/-- What thread `q` of the block does at bytes in the phase, the effects of its record `i` being `xs i`. -/
structure Hyp.Tells {c : Fin k.nctas} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r) (es : Nat → List Eff) (q : Nat) (xs : Nat → List Eff) : Prop where
  kind : ∀ i e l, i < n (th H.ru.world.set c q) → rnd (runs (th H.ru.world.set c q)) i = b → cr (runs (th H.ru.world.set c q)) i = σ → Of G e (th H.ru.world.set c q) i → G.In e l → IsB l →
    (IsPar l ∧ ¬G.Writes e ∧ ∃ k' fp v, G.ev e = .own (th H.ru.world.set c q) (th H.ru.world.set c q, i) k' (.acc ⟨fp, .read .weak .ret v⟩)) ∨ Kind d G (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x (th H.ru.world.set c q)) (th H.ru.world.set c q) i (xs i) e l ∧ cc (runs (th H.ru.world.set c q)) i = 2 * σ
  mem : ∀ i, ∀ y ∈ xs i, y ∈ es q ∧ Held M y
  follow : ∀ i i', i < i' → ∀ y ∈ xs i, ∀ z ∈ xs i', Follow y z
  recs : ∀ i r, i < n (th H.ru.world.set c q) → rnd (runs (th H.ru.world.set c q)) i = b → cr (runs (th H.ru.world.set c q)) i = σ → (runs (th H.ru.world.set c q))[i]? = some r →
    Quiet r ∨ ∃ a ans, Did (env k d (th H.ru.world.set c q)) (mc (runs (th H.ru.world.set c q)) i) (cc (runs (th H.ru.world.set c q)) i) a ans r ∧
      (a.meets = 1 ∨ Effs (env k d (th H.ru.world.set c q)) a ans (xs i) ∧ Fed d G (Past runs G c b σ) (Rd k d runs G n Gx D c b σ R A x (th H.ru.world.set c q)) (th H.ru.world.set c q) i a)

section
variable {c : Fin k.nctas} (H : Hyp k d T0 runs G n M0 Inp Gx D X S c b σ I L0 m0 Ts M R A x v r)
include H

/-- **All that a block does at bytes in a phase**, record by record. -/
theorem Hyp.tells {C : Nat} {Tr : Nat → Tree} (hs : Sites Tr) {m' : Nat → Nat} {es ex : Nat → List Eff} (hL : ∀ q < 1024, H.LaneAt (th H.ru.world.set c q) (Tr q) (m' (q / 32)) (es q) (ex q) C) (hF : ∀ q < 1024, (es q).Pairwise Follow) :
    ∃ xs : Nat → Nat → List Eff, ∀ q < 1024, H.Tells es q (xs q) := by
  have W := H.ru.world
  have key : ∀ q, ∃ xs : Nat → List Eff, q < 1024 → H.Tells es q xs := fun q => by
    by_cases hq : q < 1024
    swap
    · exact ⟨fun _ => [], fun h => (hq h).elim⟩
    obtain ⟨j, es0, h1, h2, h3⟩ := H.rest hs hL hq
    obtain ⟨xs, g1, g2, g3⟩ := h2.table
    have hF0 : es0.Pairwise Follow := by have := hF q hq; rw [h1] at this; exact (List.pairwise_append.1 this).1
    refine ⟨fun i => if I (th H.ru.world.set c q) ≤ i ∧ i < j then xs i else [], fun _ => ?_⟩
    have inlog {i : Nat} {y : Eff} (hy : y ∈ if I (th H.ru.world.set c q) ≤ i ∧ i < j then xs i else []) : (I (th H.ru.world.set c q) ≤ i ∧ i < j) ∧ y ∈ xs i := by
      split at hy
      · exact ⟨‹_›, hy⟩
      · cases hy
    have low {i : Nat} (hi : i < n (th H.ru.world.set c q)) (hb : rnd (runs (th H.ru.world.set c q)) i = b) (hcr : cr (runs (th H.ru.world.set c q)) i = σ) {r} (hr : (runs (th H.ru.world.set c q))[i]? = some r) : I (th H.ru.world.set c q) ≤ i := (seen H.ru H.bg rfl hr hi.le hb hcr).1
    refine ⟨fun i e l hi hb hcr hO hl hB => ?_, fun i y hy => ?_, fun i i' hii y hy z hz => ?_, fun i r hi hb hcr hr => ?_⟩
    · obtain ⟨r, hr⟩ : ∃ r, (runs (th H.ru.world.set c q))[i]? = some r := by
        rcases hO with ⟨_, _, he⟩ | ⟨_, _, _, _, _, he⟩ <;> obtain ⟨_, _, r, h0, -, hr, -⟩ := W.own he <;> obtain ⟨-, rfl⟩ := Prod.mk.inj h0 <;> exact ⟨r, hr⟩
      have hI := low hi hb hcr hr
      by_cases hj : i < j
      · obtain ⟨r', hr', -, ⟨hq, -⟩ | ⟨a, ans, hd, hcc, he, hx, hf, hh⟩⟩ := g1 i hI hj
        · exact .inl (W.quiet_at hr' hq hO hl)
        · right; rw [ite_eq_left ⟨hI, hj⟩]; exact ⟨W.kind hr' hi hd hx hf hO hl hB, hcc⟩
      · rcases h3 i r (by omega) hi hb hcr hr with hq | ⟨a, ans, hd, ha⟩
        · exact .inl (W.quiet_at hr hq hO hl)
        · exact (W.sync_at hr hd ha hO hl hB).elim
    · obtain ⟨⟨k1, k2⟩, k3⟩ := inlog hy
      obtain ⟨r', hr', -, ⟨-, k4⟩ | ⟨a, ans, hd, hcc, he, hx, hf, hh⟩⟩ := g1 i k1 k2
      · rw [k4] at k3; cases k3
      · exact ⟨by rw [h1]; exact List.mem_append.2 (.inl (g2 i k1 k2 y k3)), hh y k3⟩
    · obtain ⟨⟨k1, k2⟩, k3⟩ := inlog hy
      obtain ⟨⟨k1', k2'⟩, k3'⟩ := inlog hz
      exact g3 Follow hF0 i i' k1 hii k2' y k3 z k3'
    · have hI := low hi hb hcr hr
      by_cases hj : i < j
      · obtain ⟨r', hr', -, ⟨hq, -⟩ | ⟨a, ans, hd, hcc, he, hx, hf, hh⟩⟩ := g1 i hI hj
        · obtain rfl := Option.some.inj (hr.symm.trans hr'); exact .inl hq
        · obtain rfl := Option.some.inj (hr.symm.trans hr')
          exact .inr ⟨a, ans, by rw [hcc]; exact hd, .inr ⟨by rw [ite_eq_left ⟨hI, hj⟩]; exact hx, hf⟩⟩
      · exact (h3 i r (by omega) hi hb hcr hr).imp_right fun ⟨a, ans, hd, ha⟩ => ⟨a, ans, hd, .inl ha⟩
  choose xs hxs using key
  exact ⟨xs, fun q hq => hxs q hq⟩

omit H in
/-- Two events that one effect of a record tells of. -/
theorem Mover.peace_same (W : World k d T0 runs G n) {t : Thread k} {i : Nat} {e f : E} {l : Loc} {y : Eff} (he : Mover G t i e l y) (hf : Mover G t i f l y) : Peace G e f := by
  have unit {j j' : E} (hj : G.ev j = .own t (t, i) 0 (.issue .bulkMb)) (hj' : G.ev j' = .own t (t, i) 0 (.issue .bulkMb)) {a a'} (h1 : G.ev e = .unit j a) (h2 : G.ev f = .unit j' a') : Peace G e f := by
    obtain ⟨_, q, r, h0, -, hr, hx, hd⟩ := W.own hj
    obtain ⟨-, rfl⟩ := Prod.mk.inj h0
    obtain ⟨_, q', r', h0', -, hr', hx', -⟩ := W.own hj'
    obtain ⟨-, rfl⟩ := Prod.mk.inj h0'
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    rcases W.every e with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨t1, i1, j1, rd1, cp, sg, dst, src, m1, mb, ls, ld, lm, v, w, hlt, hr1, hd1, e1, e2, e3, e4, hc⟩
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
    have hjj : j1 = j := by
      rcases hc with rfl | rfl | rfl
      · rw [h1] at e2; exact (Event.unit.inj e2).1.symm
      · rw [h1] at e3; exact (Event.unit.inj e3).1.symm
      · rw [h1] at e4; exact (Event.unit.inj e4).1.symm
    subst hjj
    rw [hj] at e1; simp only [Event.own.injEq, Prod.mk.injEq] at e1
    obtain ⟨rfl, ⟨-, rfl⟩, -, -⟩ := e1
    have : j1 = j' := W.place (x := .issue .bulkMb) (by simp [ownAt, hr1, tileRec]) (fun q y hq => by rcases q with _ | q <;> simp [ownAt, hr1, tileRec] at hq ⊢) hj hj'
    subst this
    exact .inl ⟨j1, by simp [Exec.issueOf, h1], by simp [Exec.issueOf, h2]⟩
  by_cases hy : ∃ a b c, y = .cpy a b c
  · obtain ⟨_, _, _, rfl⟩ := hy
    cases he with
    | cp hj he _ => cases hf with
      | cp hj' hf _ => exact unit hj hj' he hf
      | sg hj' hf _ => exact unit hj hj' he hf
    | sg hj he _ => cases hf with
      | cp hj' hf _ => exact unit hj hj' he hf
      | sg hj' hf _ => exact unit hj hj' he hf
  · obtain ⟨fp, o, he'⟩ := he.own fun a b c h => hy ⟨a, b, c, h⟩
    obtain ⟨fp', o', hf'⟩ := hf.own fun a b c h => hy ⟨a, b, c, h⟩
    have : fp = fp' := by
      have h1 := he.fp fun a b c h => hy ⟨a, b, c, h⟩
      have h2 := hf.fp fun a b c h => hy ⟨a, b, c, h⟩
      simp only [Exec.fp, he', Ev.fp] at h1
      simp only [Exec.fp, hf', Ev.fp] at h2
      exact h1.trans h2.symm
    subst this
    exact .inr (.inl (same_thread he' hf' (W.plain he').1 (W.plain hf').1))

/-- What an effect moves is not told of by the memory as an mbarrier's whose wait may return. -/
theorem Hyp.not_armed {es : Nat → List Eff} (hG : Good M Inp (D c) (σ = 0 ∧ b ≤ 1) es) {q : Nat} (hq : q < 1024) {y : Eff} {l : Loc} (hy : y ∈ es q) (hh : Held M y) (hl : l ∈ y.locs) {mb : Fp} : M l ≠ .armed mb := by
  intro hM
  cases y with
  | put fp v => have := (hG.plain q hq fp v hy).1 l hl; rw [hM] at this; exact this
  | tick fp op a x => obtain ⟨v, hv⟩ := hh; obtain ⟨b, hb⟩ := word_num hv l hl; rw [hM] at hb; cases hb
  | mbI fp m => have := hh l hl; rw [hM] at this; exact this
  | exp fp tx => have := hh l hl; rw [hM] at this; cases this
  | cpy s dst mb =>
    rcases List.mem_append.1 hl with hl | hl
    · have := hh.1 l hl; rw [hM] at this; exact this
    · have := hh.2.1 l hl; rw [hM] at this; cases this
  | pol fp => cases hl

omit H in
theorem disj_eq {fps : List Fp} (h : fps.Pairwise Disj) {fp fp' : Fp} (h1 : fp ∈ fps) (h2 : fp' ∈ fps) {l : Loc} (hl : l ∈ fp) (hl' : l ∈ fp') : fp = fp' := by
  induction h with
  | nil => cases h1
  | cons hd _ ih =>
    rcases List.mem_cons.1 h1 with h3 | h3 <;> rcases List.mem_cons.1 h2 with h4 | h4
    · rw [h3, h4]
    · subst h3; exact (hd _ h4 l hl hl').elim
    · subst h4; exact (hd _ h3 l hl' hl).elim
    · exact ih h3 h4

/-- **No two events of a phase quarrel.** -/
theorem Hyp.peace {es : Nat → List Eff} (hG : Good M Inp (D c) (σ = 0 ∧ b ≤ 1) es) {xs : Nat → Nat → List Eff} (hxs : ∀ q < 1024, H.Tells es q (xs q)) {l : Loc} (hB : IsB l) {q q' i i' : Nat} (hq : q < 1024) (hq' : q' < 1024) {e f : E}
    (hi : i < n (th H.ru.world.set c q)) (h1 : rnd (runs (th H.ru.world.set c q)) i = b) (h2 : cr (runs (th H.ru.world.set c q)) i = σ) (he : Of G e (th H.ru.world.set c q) i) (hel : G.In e l)
    (hi' : i' < n (th H.ru.world.set c q')) (h1' : rnd (runs (th H.ru.world.set c q')) i' = b) (h2' : cr (runs (th H.ru.world.set c q')) i' = σ) (hf : Of G f (th H.ru.world.set c q') i') (hfl : G.In f l) (hw : G.Writes e ∨ G.Writes f) : Peace G e f := by
  have W := H.ru.world
  -- a mover against any event
  have main : ∀ {q q' i i' : Nat} {e f : E}, q < 1024 → q' < 1024 → i < n (th H.ru.world.set c q) → rnd (runs (th H.ru.world.set c q)) i = b → cr (runs (th H.ru.world.set c q)) i = σ → i' < n (th H.ru.world.set c q') → rnd (runs (th H.ru.world.set c q')) i' = b → cr (runs (th H.ru.world.set c q')) i' = σ →
      Of G f (th H.ru.world.set c q') i' → G.In f l → G.In e l → ∀ y ∈ xs q i, Mover G (th H.ru.world.set c q) i e l y → Peace G e f := by
    intro q q' i i' e f hq hq' hi h1 h2 hi' h1' h2' hf hfl hel y hy hm
    have T := hxs q hq; have T' := hxs q' hq'
    obtain ⟨hye, hyh⟩ := T.mem i y hy
    obtain ⟨t0, i0, hwa⟩ := W.write_at hm.writes hel hB (by rintro ⟨_, _, h⟩; rcases hm.of with ⟨_, _, h'⟩ | ⟨_, _, _, _, h', _⟩ <;> rw [h] at h' <;> cases h')
    obtain ⟨rfl, rfl⟩ := hm.of.unique hwa.of.1
    have hinp := H.ru.inp hwa
    rcases T'.kind i' f l hi' h1' h2' hf hfl hB with ⟨hp, -⟩ | ⟨hk, hcc'⟩
    · exact (hinp.2 hp).elim
    rcases hk.sort with ⟨fp, v', hx0, hfe, -, hrd, -, -⟩ | ⟨fp, k', o, hpol, -, -, hl', -⟩ | ⟨ls, ld, mb, j, v', hcp, -, -, hl'⟩ | ⟨z, hz, hm'⟩
    · -- a load: nobody else may write there
      obtain ⟨hI, -, -, -, -, -, -, -, ⟨h | h, -⟩ | ⟨h, -⟩⟩ := H.writes hB hwa rfl h1 h2
      · exact (hrd.2.1 h).elim
      · exact (hrd.2.2.1 h).elim
      by_cases hqq : q = q'
      swap
      · refine (hrd.2.2.2 _ rfl (fun h => hqq ?_) h).elim
        have := congrArg (fun t : Thread k => t.2.val) h
        simpa only [th_val _ hq, th_val _ hq'] using this
      subst hqq
      by_cases hy' : ∃ a b c, y = .cpy a b c
      · obtain ⟨_, _, _, rfl⟩ := hy'
        obtain ⟨h6, h7, h8⟩ := H.ru.once hwa hm.unit
        exact (hrd.1.early (by omega) (by omega) h8).elim
      · obtain ⟨_, _, he'⟩ := hm.own fun a b c h => hy' ⟨a, b, c, h⟩
        rcases Nat.lt_trichotomy i i' with h9 | rfl | h9
        · exact .inr (.inr (.inl (W.cause_po he' hfe (.inl h9))))
        · rw [hx0] at hy; cases hy
        · exact .inr (.inr (.inr (.inl (W.cause_po hfe he' (.inl h9)))))
    · exact (H.not_armed hG hq hye hyh hm.locs ((T'.mem i' _ hpol).2 l hl')).elim
    · exact (hinp.1 (hG.src q' hq' _ _ _ (T'.mem i' _ hcp).1 l hl')).elim
    · obtain ⟨hze, -⟩ := T'.mem i' z hz
      by_cases hqq : q = q'
      swap
      · exact hm.peace_apart hm' (hG.fits.1 q hq q' hq' hqq y hye z hze)
      subst hqq
      rcases Nat.lt_trichotomy i i' with h9 | rfl | h9
      · exact hm.peace_after W h9 hm' (T.follow i i' h9 y hy z hz)
      · -- one record's effects are one, or stores of separate words
        obtain ⟨r0, hr0⟩ : ∃ r, (runs (th H.ru.world.set c q))[i]? = some r := by cases hwa <;> exact ⟨_, ‹_›⟩
        have same (h : z = y) : Peace G e f := by subst h; exact hm.peace_same W hm'
        rcases T.recs i r0 hi h1 h2 hr0 with hqu | ⟨a, ans, hd, ha | ⟨hx, -⟩⟩
        · exact ((W.quiet_at hr0 hqu hm.of hel).2.1 hm.writes).elim
        · exact (W.sync_at hr0 hd ha hm.of hel hB).elim
        · generalize xs q i = ys at hx hy hz
          cases hx with
          | st _ hdj =>
            obtain ⟨⟨fp, u⟩, g1, rfl⟩ := List.mem_map.1 hy
            obtain ⟨⟨fp', u'⟩, g2, rfl⟩ := List.mem_map.1 hz
            obtain rfl := disj_eq hdj (List.of_mem_zip g1).1 (List.of_mem_zip g2).1 hm.locs hm'.locs
            cases hm with | put he' _ => cases hm' with | put hf' _ => exact .inr (.inl (same_thread he' hf' (by simp) (by simp)))
          | ld | coll | pick | mapa => cases hy
          | _ => exact same ((List.mem_singleton.1 hz).trans (List.mem_singleton.1 hy).symm)
      · exact (hm'.peace_after W h9 hm (T.follow i' i h9 z hz y hy)).symm
  -- one of the two moves something
  have mover {q i : Nat} {e : E} (hq : q < 1024) (hi : i < n (th H.ru.world.set c q)) (h1 : rnd (runs (th H.ru.world.set c q)) i = b) (h2 : cr (runs (th H.ru.world.set c q)) i = σ) (he : Of G e (th H.ru.world.set c q) i) (hel : G.In e l) (hw : G.Writes e) :
      ∃ y ∈ xs q i, Mover G (th H.ru.world.set c q) i e l y := by
    rcases (hxs q hq).kind i e l hi h1 h2 he hel hB with ⟨-, h, -⟩ | ⟨hk, -⟩
    · exact (h hw).elim
    · rcases hk.sort with ⟨fp, v', -, hfe, -⟩ | ⟨fp, k', o, -, hfe, -, -, ho | ho⟩ | ⟨ls, ld, mb, j, v', -, -, hfe, -⟩ | h
      · exact (reads_only hfe hw).elim
      · rw [ho] at hfe; exact (reads_only hfe hw).elim
      · rw [ho] at hfe; exact (reads_only hfe hw).elim
      · exact (by simp [Exec.Writes, Exec.acc?, hfe, Op.writes] at hw)
      · exact h
  rcases hw with hw | hw
  · obtain ⟨y, hy, hm⟩ := mover hq hi h1 h2 he hel hw
    exact main hq hq' hi h1 h2 hi' h1' h2' hf hfl hel y hy hm
  · obtain ⟨y, hy, hm⟩ := mover hq' hi' h1' h2' hf hfl hw
    exact (main hq' hq hi' h1' h2' hi h1 h2 he hel hfl y hy hm).symm

/-- **Nor one of a phase with one before it.** -/
theorem Hyp.peace_past (hTd : Tidy k runs G n Inp D c b σ) {es : Nat → List Eff} (hG : Good M Inp (D c) (σ = 0 ∧ b ≤ 1) es) {xs : Nat → Nat → List Eff} (hxs : ∀ q < 1024, H.Tells es q (xs q)) {l : Loc} (hB : IsB l) {q i : Nat} (hq : q < 1024) {e f : E}
    (hi : i < n (th H.ru.world.set c q)) (h1 : rnd (runs (th H.ru.world.set c q)) i = b) (h2 : cr (runs (th H.ru.world.set c q)) i = σ) (he : Of G e (th H.ru.world.set c q) i) (hel : G.In e l)
    {t' : Thread k} {i' : Nat} (hi' : i' < n t') (hold : Old k runs c b σ t' i') (hf : Of G f t' i') (hfl : G.In f l) (hw : G.Writes e ∨ G.Writes f) : Peace G f e := by
  have W := H.ru.world
  have T := hxs q hq
  have hpast : Past runs G c b σ f := .inr ⟨t', i', hf, hold⟩
  have hfi : ¬G.IsInit f := by rintro ⟨_, _, h⟩; rcases hf with ⟨_, _, h'⟩ | ⟨_, _, _, _, h', _⟩ <;> rw [h] at h' <;> cases h'
  have hei : ¬G.IsInit e := by rintro ⟨_, _, h⟩; rcases he with ⟨_, _, h'⟩ | ⟨_, _, _, _, h', _⟩ <;> rw [h] at h' <;> cases h'
  have finp (hw : G.Writes f) : ¬Inp l ∧ ¬IsPar l := by obtain ⟨_, _, h⟩ := W.write_at hw hfl hB hfi; exact H.ru.inp h
  have einp (hw : G.Writes e) : ¬Inp l ∧ ¬IsPar l := by obtain ⟨_, _, h⟩ := W.write_at hw hel hB hei; exact H.ru.inp h
  -- a past event that only reads comes before a thread's own
  have reads (hw : G.Writes e) (hnw : ¬G.Writes f) {fp o} (hev : G.ev e = .own (th H.ru.world.set c q) (th H.ru.world.set c q, i) 0 (.acc ⟨fp, o⟩)) : G.Cause f e := by
    rcases hTd.own t' i' f l hf hi' hold hfl hB with ⟨h, -⟩ | ⟨k', fp', o', hfe, hk, hcc⟩ | h
    · rcases h with h | h
      · exact ((einp hw).2 h).elim
      · exact ((einp hw).1 h).elim
    · rcases hold with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact W.cause_bar hfe hev hk (Fin.ext h3) (by omega)
      · exact W.cause_clu hfe hev hk h3 hcc (by omega)
    · exact (hnw h).elim
  rcases T.kind i e l hi h1 h2 he hel hB with ⟨hp, hnw, -⟩ | ⟨hk, hcc⟩
  · exact ((finp (hw.resolve_left hnw)).2 hp).elim
  rcases hk.sort with ⟨fp, v', -, hfe, -, -, -, hps⟩ | ⟨fp, k', o, hpol, hfe, hk2, hl', ho⟩ | ⟨ls, ld, mb, j, v', hcp, -, hfe, hl'⟩ | ⟨y, hy, hm⟩
  · have hwf := hw.resolve_left (reads_only hfe)
    exact .inr (.inr (.inl ((hps f hpast hwf hfl).resolve_left hfi)))
  · have hwf : G.Writes f := hw.resolve_left (by rcases ho with ho | ho <;> rw [ho] at hfe <;> exact reads_only hfe)
    have hM := (T.mem i _ hpol).2 l hl'
    have hcell := H.mem l
    rw [hM] at hcell
    have hlat : Later runs G c b σ e := .mk hfe rfl h1.ge h2.ge
    obtain ⟨cnt, w0, a0, hlfp, hA⟩ := hcell
    obtain ⟨t1, i1, v1, tx, hae, hap, hal, -, hwa, h⟩ := hA.arr
    rcases h with ⟨-, h⟩ | ⟨s, j, v2, ij, hs, -, hsp, hcta, hws, -, -, h⟩
    · rcases h l hl' f hpast hwf hfl with h | rfl | rfl
      · exact (hfi h).elim
      · exact .inr (.inr (.inl (hA.later e hlat)))
      · exact .inr (.inr (.inl (hal e hlat)))
    · rcases h l hl' f hpast hwf hfl with h | rfl | rfl | rfl
      · exact (hfi h).elim
      · exact .inr (.inr (.inl (hA.later e hlat)))
      · exact .inr (.inr (.inl (hal e hlat)))
      · obtain ⟨-, -, g1, g2, -⟩ := sig_facts hs
        refine .inr (.inl (.inr ⟨g2, ?_, fun l => by rw [Exec.In, Exec.In, g1]; simp [Exec.fp, hfe, Ev.fp]⟩))
        rcases ho with ho | ho <;> rw [ho] at hfe <;> simp [Exec.obj, Exec.acc?, hfe, Op.obj, Cond.obj]
  · have hwf : G.Writes f := hw.resolve_left (by simp [Exec.Writes, Exec.acc?, hfe, Op.writes])
    exact ((finp hwf).1 (hG.src q hq _ _ _ (T.mem i _ hcp).1 l hl')).elim
  · obtain ⟨hye, hyh⟩ := T.mem i y hy
    by_cases hy' : ∃ a b c, y = .cpy a b c
    · obtain ⟨ls, ld, mb, rfl⟩ := hy'
      obtain ⟨t0, i0, hwa⟩ := W.write_at hm.writes hel hB hei
      obtain ⟨rfl, rfl⟩ := hm.of.unique hwa.of.1
      obtain ⟨h6, h7, h8⟩ := H.ru.once hwa hm.unit
      rcases hTd.fresh (by omega) (by omega) t' i' f l hf hi' hold hfl hB h8 with h | ⟨fp, cnt, hfe⟩
      · exact ((einp hm.writes).2 h).elim
      have hwf : G.Writes f := by simp [Exec.Writes, Exec.acc?, hfe, Op.writes]
      cases hm with
      | cp hj he' hl' =>
        have := hyh.1 l hl'
        have hcell := H.mem l
        have hcl : Clean G (Past runs G c b σ) (Later runs G c b σ) l := (H.mem.clean this).2
        have := (hcl f hpast hwf hfl).1
        simp [Exec.wv, hfe, Exec.acc?, Val.obj] at this
      | sg hj he' hl' =>
        rcases hold with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact .inr (.inr (.inl (Copy.init_signal hfe he' rfl (W.base_issue hfe hj (by decide) (Fin.ext h3) (by omega)))))
        · omega
    · obtain ⟨fp, o, hev⟩ := hm.own fun a b c h => hy' ⟨a, b, c, h⟩
      by_cases hwf : G.Writes f
      swap
      · exact .inr (.inr (.inl (reads hm.writes hwf hev)))
      have hlat : Later runs G c b σ e := .mk hev rfl h1.ge h2.ge
      have hcell := H.mem l
      have plain (hp : (M l).plain) : Peace G f e := by
        have hcl : Clean G (Past runs G c b σ) (Later runs G c b σ) l := (H.mem.clean hp).2
        exact .inr (.inr (.inl (((hcl f hpast hwf hfl).2.resolve_left hfi) e hlat)))
      cases hm with
      | put _ hl' => exact plain ((hG.plain q hq _ _ hye).1 l hl')
      | tick _ hl' => obtain ⟨v, hv⟩ := hyh; obtain ⟨b, hb⟩ := word_num hv l hl'; exact plain (by rw [hb]; trivial)
      | mbI _ hl' => exact plain (hyh l hl')
      | exp _ hl' =>
        have := hyh l hl'
        rw [this] at hcell
        obtain ⟨cnt, w0, hlfp, -, hB0, h⟩ := hcell
        rcases h l hl' f hpast hwf hfl with h | rfl
        · exact (hfi h).elim
        · exact .inr (.inr (.inl (hB0.later e hlat)))
      | cp | sg => exact (hy' ⟨_, _, _, rfl⟩).elim
end
end Lachesis.TopK
