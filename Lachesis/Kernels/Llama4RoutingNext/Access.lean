import Kernels.Llama4RoutingNext.World
import Proofs.Kit.Memory

/-! # The accesses of an admitted execution, and the rounds as causes -/

namespace Lachesis.Llama4RoutingNext
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E}
  {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {F' : Thread k → List Entry}

/-- What a thread's access of bytes is, by its entry `x`. -/
inductive Acc (k : KLaunch) (A : Thread k → Nat → List Nat) (ts : Thread k → List Tag) (t : Thread k) (i : Nat) : Fp → Op Empty .thread → Prop
  | quiet {fp v} (hne : fp ≠ []) (h : ∀ l ∈ fp, ∃ b, l = .byte parameter.name none b) : Acc k A ts t i fp (.read .weak .ret v)
  | free {x : Entry} {R D fp n} (hx : x ∈ trace k (active k) t (A t)) (hi : x.item = .free R D) (ht : (ts t)[i]? = some (.free x.label)) (h : R fp n) : Acc k A ts t i fp (.write .weak n)
  | ld {x : Entry} {w fps as} {j : Nat} {fp v a} (hx : x ∈ trace k (active k) t (A t)) (hi : x.item = .act (.ld w fps) as) (ht : (ts t)[i]? = some (.did x.label)) (hf : fps[j]? = some fp) (ha : as[j]? = some a) (hl : Loaded w v a) :
      Acc k A ts t i fp (.read .weak .ret v)
  | st {x : Entry} {fp n as} (hx : x ∈ trace k (active k) t (A t)) (hi : x.item = .act (.st fp n) as) (ht : (ts t)[i]? = some (.did x.label)) : Acc k A ts t i fp (.write .weak n)
  | atom {x : Entry} {fp n v a} (hx : x ∈ trace k (active k) t (A t)) (hi : x.item = .act (.atom fp n) [a]) (ht : (ts t)[i]? = some (.did x.label)) (hl : Loaded 4 v a) :
      Acc k A ts t i fp (.rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [n] 4) (some .ret) v)

/-- The load of the count of active tokens. -/
def Counts1 (k : KLaunch) (y : Ev Loc) : Prop := Arr.live.addr k ≠ 0 ∧ ∃ v, y = .acc ⟨word k .live 0, .nc v⟩

/-- An event that is no access of bytes: none of memory, or a step of a meeting or of a barrier. -/
inductive Sync : Ev Loc → Prop
  | none {y} (h : ∀ a, y ≠ .acc a) : Sync y
  | arrive {c w μ m v} : Sync (.acc ⟨[.meet c w μ m], .rmw .weak .rendezvousArrive none v⟩)
  | reached {c w μ m n v} : Sync (.acc ⟨[.meet c w μ m], .read .weak (.wait (.reached n)) v⟩)
  | come {c n w v} : Sync (.acc ⟨[.bar c 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, .none) 0 n w) .none v⟩)
  | past {c n v} : Sync (.acc ⟨[.bar c 0], .read (.strong .acquire .cta) (.wait (.past n)) v⟩)

/-- None of them is of nvlink, a tensor core's or of an allocation. -/
theorem Acc.plain {t : Thread k} {i : Nat} {fp : Fp} {o : Op Empty .thread} (h : Acc k A ts t i fp o) : (∀ v, o ≠ .nc v) ∧ ∀ e, G.ev e = .own t (t, i) 0 (.acc ⟨fp, o⟩) → G.tcgen05 e = false ∧ G.allocator e = false := by
  cases h <;> exact ⟨by simp, fun e he => by simp [Exec.allocator, Exec.tcgen05, he]⟩

/-- An arrival's record. -/
theorem arrival_at (h : Setup k d) (hr : ∀ t, ∃ s, Run (env k d t) (env k d t).start (runs t) s) (he : (k.prog d).Executes runs G) {c : Nat} {t : Thread k} {a : E} (ha : G.Arrives (.bar c 0) 0 128 1 t a) :
    ∃ i r x, (runs t)[i]? = some r ∧ r.isBar = true ∧ round runs G a = rnd (runs t) i ∧ G.ev a = .own t (t, i) 2 (.acc x) ∧ (∀ v, x.op ≠ .nc v) ∧ G.tcgen05 a = false ∧ G.allocator a = false := by
  obtain ⟨-, -, hl, hi⟩ := Exec.BarWord.arr_ev ha
  obtain ⟨r, k', v, hev⟩ := ha
  obtain ⟨t', i, m, p, ins, u0, w0, u, w, ht, -, hri, h2 | h3⟩ := bar_events h hr he hi hl
  · have := hev.symm.trans h2
    simp only [Event.own.injEq] at this
    obtain ⟨rfl, -, -, -⟩ := this
    exact ⟨i, _, _, hri, Phased.launch_bar _ _ _ _ _ _ _ _ _, by simp [round, h2], h2, by simp, by simp [Exec.tcgen05, h2], by simp [Exec.allocator, Exec.tcgen05, h2]⟩
  · have := hev.symm.trans h3; simp at this

/-- A barrier record's arrival and wait. -/
theorem barrier_at (h : Setup k d) (hr : ∀ t, ∃ s, Run (env k d t) (env k d t).start (runs t) s) (he : (k.prog d).Executes runs G) {t : Thread k} {j : Nat} {r : Rec} (hj : (runs t)[j]? = some r) (hb : r.isBar = true) :
    ∃ a b x y, G.Arrives (.bar t.1 0) 0 128 1 t a ∧ G.WaitsOn (.bar t.1 0) (G.rv a).phase t b ∧ round runs G a = rnd (runs t) j ∧ G.ev a = .own t (t, j) 2 (.acc x) ∧ G.ev b = .own t (t, j) 3 (.acc y) ∧
      (∀ v, x.op ≠ .nc v) ∧ (∀ v, y.op ≠ .nc v) ∧ G.tcgen05 a = false ∧ G.tcgen05 b = false ∧ G.allocator b = false := by
  obtain ⟨s, hs⟩ := hr t
  obtain ⟨s0, s1, hv⟩ := Warp.valid_at hs hj
  rcases step_shape h hv with ha | ⟨ins, u0, w0, u, w, rfl⟩
  · rw [ha.2.1] at hb; cases hb
  have e2 : ownAt runs t j 2 0 = some (.acc ⟨[.bar t.1 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 128 1) none u⟩) := by
    simp [ownAt, hj, barRec, weight_one h, cta_size h, Warp.env_bar]
  have e3 : ownAt runs t j 3 0 = some (.acc ⟨[.bar t.1 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩) := by
    simp [ownAt, hj, barRec, Warp.env_bar]
  obtain ⟨a, ha⟩ := he.own_event e2
  obtain ⟨b, hb'⟩ := he.own_event e3
  have hv : G.rv a = u := by simp [Exec.rv, Exec.acc?, ha, Op.rv?]
  exact ⟨a, b, _, _, ⟨_, _, _, ha⟩, ⟨_, _, _, by rw [hv]; exact hb'⟩, by simp [round, ha], ha, hb', by simp, by simp, by simp [Exec.tcgen05, ha], by simp [Exec.tcgen05, hb'], by simp [Exec.allocator, Exec.tcgen05, hb']⟩

namespace World
variable (W : World k d runs G A ts F') {t t' : Thread k} {i i' : Nat} {e e' : E} {l : Loc} {fp fp' : Fp} {o o' : Op Empty .thread} {tg : Tag} {r : Rec} {σ : Nat} {x y : Entry}
include W

/-- A record's tag and what it says. -/
theorem tells (h : (ts t)[i]? = some tg) : ∃ r, (runs t)[i]? = some r ∧ Says k (env k d t) (trace k (active k) t (A t)) (rnd (runs t) i) r (i + 1 = (runs t).length) tg := by
  obtain ⟨r, hr, hs⟩ := (W.path t).at (congrFun (Warp.env_bar t) 0) trace_counts h
  exact ⟨r, hr, by rwa [Nat.zero_add] at hs⟩

theorem tag (h : (runs t)[i]? = some r) : ∃ tg, (ts t)[i]? = some tg :=
  ⟨_, List.getElem?_eq_getElem (by rw [(W.path t).length]; exact (List.getElem?_eq_some_iff.1 h).1)⟩

/-- **Each event** is a thread's access of bytes, in stage 0 of its record, or a meeting's or a barrier's, or loads the count. -/
theorem every (hi : ¬G.IsInit e) : ∃ t i k' y, G.ev e = .own t (t, i) k' y ∧ ((k' = 0 ∧ ∃ fp o, y = .acc ⟨fp, o⟩ ∧ Acc k A ts t i fp o) ∨ Sync y ∨ Counts1 k y) := by
  obtain ⟨_, _, _, hn, -⟩ := id W.he
  rcases Prog.name_cases hn (no_units W.set W.isRuns.1) e with ⟨_, _, he⟩ | ⟨t, i, k', j, y, hname, hx, he⟩
  · exact absurd ⟨_, _, he⟩ hi
  refine ⟨t, i, k', y, he, ?_⟩
  obtain ⟨r, hri, hj⟩ := Option.bind_eq_some_iff.1 hx
  obtain ⟨tg, htg⟩ := W.tag hri
  obtain ⟨r', hr', hs⟩ := W.tells htg
  obtain rfl := Option.some.inj (hri.symm.trans hr')
  have one {xs : List (Ev Loc)} (ho : r.own = [xs]) : k' = 0 ∧ y ∈ xs := by
    rw [ho] at hj
    rcases k' with _ | k'
    · exact ⟨rfl, List.mem_of_getElem? hj⟩
    · simp at hj
  cases tg with
  | quiet =>
    obtain ⟨-, h | ⟨xs, h, hq⟩⟩ := hs
    · simp [h] at hj
    · obtain ⟨rfl, hy⟩ := one h
      have := hq y hy
      cases y with
      | acc a =>
        obtain ⟨fp, o⟩ := a
        unfold QuietEv at this
        split at this
        · rename_i heq; cases heq; exact .inl ⟨rfl, _, _, rfl, .quiet this.1 this.2⟩
        · rename_i heq; cases heq; exact .inr (.inr ⟨this.1, _, by rw [this.2]⟩)
        · rename_i heq; cases heq
        · rename_i heq; cases heq
        · exact this.elim
      | _ => exact .inr (.inl (.none (by simp)))
  | free σ =>
    obtain ⟨x, hx', R, D, rfl, hR, hph, -, xs, ho, hst⟩ := hs
    obtain ⟨rfl, hy⟩ := one ho
    obtain ⟨fp, n, rfl, hf⟩ := hst y hy
    exact .inl ⟨rfl, _, _, rfl, .free hx' hR htg hf⟩
  | failed σ => exact (W.fine t σ (List.mem_of_getElem? htg)).elim
  | did σ =>
    obtain ⟨x, hx', a, as, rfl, hR, hph, hd⟩ := hs
    cases hd with
    | @ld w fps cs hlen hc =>
      obtain ⟨rfl, hy⟩ := one rfl
      simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hj
      obtain ⟨⟨fp, v, a⟩, hz, rfl⟩ := hj
      obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hz
      exact .inl ⟨rfl, _, _, rfl, .ld hx' hR htg h1 (by rw [List.getElem?_map, h2]; rfl) (hc _ (List.mem_of_getElem? h2))⟩
    | st =>
      obtain ⟨rfl, hy⟩ := one rfl
      obtain rfl := List.mem_singleton.1 hy
      exact .inl ⟨rfl, _, _, rfl, .st hx' hR htg⟩
    | atom hv =>
      obtain ⟨rfl, hy⟩ := one rfl
      obtain rfl := List.mem_singleton.1 hy
      exact .inl ⟨rfl, _, _, rfl, .atom hx' hR htg hv⟩
    | shfl ho =>
      rcases k' with _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec] at hj <;> subst hj <;> first | (rw [Warp.env_meet]; first | exact .inr (.inl .arrive) | exact .inr (.inl .reached)) | (refine .inr (.inl (.none ?_)); simp; done)
    | elect =>
      rcases k' with _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec] at hj <;> subst hj <;> first | (rw [Warp.env_meet]; first | exact .inr (.inl .arrive) | exact .inr (.inl .reached)) | (refine .inr (.inl (.none ?_)); simp; done)
    | bar =>
      rcases k' with _ | _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [barRec] at hj <;> subst hj <;>
        first | (rw [Warp.env_meet]; first | exact .inr (.inl .arrive) | exact .inr (.inl .reached)) | (rw [Warp.env_bar]; first | exact .inr (.inl .come) | exact .inr (.inl .past)) | (refine .inr (.inl (.none ?_)); simp; done)

/-- **Each access of bytes** is one of these. -/
theorem access (hi : ¬G.IsInit e) (hm : G.IsMemOp e) (hl : G.In e l) (hc : ¬(Arr.live.addr k ≠ 0 ∧ l ∈ word k .live 0) ∨ G.Writes e) {p} (hp : l.ByteAt p) :
    ∃ t i fp o, G.ev e = .own t (t, i) 0 (.acc ⟨fp, o⟩) ∧ l ∈ fp ∧ Acc k A ts t i fp o := by
  obtain ⟨t, i, k', y, he, ⟨rfl, fp, o, rfl, ha⟩ | hy | ⟨h0, v, rfl⟩⟩ := W.every hi
  · exact ⟨t, i, fp, o, he, by simpa [Exec.In, Exec.fp, he, Ev.fp] using hl, ha⟩
  · cases hy with
    | none h => cases y <;> first | exact absurd rfl (h _) | simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he] at hm
    | _ => simp [Exec.In, Exec.fp, he, Ev.fp] at hl; subst hl; exact hp.elim
  · rcases hc with hc | hc
    · exact (hc ⟨h0, by simpa [Exec.In, Exec.fp, he, Ev.fp] using hl⟩).elim
    · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hc

theorem cta (t : Thread k) : G.cta t = t.1.val := by obtain ⟨_, _, _, _, _, hcta, -⟩ := id W.he; rw [hcta]; rfl

/-- **A thread's own accesses** are ordered as its records. -/
theorem cause_same (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, o⟩)) (he' : G.ev e' = .own t (t, i') 0 (.acc ⟨fp', o'⟩)) (h : i < i') (ho : ∀ v, o ≠ .nc v) (ho' : ∀ v, o' ≠ .nc v) : G.Cause e e' := by
  obtain ⟨_, _, _, _, hro, _⟩ := id W.he
  exact cause_of_po hro he he' (.inl h) ho ho'

/-- Past a barrier, every thread of the CTA has come to it. -/
theorem barrier_all (hc : t.1 = t'.1) {m : Nat} (hm : m < rnd (runs t') i') :
    ∃ a b x y j i0, G.Arrives (.bar t'.1 0) 0 128 1 t a ∧ G.WaitsOn (.bar t'.1 0) m t' b ∧ round runs G a = m ∧ G.ev a = .own t (t, i0) 2 (.acc x) ∧ G.ev b = .own t' (t', j) 3 (.acc y) ∧ j < i' ∧
      rnd (runs t) i0 = m ∧ (∃ r, (runs t)[i0]? = some r ∧ r.isBar = true) ∧ (∀ v, x.op ≠ .nc v) ∧ (∀ v, y.op ≠ .nc v) ∧ G.tcgen05 a = false ∧ G.tcgen05 b = false ∧ G.allocator b = false := by
  obtain ⟨j, hj, r, hrj, hb, hrd⟩ := Phased.bar_of_lt hm
  have bw := bar_word W.set W.isRuns.1 W.he t'.1
  obtain ⟨a', b, x', y, ha', hb', hra, -, heb, -, hy, -, k2, k3⟩ := barrier_at W.set W.isRuns.1 W.he hrj hb
  rw [bw.phase W.ha ha', hra, hrd] at hb'
  obtain ⟨a, ha, hia⟩ := bw.arrived W.ha hb' t (by rw [W.cta, hc])
  obtain ⟨i0, r0, x, hr0, hb0, hrnd, hea, hx, k1, -⟩ := arrival_at W.set W.isRuns.1 W.he ha
  exact ⟨a, b, x, y, j, i0, ha, hb', hia, hea, heb, hj, hrnd ▸ hia, ⟨r0, hr0, hb0⟩, hx, hy, k1, k2, k3⟩

/-- **An earlier round's accesses come before a later round's**, within a CTA. -/
theorem cause_round (he : G.ev e = .own t (t, i) 0 (.acc ⟨fp, o⟩)) (he' : G.ev e' = .own t' (t', i') 0 (.acc ⟨fp', o'⟩)) (hc : t.1 = t'.1) (h : rnd (runs t) i < rnd (runs t') i')
    (ho : Acc k A ts t i fp o) (ho' : Acc k A ts t' i' fp' o') : G.Cause e e' := by
  have bw := bar_word W.set W.isRuns.1 W.he t'.1
  obtain ⟨a, b, x, y, j, i0, ha, hb, hia, hea, heb, hj, hrd, ⟨r0, hr0, hb0⟩, hx, hy, k1, k2, k3⟩ := W.barrier_all hc h
  have hlt : i ≤ i0 := by
    by_contra hn
    have := Phased.rnd_lt hr0 hb0 (Nat.not_le.1 hn)
    omega
  refine bw.publish W.ha ha hb hia.le ?_ ?_ (Exec.proxy_own he (by simpa using (ho.plain (G := G)).1)) (Exec.proxy_own he' (by simpa using (ho'.plain (G := G)).1))
  · exact W.he.access_order (x := o) (y := x.op) he hea (by omega) (by rw [((ho.plain (G := G)).2 e he).1, k1]) ((ho.plain (G := G)).2 e he).2
  · exact W.he.access_order (x := y.op) (y := o') heb he' (.inl hj) (by rw [((ho'.plain (G := G)).2 e' he').1, k2]) k3

/-- A thread has done what its trace holds up to a barrier that its CTA has passed. -/
theorem done_by (hc : t.1 = t'.1) {m : Nat} (hm : m < rnd (runs t') i') (hx : x ∈ trace k (active k) t (A t)) {a as} (ha : x.item = .act a as) (hp : x.ph ≤ m) : ∃ i : Nat, (ts t)[i]? = some (Tag.did x.label) := by
  obtain ⟨a', b, x', y, j, i0, -, -, -, -, -, -, hrd, ⟨r0, hr0, hb0⟩, -⟩ := W.barrier_all hc hm
  obtain ⟨tg, htg⟩ := W.tag hr0
  obtain ⟨r, hr, hs⟩ := W.tells htg
  obtain rfl := Option.some.inj (hr0.symm.trans hr)
  cases tg with
  | quiet => rw [Quiet.noBar hs] at hb0; cases hb0
  | free σ => obtain ⟨_, _, _, _, _, _, _, hs⟩ := hs; rw [hs.noBar] at hb0; cases hb0
  | failed σ => exact (W.fine t σ (List.mem_of_getElem? htg)).elim
  | did σ =>
    obtain ⟨z, hz, a, as, rfl, hi, hph, hd⟩ := hs
    rw [hd.isBar (congrFun (Warp.env_bar t) 0)] at hb0
    rcases Nat.lt_trichotomy x.label z.label with h | h | h
    · obtain ⟨i, -, h⟩ := (W.path t).past trace_up htg rfl hx ha h; exact ⟨i, h⟩
    · exact ⟨i0, by rw [h]; exact htg⟩
    · have := (trace_counts.lt trace_up hz hx h).1
      rw [hi, Item.bars, beq_iff_eq.1 hb0] at this; omega

/-- An access's entry is in its record's round. -/
theorem round_of (hx : x ∈ trace k (active k) t (A t)) (h : (ts t)[i]? = some (.did x.label) ∨ (ts t)[i]? = some (.free x.label)) : rnd (runs t) i = x.ph := by
  rcases h with h | h
  · obtain ⟨r, -, y, hy, _, _, hl, _, hp, -⟩ := W.tells h
    rw [← trace_up.eq hy hx hl, hp]
  · obtain ⟨r, -, y, hy, _, _, hl, _, hp, -⟩ := W.tells h
    rw [← trace_up.eq hy hx hl, hp]

end World
end Lachesis.Llama4RoutingNext
