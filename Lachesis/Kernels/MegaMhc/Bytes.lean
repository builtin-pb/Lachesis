import Kernels.MegaMhc.Loads
import Kernels.MegaMhc.Lanes
import Kernels.MegaMhc.ScaleWord

/-! # The words of a buffer that a leg stores and loads

`Ways.stored`: what a line stores is in the buffer, by bytes. `Ways.loaded`: what a line loads is, byte by byte, what the writes say that it reads from. Of a scratch word there is one write (`Ways.scratch_word`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

theorem FP.lt {o : Float.Arith} {xs : List Nat} {v : Nat} (h : FP o xs v) : v < 2 ^ 32 := by
  cases hr : Float.f32.round .rn false false (o.eval .rn (xs.map (Float.f32.ex false))) with
  | none => exact ((AluOp.gives_flt_none (sat := false) hr).1 h).1
  | some r => exact MegaMoeEightGpus.Near.flt_word hr h ▸ Float.f32_round_lt hr

/-- The `n`-th step at line `pc` is on the place `g`, `cnt` words of four bytes; the words stored are the terms past the first. -/
noncomputable def Log.on (P : Log) (st : Bool) (pc n : Nat) (g : Glo) (cnt : Nat) : Bool := match P.step pc n with
  | some it => it.on.isNone && (match it.place with | some (.gl st' m a) => (st' == st) && Nat.beq m (4 * cnt) && decide (a = g.term) | _ => false) && bif st then Nat.beq it.args.length (cnt + 1) else Nat.beq (lines pc).2.dsts.length cnt
  | none => false

theorem Log.on_item {P : Log} {st : Bool} {pc n cnt : Nat} {g : Glo} (h : P.on st pc n g cnt = true) :
    ∃ it ∈ P.items, it.on = none ∧ it.place = some (.gl st (4 * cnt) g.term) ∧ (bif st then it.args.length = cnt + 1 else (lines it.pc).2.dsts.length = cnt) ∧ (∀ k, P.at pc n k = told it.o k) ∧ ∀ i, P.arg pc n i = it.args.getD i (.lit 0) := by
  unfold on at h
  split at h
  · next it hs =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    replace h2 : it.place = some (.gl st (4 * cnt) g.term) := by
      split at h2
      · next hp =>
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq, decide_eq_true_eq] at h2
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2; exact hp
      · cases h2
    obtain ⟨h4, h5⟩ := P.step_mem hs
    refine ⟨it, h4, h1, h2, ?_, fun k => by unfold Log.at; rw [hs]; rfl, fun i => by unfold Log.arg; rw [hs]; rfl⟩
    cases st <;> simpa [h5] using h3
  · cases h

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X} {u v : Threads S} {j j' : Nat} {x y : Tag × Spot} {it : Item} {κ : Fin S.launches.length}

theorem glw_at {k : Job} (h : Setup k) {b : Buf} {o w q : Nat} (hq : q < w) {f : Loc → Loc} (hf : ∀ o, f (gl k b o) = hp k b o) : ((glw k b o w).map f)[q]? = some (hp k b (o + q)) := by
  simp [glw, hq, hf]

/-- **What a line stores is in the buffer.** -/
theorem stored (hL : X.Left v) (hy : W.tag v j = some y) (hne : y.1 ≠ .exit) {pc n cnt : Nat} {g : Glo} (hP : y.1.log.on true pc n g cnt = true) (hg : (true, 4 * cnt, g) ∈ y.1.heap) (hc : g.buf (W.who v) ≠ .counters) {i : Nat} (hi : i < cnt) :
    ∃ e it p, W.Use e v j y it p true ∧ ¬X.H.IsInit e ∧ (∃ V, X.H.wv e = .num V) ∧ ∀ q < 4, X.H.In e (hp ⟨S, v.1⟩ (g.buf (W.who v)) (g.off (W.who v) y.2 + 4 * i + q)) ∧
      X.H.Puts e (hp ⟨S, v.1⟩ (g.buf (W.who v)) (g.off (W.who v) y.2 + 4 * i + q)) ((y.1.log.arg pc n (1 + i)).eval (W.val v j) / 256 ^ q % 256) := by
  obtain ⟨it, hit, ho, hp', hlen, -, harg⟩ := Log.on_item hP
  replace hlen : it.args.length = cnt + 1 := hlen
  obtain ⟨hi1, I, hn, hh, -⟩ := W.did_item hL hy hne hit
  obtain ⟨w, r, h0, hr, ts, h1, h2, rfl⟩ := W.global hy hit hp' hi1 (hh.mono (Nat.le_succ _)) hg hc
  have hl : ts.length = cnt := by rw [h1] at hlen; simpa using hlen
  obtain rfl : w = 4 := by rw [hl] at h2; exact (Nat.eq_of_mul_eq_mul_right (by omega) h2).symm
  have hti : ts[i]? = some ts[i] := List.getElem?_eq_getElem (by omega)
  obtain ⟨e, he⟩ := Guide.own_ev (k := 0) (j := i) (z := .acc ⟨glw ⟨S, v.1⟩ (g.buf (W.who v)) (g.off (W.who v) y.2 + i * 4) 4, .write .weak (ts[i].eval (W.val v j) % 2 ^ (8 * 4))⟩) hh (by unfold ownAt; rw [hr]; simp [List.getElem?_zipIdx, hti])
  have fp_ : X.H.fp e = (glw ⟨S, v.1⟩ (g.buf (W.who v)) (g.off (W.who v) y.2 + i * 4) 4).map (sid S).byte := by rw [Exec.fp_own he]; rfl
  have hin : ∀ q < 4, (X.H.fp e)[q]? = some (hp ⟨S, v.1⟩ (g.buf (W.who v)) (g.off (W.who v) y.2 + 4 * i + q)) := fun q hq => by
    rw [fp_, Nat.mul_comm 4 i]; exact glw_at (X.setup v.1) hq fun o => byte_gl (k := ⟨S, v.1⟩) _ _ (X.setup v.1).mem
  have wv_ : X.H.wv e = .num (ts[i].eval (W.val v j) % 2 ^ (8 * 4)) := by simp [Exec.wv, he, Exec.acc?]
  refine ⟨e, it, _, ⟨hy, Who.at_of (W.fits v).w hy, hit, hp', .inl ⟨_, _, he⟩, by simp [Exec.Writes, Exec.acc?, he, Op.writes]⟩, (fun ⟨_, _, h⟩ => by rw [he] at h; cases h), ⟨_, wv_⟩, fun q hq => ⟨List.mem_of_getElem? (hin q hq), fun q' hq' => ?_⟩⟩
  have hlt : q' < 4 := by have := (List.getElem?_eq_some_iff.1 hq').1; rw [fp_] at this; simpa [glw] using this
  rw [hin q' hlt] at hq'
  obtain ⟨-, h3, -⟩ := hp_inj.1 (Option.some.inj hq')
  obtain rfl : q' = q := by omega
  rw [wv_]
  simp only [Val.part, Option.some.injEq]
  rw [harg, h1, Nat.add_comm 1 i, List.getD_cons_succ, List.getD_eq_getElem?_getD, hti, Option.getD_some]
  unfold bits
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hq
  generalize ts[i].eval _ = V
  interval_cases q' <;> omega

/-- **What a step leaves in the registers that it loads**: byte by byte what the writes say that it reads from. -/
theorem loads_of (hx : W.tag u j = some x) {i0 : Nat} (hi0 : i0 = W.base u j + it.o) (I : (W.st u i0).pc = it.pc) (hh : X.Here u (i0 + 1)) {b : Buf} {O : Nat} {ds : List Nat} {z : Nat → Val} {p : Nat → Nat} (hd : (lines it.pc).2.dsts = ds) (h8 : ds.length ≤ 8)
    (hr : (X.all u)[i0]? = some ⟨[(List.range ds.length).map fun i => .acc ⟨glw ⟨S, u.1⟩ b (O + i * 4) 4, .read .weak .ret (z i)⟩], []⟩) (h4 : ∀ i d, ds[i]? = some d → (W.st u (i0 + 1)).regs d = some ((z i).loaded 4 (p i))) {i : Nat} (hi : i < ds.length) {f : Nat → Nat}
    (H : ∀ e a, ∀ q < 4, X.From e u i0 → ¬X.H.Writes e → X.H.rf a (hp ⟨S, u.1⟩ b (O + 4 * i + q)) e → X.H.Puts a (hp ⟨S, u.1⟩ b (O + 4 * i + q)) (f q) ∧ ∃ n, X.H.wv a = .num n) {q : Nat} (hq : q < 4) :
    W.val u j (told it.o i) < 2 ^ 32 ∧ W.val u j (told it.o i) / 256 ^ q % 256 = f q := by
  obtain ⟨e, he⟩ := Guide.own_ev (k := 0) (j := i) (z := .acc ⟨glw ⟨S, u.1⟩ b (O + i * 4) 4, .read .weak .ret (z i)⟩) hh (by unfold ownAt; rw [hr]; simp [hi])
  have fp_ : X.H.fp e = (glw ⟨S, u.1⟩ b (O + i * 4) 4).map (sid S).byte := by rw [Exec.fp_own he]; rfl
  have hin : ∀ q < 4, (X.H.fp e)[q]? = some (hp ⟨S, u.1⟩ b (O + 4 * i + q)) := fun q hq => by
    rw [fp_, Nat.mul_comm 4 i]; exact glw_at (X.setup u.1) hq fun o => byte_gl (k := ⟨S, u.1⟩) _ _ (X.setup u.1).mem
  have rv_ : X.H.rv e = z i := by simp [Exec.rv, he, Op.rv?, Exec.acc?]
  have re : X.H.Reads e := by simp [Exec.Reads, Exec.acc?, he, Op.reads]
  have U : X.From e u i0 := .inl ⟨_, _, he⟩
  have nw : ¬X.H.Writes e := by simp [Exec.Writes, Exec.acc?, he, Op.writes]
  obtain ⟨m, hm⟩ := (X.ha.wf.rv_wf e re).number fun a l hrf => by
    have := (X.ha.wf.rf_wf _ _ _ hrf).2.2.2
    obtain ⟨q, h5⟩ := List.mem_iff_getElem?.1 this
    have hlt : q < 4 := by have := (List.getElem?_eq_some_iff.1 h5).1; rw [fp_] at this; simpa [glw] using this
    rw [hin q hlt] at h5; cases h5
    obtain ⟨n, hn⟩ := (H e a q hlt U nw hrf).2
    rw [hn]; rfl
  obtain ⟨a', hrf⟩ := X.ha.wf.rf_total e _ re (List.mem_of_getElem? (hin q hq))
  have G := (H e a' q hq U nw hrf).1.gets X.ha hrf ⟨m, hm⟩ (hp_bits X) q (hin q hq)
  rw [rv_] at hm G
  have hd' : ds[i]? = some ds[i] := List.getElem?_eq_getElem hi
  subst hi0
  rw [show W.val u j (told it.o i) = _ from W.val_told hx (o := it.o) (k := i) (d := ds[i]) (by omega) (by rw [I, hd]; exact hd') (h4 i _ hd'), hm]
  rw [hm] at G
  simp only [Val.part, Option.some.injEq] at G
  rw [← G]
  unfold bits
  simp only [Val.loaded]
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  interval_cases q <;> omega

/-- **What a line loads.** -/
theorem loaded (hL : X.Left u) (hx : W.tag u j = some x) (hne : x.1 ≠ .exit) {pc n cnt : Nat} {g : Glo} (hP : x.1.log.on false pc n g cnt = true) (h8 : cnt ≤ 8) (hg : (false, 4 * cnt, g) ∈ x.1.heap) (hc : g.buf (W.who u) ≠ .counters) {i : Nat} (hi : i < cnt) {f : Nat → Nat}
    (H : ∀ e a it, ∀ q < 4, W.Use e u j x it (.gl false (4 * cnt) g.term) false → X.H.rf a (hp ⟨S, u.1⟩ (g.buf (W.who u)) (g.off (W.who u) x.2 + 4 * i + q)) e → X.H.Puts a (hp ⟨S, u.1⟩ (g.buf (W.who u)) (g.off (W.who u) x.2 + 4 * i + q)) (f q) ∧ ∃ n, X.H.wv a = .num n) {q : Nat} (hq : q < 4) :
    W.val u j (x.1.log.at pc n i) < 2 ^ 32 ∧ W.val u j (x.1.log.at pc n i) / 256 ^ q % 256 = f q := by
  obtain ⟨it, hit, ho, hp', hlen, hat, -⟩ := Log.on_item hP
  replace hlen : (lines it.pc).2.dsts.length = cnt := hlen
  obtain ⟨hi1, I, hn, hh, -⟩ := W.did_item hL hx hne hit
  obtain ⟨w, r, h0, hr, ds, z, p, h2, h3, rfl, h4⟩ := W.global hx hit hp' hi1 (hh.mono (Nat.le_succ _)) hg hc
  rw [h3] at hlen
  obtain rfl : w = 4 := by rw [hlen] at h2; exact (Nat.eq_of_mul_eq_mul_right (by omega) h2).symm
  rw [hat]
  exact loads_of hx rfl I.pc hh h3 (by omega) hr h4 (by omega) (fun e a q hq F nw hrf => H e a it q hq ⟨hx, Who.at_of (W.fits u).w hx, hit, hp', F, by simp [nw]⟩ hrf) hq

/-- **A word that scratch memory has once** is loaded as it is stored. -/
theorem scratch_word (hL : X.Left v) (hy : W.tag v j' = some y) (hne : y.1 ≠ .exit) {pc n cnt : Nat} {g : Glo} (hP : y.1.log.on true pc n g cnt = true) (hg : (true, 4 * cnt, g) ∈ y.1.heap) (hb : g.buf (W.who v) = .scratch) {i : Nat} (hi : i < cnt)
    (hL' : X.Left u) (hx : W.tag u j = some x) (hne' : x.1 ≠ .exit) {pc' n' cnt' : Nat} {g' : Glo} (hP' : x.1.log.on false pc' n' g' cnt' = true) (h8 : cnt' ≤ 8) (hg' : (false, 4 * cnt', g') ∈ x.1.heap) (hb' : g'.buf (W.who u) = .scratch) {i' : Nat} (hi' : i' < cnt')
    (hκ : v.1 = u.1) (ho : g.off (W.who v) y.2 + 4 * i = g'.off (W.who u) x.2 + 4 * i') :
    W.val u j (x.1.log.at pc' n' i') = (y.1.log.arg pc n (1 + i)).eval (W.val v j') % 2 ^ 32 := by
  obtain ⟨e0, it0, p0, U0, i0, hV, h0⟩ := stored hL hy hne hP hg (by rw [hb]; nofun) hi
  have key := fun q (hq : q < 4) => loaded hL' hx hne' hP' h8 hg' (by rw [hb']; nofun) hi' (f := fun q => (y.1.log.arg pc n (1 + i)).eval (W.val v j') / 256 ^ q % 256) (fun e a it q hq U hrf => by
    obtain ⟨h1, h2⟩ := h0 q hq
    rw [hb, ho, hκ, ← hb'] at h1 h2
    obtain ⟨wa, -, la, -⟩ := X.ha.wf.rf_wf _ _ _ hrf
    rw [hb'] at hrf la h1
    obtain rfl := W.scratch_once wa (U0.writes.1 rfl) (W.scratch_source hrf).1 i0 la h1
    exact ⟨h2, hV⟩) hq
  refine bytes_ext (n := 4) (key 0 (by omega)).1 (Nat.mod_lt _ (by omega)) fun q hq => (key q hq).2.trans ?_
  interval_cases q <;> omega

theorem input_puts (W : Ways X) {b : Buf} {κ : Fin S.launches.length} (hb : b ∈ inputs) {a e : X.E} {o : Nat} (hrf : X.H.rf a (hp ⟨S, κ⟩ b o) e) : X.H.Puts a (hp ⟨S, κ⟩ b o) (Job.byteAt ⟨S, κ⟩ b o) ∧ ∃ n, X.H.wv a = .num n := by
  have h1 := W.input_byte hb hrf
  obtain ⟨z, hz⟩ := List.mem_iff_getElem?.1 (X.ha.wf.rf_wf _ _ _ hrf).2.2.1
  have h2 := h1 z hz
  refine ⟨h1, ?_⟩
  unfold Val.part at h2
  split at h2
  · exact ⟨_, by assumption⟩
  · cases h2

/-- **A word of an input** is loaded as the host gave it. -/
theorem input_word (hL : X.Left u) (hx : W.tag u j = some x) (hne : x.1 ≠ .exit) {pc n cnt : Nat} {g : Glo} (hP : x.1.log.on false pc n g cnt = true) (h8 : cnt ≤ 8) (hg : (false, 4 * cnt, g) ∈ x.1.heap) (hb : g.buf (W.who u) ∈ inputs) {i : Nat} (hi : i < cnt)
    {o : Nat} (ho : g.off (W.who u) x.2 = 4 * o) : W.val u j (x.1.log.at pc n i) = (Job.ℓ ⟨S, u.1⟩).word ((g.buf (W.who u)).addr (Job.ℓ ⟨S, u.1⟩) + 4 * (o + i)) := by
  have key := fun q (hq : q < 4) => loaded hL hx hne hP h8 hg (fun h => by rw [h] at hb; simp [inputs] at hb) hi (f := fun q => Job.byteAt ⟨S, u.1⟩ (g.buf (W.who u)) (4 * (o + i) + q)) (fun e a it q hq U hrf => by
    rw [show g.off (W.who u) x.2 + 4 * i + q = 4 * (o + i) + q by omega] at hrf ⊢
    exact W.input_puts hb hrf) hq
  exact Job.word_bytes ⟨S, u.1⟩ _ _ (key 0 (by omega)).1 fun q hq => (key q hq).2

/-- The step at line 3817 is the load of the lane's scale. -/
noncomputable def _root_.Lachesis.MegaMhc.Log.scales? (P : Log) : Bool := match P.step 3817 0 with
  | some it => it.on.isNone && decide (it.args = [scaleT]) && (match (lines 3817).2 with | .ld .weak .generic 4 [_] _ => true | _ => false)
  | none => false

/-- **A lane of Mix loads its scale.** -/
theorem scale_word (hL : X.Left u) (hx : W.tag u j = some x) (hne : x.1 ≠ .exit) (hP : x.1.log.scales? = true) :
    W.val u j (x.1.log.at 3817 0 0) = (Job.ℓ ⟨S, u.1⟩).word (Buf.scales.addr (Job.ℓ ⟨S, u.1⟩) + 4 * (if (W.who u).l < 4 then 0 else if (W.who u).l < 8 then 1 else 2)) := by
  unfold Log.scales? at hP
  split at hP <;> [skip; cases hP]
  next it hs =>
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hP
  obtain ⟨⟨h1, h2⟩, h3⟩ := hP
  obtain ⟨h4, h5⟩ := x.1.log.step_mem hs
  have hat : x.1.log.at 3817 0 0 = told it.o 0 := by unfold Log.at; rw [hs]; rfl
  obtain ⟨hi1, I, hn, hh, -⟩ := W.did_item hL hx hne h4
  have A := I.at_ (W.coded u) hn h1
  rw [h2, h5] at A
  split at h3 <;> [skip; cases h3]
  next d a hl =>
  have N := W.nums hx (Who.at_of (W.fits u).w hx)
  rw [hl, List.map_singleton, scaleT_eval (X.setup u.1) N, ← W.isL u] at A
  generalize hc : (if (W.who u).l < 4 then 0 else if (W.who u).l < 8 then 1 else 2) = c at A ⊢
  have hc3 : c < 3 := by rw [← hc]; split_ifs <;> omega
  obtain ⟨z, p, e1, e2⟩ := A.ld_generic (X.setup u.1) (List.nodup_singleton d) (b := .scales) (o := 4 * c) (by change _ ≤ 12; simp; omega) (by simp) ((X.setup u.1).multiple (by change 4 % 4 = 0; rfl) (by simp))
  rw [hat]
  have key := fun q (hq : q < 4) => loads_of (W := W) hx rfl I.pc hh (b := .scales) (O := 4 * c) (ds := [d]) (by rw [h5, hl]; rfl) (by simp) ((List.getElem?_eq_getElem hi1).trans (congrArg some e1)) e2 (i := 0) (by simp)
    (f := fun q => Job.byteAt ⟨S, u.1⟩ .scales (4 * c + q)) (fun e a q hq _ _ hrf => W.input_puts (by simp [inputs]) hrf) hq
  exact Job.word_bytes ⟨S, u.1⟩ _ _ (key 0 (by omega)).1 fun q hq => (key q hq).2

/-- **An output has what a line stores for it.** -/
theorem leaves (hL : X.Left v) (hy : W.tag v j = some y) (hne : y.1 ≠ .exit) {pc n cnt : Nat} {g : Glo} (hP : y.1.log.on true pc n g cnt = true) (hg : (true, 4 * cnt, g) ∈ y.1.heap) (hc : g.buf (W.who v) ≠ .counters) (ht : g.buf (W.who v) = .y → y.1.ticks = true) {i q : Nat} (hi : i < cnt) (hq : q < 4) :
    Leaves X.H v.1 (hp ⟨S, v.1⟩ (g.buf (W.who v)) (g.off (W.who v) y.2 + 4 * i + q)) ((y.1.log.arg pc n (1 + i)).eval (W.val v j) / 256 ^ q % 256) := by
  obtain ⟨e, it, p, U, ie, -, h⟩ := stored hL hy hne hP hg hc hi
  obtain ⟨h1, h2⟩ := U.last ht ie (h q hq).1 hc
  exact ⟨e, h1, h2, (h q hq).2⟩
theorem out_word (hL : X.Left v) (hy : W.tag v j = some y) (hne : y.1 ≠ .exit) {pc n cnt : Nat} {g : Glo} (hP : y.1.log.on true pc n g cnt = true) (hg : (true, 4 * cnt, g) ∈ y.1.heap) (hc : g.buf (W.who v) ≠ .counters) (ht : g.buf (W.who v) = .y → y.1.ticks = true) {i : Nat} (hi : i < cnt)
    {o : Nat} (ho : g.off (W.who v) y.2 + 4 * i = 4 * o) (hv : (y.1.log.arg pc n (1 + i)).eval (W.val v j) < 2 ^ 32) : Output X.H v.1 (g.buf (W.who v)) 4 o ((y.1.log.arg pc n (1 + i)).eval (W.val v j)) :=
  ⟨hv, fun q hq => by rw [← ho, bits_byte]; exact leaves hL hy hne hP hg hc ht hi hq⟩
theorem out_half (hL : X.Left v) (hy : W.tag v j = some y) (hne : y.1 ≠ .exit) {pc n cnt : Nat} {g : Glo} (hP : y.1.log.on true pc n g cnt = true) (hg : (true, 4 * cnt, g) ∈ y.1.heap) (hc : g.buf (W.who v) ≠ .counters) (ht : g.buf (W.who v) = .y → y.1.ticks = true) {i k : Nat} (hi : i < cnt) (hk : k < 2)
    {o : Nat} (ho : g.off (W.who v) y.2 + 4 * i + 2 * k = 2 * o) : Output X.H v.1 (g.buf (W.who v)) 2 o (bits ((y.1.log.arg pc n (1 + i)).eval (W.val v j)) (16 * k) 16) :=
  ⟨bits_half _ _, fun q hq => by rw [← ho, bits_byte, half_of hq, Nat.add_assoc]; exact leaves hL hy hne hP hg hc ht hi (by omega)⟩
end Ways
end Lachesis.MegaMhc
