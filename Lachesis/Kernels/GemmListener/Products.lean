import Kernels.GemmListener.ProductsReads

/-! # The rules for Tensor Memory's instructions and for the request of a square -/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n pc m cl : Nat} {q : St} {b : Regs} {F : List Entry} {v j i mm : Nat} {le : Bool}

/-! ## Behind a wrong base -/

theorem Loose.fail (c w m : Nat) : Loose k c w m (.fail ⟨[], []⟩) := ⟨fun st hst y hy => by
  obtain rfl := List.mem_singleton.1 hst
  exact .inr (.inr (.inl (List.mem_singleton.1 hy))), nofun⟩

/-- A product writes cells only, wherever it goes. -/
theorem mma_loose (h : Setup k d) {kd : MmaKind} {dr ar br ir er : Src Reg} {o : Nat} {aT : Option Nat} {ms : List (Src Reg)} {sc : Option ((Src Reg × Nat) × (Src Reg × Nat))} {s z : State} {r : Rec} {c w m' : Nat}
    (ht : Took (env k d t) s (.mma kd dr o ar aT br ir ms sc er) r z) : Loose k c w m' r ∧ z = s.adv := by
  obtain ⟨told, pick, hr⟩ := ht
  obtain ⟨σ, hσ, hσ'⟩ := pair_sides (t := t) h
  simp only [Instr.step, hσ, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨x, -, -, -, f, -, us, hus, rfl, rfl⟩ := hr
  refine ⟨⟨fun st hst y hy => ?_, fun u hu a ha hw l hl => ?_⟩, rfl⟩
  · obtain rfl := List.mem_singleton.1 hst
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
    exact .inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))
  · obtain ⟨i, hi, hu⟩ := mapM_mem hus u hu
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hu
    obtain ⟨rs, -, σ', hσi, ds, hds, rfl⟩ := hu
    have hi : i < 2 := List.mem_range.1 hi
    have e : σ' = σ i := by obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
                            · exact (Option.some.inj hσi).symm
                            · exact (Option.some.inj hσi).symm
    subst e
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
      cases hw
    · split at ha
      · cases ha
      · obtain rfl := List.mem_singleton.1 ha
        obtain ⟨p, -, hp⟩ := mapM_mem hds l hl
        obtain ⟨l', h1, h2⟩ := Option.bind_eq_some_iff.1 hp
        obtain ⟨r, q, rfl⟩ := tmem_cell h1
        rw [(hσ' i hi).2] at h2
        exact ⟨_, _, _, (Option.some.inj h2).symm⟩

/-! ## The load of a row's sums -/

/-- What setting registers one after another leaves. -/
theorem sets : ∀ (ds ns : List Nat) (s : State), ∃ f, (ds.zip ns).foldl (fun t (x, n) => t.set x n) s = { s with regs := f } ∧ (∀ x ∉ ds, f x = s.regs x) ∧ (ds.length = ns.length → ds.Nodup → ∀ j x : Nat, ds[j]? = some x → f x = ns[j]?)
  | [], ns, s => ⟨s.regs, rfl, fun _ _ => rfl, fun _ _ j x hx => by simp at hx⟩
  | y :: ds, [], s => ⟨s.regs, rfl, fun _ _ => rfl, fun h => by simp at h⟩
  | y :: ds, n :: ns, s => by
    obtain ⟨f, h1, h2, h3⟩ := sets ds ns (s.set y n)
    refine ⟨f, by rw [List.zip_cons_cons, List.foldl_cons, h1]; rfl, fun x hx => ?_, fun hl hn j x hx => ?_⟩
    · rw [List.mem_cons, not_or] at hx
      rw [h2 x hx.2]; simp [TState.set, hx.1]
    · obtain ⟨hy, hn⟩ := List.nodup_cons.1 hn
      cases j with
      | zero => cases hx; rw [h2 _ hy]; simp [TState.set]
      | succ j => exact h3 (by simpa using hl) hn j x hx

theorem tcld_eq (h : Setup k d) {ds : List Reg} {y : Src Reg} {u : Nat} {s : State} (hy : s.val (env k d t) y = some u) (told : Told) (pick : Pick) :
    let A := tmemAt u 0 0; let i : Instr Reg := .tcLd .s32x32b false ds y 0 0; let ok := MeetOk s told.ins && ArgOk A told.ins
    Instr.step (env k d t) s told pick i = ((env k d t).tcCells .s32x32b false ds.length A 0).map fun ls =>
      ((⟨[.issue .tcLd] :: (if ok then met t.1 (wp t) s.meets s.pc A false told else [[.meet (.meet t.1 (wp t) full s.meets) ⟨s.pc, A⟩ told.ins], [.fail]]), [(ls.zip ((List.range ls.length).map (told.unit 0))).map fun (x, v) => ⟨[x], .read .weak (.feed .tmem) v⟩]⟩ : Rec),
        { (if ok then ((ds.zip ((List.range ls.length).map fun j => (told.unit 0 j).loaded 4 (pick.num j))).foldl (fun t (x, n) => t.set x n) s).adv else s.past (env k d t) i pick) with meets := s.meets + 1 }) := by
  intro A i ok
  have hz (ls : List Loc) : (ls.zipIdx.map fun (l, j) => (⟨[l], .read .weak (.feed .tmem) (told.unit 0 j)⟩ : Access Loc Nat .unit)) = (ls.zip ((List.range ls.length).map (told.unit 0))).map fun (x, v) => ⟨[x], .read .weak (.feed .tmem) v⟩ :=
    List.ext_getElem (by simp) (by intros; simp)
  have hp (xs : List Nat) : tcPack false xs = xs := by cases xs <;> rfl
  have hg : (guard (full.testBit (env k d t).lane) : Option Unit) = some () := ite_eq_left ((by decide : ∀ l : Fin 32, full.testBit l = true) _)
  simp only [i, Instr.step, hy, Option.bind_eq_bind, Option.bind_some, tcIssue, meetStep, Instr.mask, hp, hz, show s.val (env k d t) (.imm full) = some full from rfl, show full % 2 ^ 32 = full from rfl, hg]
  cases (env k d t).tcCells .s32x32b false ds.length A 0 with
  | none => rfl
  | some ls =>
    simp only [Option.bind_some, Option.map_some, syncEvs, meetEv, h.peers t]
    cases hok : ok <;> simp only [ok, A] at hok <;> simp only [hok] <;> rfl

theorem cells_eq (n A : Nat) : (env k d t).tcCells .s32x32b false n A 0 = (List.range n).mapM fun j => if tmemLane (tmemAt A (ln t) j) / 32 = t.2.val % wgThreads / 32 then (env k d t).locate (.sp .tmem) 1 (tmemAt A (ln t) j) else none := by
  unfold Env.tcCells
  simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, ← List.map_eq_flatMap, List.mapM_map]
  congr 1
  funext j
  simp only [Function.comp, show TcShape.s32x32b.off (env k d t).lane j = (ln t, j) from rfl, Nat.one_mul, Nat.add_zero]; rfl

/-- Behind the load, however it went: its registers hold numbers, which the thread takes for its sums. -/
theorem At.sums {s z : State} {ds : List Reg} {slip : Nat} (hs : At s pc m cl q b) (h1 : z.pc = pc + 1) (h2 : m + 1 = z.meets + slip) (h3 : z.clu = s.clu)
    (out : ∀ x ∉ ds, z.regs x = s.regs x) (into : ∀ x ∈ ds, (z.regs x).isSome) (hb : ∀ x e, b.lookup x = some e → x ∉ ds) :
    ∃ sums : Nat → Nat, (∀ j x, ds[j]? = some x → z.regs x = some (sums j)) ∧ At z (pc + 1) (m + 1) cl { q with sums, slip } (ds.zipIdx.map (fun p => (p.1, sums p.2)) ++ b) := by
  have hj (j x) (hx : ds[j]? = some x) : z.regs x = some ((z.regs (ds.getD j 0)).getD 0) := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (into x (List.mem_of_getElem? hx))
    rw [List.getD_eq_getElem?_getD, hx, Option.getD_some, hv]; rfl
  refine ⟨fun j => (z.regs (ds.getD j 0)).getD 0, hj, h1, h2, fun x v hx => ?_, h3.trans hs.clu⟩
  rw [List.lookup_append, Option.or_eq_some_iff] at hx
  rcases hx with hx | ⟨-, hx⟩
  · obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 hx
    obtain ⟨p, hp, e⟩ := List.mem_map.1 (e ▸ List.mem_append_right l1 (.head l2))
    cases e
    exact hj _ _ (by simpa using List.mem_zipIdx_iff_getElem?.1 hp)
  · rw [out x (hb x v hx)]; exact hs.kn hx

/-! ## The products of the text -/

/-- The words that a product writes are its elements, where it has them. -/
theorem words_fit {x : Mma} {arch : Nat} {f} (hf : x.arith arch = some f) {vs : List Val} {k i : Nat} (g : Nat → Nat) :
    ∀ p ∈ (x.outs f vs k i).zip ((x.outs f vs k i).zipIdx.map fun (e, j) => e.getD (g j) % 2 ^ 32), p.2 < 2 ^ 32 ∧ p.1.all (· == p.2) := by
  rintro ⟨e, w⟩ hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hp
  simp only [List.getElem?_zip_eq_some, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at hj
  obtain ⟨he, e', he', rfl⟩ := hj
  cases he.symm.trans he'
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  cases e with
  | none => rfl
  | some v => exact beq_iff_eq.2 (Nat.mod_eq_of_lt (Mma.word_of_out hf (List.mem_of_getElem? he))).symm

/-- The step of a product of the text, by its registers' numbers. -/
theorem mma_step (h : Setup k d) {s : State} {dr ar br ir er : Src Reg} {ms : List (Src Reg)} {st c g e : Nat} (hd : s.val (env k d t) dr = some (128 * c)) (ha : s.val (env k d t) ar = some (prodOf st g c (e != 0)).a) (hb : s.val (env k d t) br = some (prodOf st g c (e != 0)).b)
    (hi : s.val (env k d t) ir = some 270532624) (he : s.val (env k d t) er = some e) (hms : ms.mapM (s.val (env k d t)) = some (List.replicate 8 0)) (hs : st < 8) (hc : c < 4) (hg : g < 4) (told : Told) (pick : Pick) : let b (i : Nat) := bl k t.1 (lead (rk k t.1) + i)
    ∃ u0 u1, Instr.step (env k d t) s told pick (.mma .f8f6f4 dr 0 ar none br ir ms none er) = some (⟨[[.issue (.mma (128 * c) (256, 128)), .issue (.mma (128 * c) (256, 128))]], [u0, u1]⟩, s.adv) ∧
      MmaSum (b 0) 0 (b 0) (b 1) st c (e != 0) g u0 ∧ MmaSum (b 1) 1 (b 0) (b 1) st c (e != 0) g u1 := by
  intro b
  obtain ⟨σ, hσ, hσ'⟩ := pair_sides (t := t) h
  have hx : (env k d t).mmaOf s .f8f6f4 dr 0 ar none br ir ms none er = some (prodOf st g c (e != 0)) := by
    have t0 : tmemAt (128 * c) 0 0 = 128 * c := by unfold tmemAt; omega
    simp only [Env.mmaOf, hd, ha, hb, hi, he, hms, plain_eq, Option.bind_eq_bind, Option.bind_some, Option.pure_def, t0]
    rfl
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (prod_arith st g c (e != 0))
  have hf' : (prodOf st g c (e != 0)).arith (env k d t).arch = some f := by rw [show (env k d t).arch = Env.b300 from h.host.arch]; exact hf
  have hz {R : List (Fp × AsyncOperand)} (i : Nat) : (R.zipIdx.map fun ((fp, op), j) => (⟨fp, .read .weak (.feed op) (told.unit i j)⟩ : Access Loc Nat .unit)) = (R.zip ((List.range R.length).map (told.unit i))).map fun ((fp, op), v) => ⟨fp, .read .weak (.feed op) v⟩ :=
    List.ext_getElem (by simp) (by intros; simp)
  obtain ⟨A, B0, B1, r0, m0, p0⟩ := prod_reads h hσ' (i := 0) (by decide) hs hg hc (e != 0)
  obtain ⟨C, D0, D1, r1, m1, p1⟩ := prod_reads h hσ' (i := 1) (by decide) hs hg hc (e != 0)
  have hne (c a : Nat) : (accFp c a).isEmpty = false := List.isEmpty_eq_false_iff.2 (acc_ne _ _)
  let vs (R : List (Fp × AsyncOperand)) (i : Nat) := (List.range R.length).map (told.unit i)
  refine ⟨_, _, ?_, ⟨A, B0, B1, vs (readList A B0 B1 (b 0) c (e != 0)) 0, _, f, hf, rfl, ?_, ?_, words_fit hf fun i => pick.num (Nat.pair 0 i), m0, p0⟩, ⟨C, D0, D1, vs (readList C D0 D1 (b 1) c (e != 0)) 1, _, f, hf, rfl, ?_, ?_, words_fit hf fun i => pick.num (Nat.pair 1 i), m1, p1⟩⟩
  rotate_left
  · exact (List.length_map _).trans List.length_range
  · simp
  · exact (List.length_map _).trans List.length_range
  · simp
  simp only [Instr.step, hx, hσ, hf', Option.bind_eq_bind, Option.bind_some, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, show (guard ((prodOf st g c (e != 0)).ok 2 = true) : Option Unit) = some () from ite_eq_left (prod_ok st hs g hg c hc _), show List.range 2 = [0, 1] from rfl, List.mapM_cons, List.mapM_nil,
    show ([σ 0, σ 1] : List (Side Loc))[0]? = some (σ 0) from rfl, show ([σ 0, σ 1] : List (Side Loc))[1]? = some (σ 1) from rfl, r0, r1, prod_cells (hσ' 0 (by decide)).2 hc, prod_cells (hσ' 1 (by decide)).2 hc, hne, Bool.false_eq_true, ↓reduceIte, hz]
  rfl

/-! ## Signals to several blocks -/

/-- What a line makes for each of the blocks that a mask names. -/
theorem dests_eq {w : Win} {u : Nat} (hu : u < 16) {α : Type} {f : (Win × (Nat → Option Nat)) × Nat → Option α} {g : Nat × Nat → α}
    (hf : ∀ p : Nat × Nat, p.1 < 4 → u.testBit p.1 = true → f ((.cluster, fun n => (guard ((env k d t).locate w 1 n).isSome : Option Unit).bind fun _ => (env k d t).mapa n p.1), p.2) = some (g p)) :
    ((env k d t).dests w (some u)).zipIdx.mapM f = some (((List.range 4).filter u.testBit).zipIdx.map g) := by
  rw [show (env k d t).dests w (some u) = ((List.range 4).filter u.testBit).map fun r => (.cluster, fun n => (guard ((env k d t).locate w 1 n).isSome : Option Unit).bind fun _ => (env k d t).mapa n r) by
    rw [← (by decide +kernel : ∀ u < 16, (List.range (u.log2 + 1)).filter u.testBit = (List.range 4).filter u.testBit) u hu]; rfl, List.zipIdx_map, List.mapM_map]
  exact mapM_all fun p hp => have h := List.mem_filter.1 (List.fst_mem_of_mem_zipIdx hp); hf p (List.mem_range.1 h.1) h.2

/-- A mask that names one of the four blocks names one that is there. -/
theorem dests_ne {w : Win} {u : Nat} (hu : u < 16) (hne : (List.range 4).filter u.testBit ≠ []) : (env k d t).dests w (some u) ≠ [] := by
  rw [← (by decide +kernel : ∀ u < 16, (List.range (u.log2 + 1)).filter u.testBit = (List.range 4).filter u.testBit) u hu] at hne
  exact fun e => hne (List.map_eq_nil_iff.1 e)

/-- The address in such a block of what an address of the thread's own block names. -/
theorem dest_eq (h : Setup k d) {w : Win} {r o : Nat} (hw : ((env k d t).locate w 1 (adr (rk k t.1) o)).isSome) (hr : r < 4) (ho : o < smBytes) : ((guard ((env k d t).locate w 1 (adr (rk k t.1) o)).isSome : Option Unit).bind fun _ => (env k d t).mapa (adr (rk k t.1) o) r) = some (adr r o) := by
  rw [hw, show (guard (true = true) : Option Unit) = some () from rfl, Option.bind_some, h.mapaAdr t (h.rk_lt t.1) ho hr]

theorem eightB (h : Setup k d) {r o : Nat} (hr : r < 4) (ho : o + 8 ≤ smBytes) (ha : o % 8 = 0) : (env k d t).mbar .cluster (adr r o) = some (mb (bl k t.1 r) o) := by
  rw [mb, by_]; exact h.bytesAll t hr ho (by decide) ha (by decide)

/-- A line for one entry that is no meeting: where its step is always one that the entry has, telling the thread nothing. -/
theorem Go.entry (h : Setup k d) {x : Instr Reg} {e : Act} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, x)) (hi : i = pc) (hm : mm = m) (hl : le = true → q.fl = true) (he : e.isMeet = false ∧ ∀ s v, e ≠ .answer s v)
    (can : ∀ s, At s pc m cl q b → Can (env k d t) s x) (did : ∀ s r z, At s pc m cl q b → Took (env k d t) s x r z → Did k d t.1 (wp t) (ln t) i s.meets e q r s.meets q ∧ z = s.adv)
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, e, le⟩ :: F) :=
  .step h hp hc can fun s r z hs ht => by
    obtain ⟨hd, rfl⟩ := did s r z hs ht
    exact .inl ⟨_, q, _, _, _, _, F, .did (hm.trans hs.mt) hl hd (fun _ hx => by rw [he.1] at hx; cases hx) (fun s v hx => absurd hx (he.2 s v)) (fun i n hx => by simp only at hx; rw [hx] at he; cases he.1), hs.next, cont⟩

/-- A load of 32 columns of the lane's row. Behind a wrong base the line may have no step. -/
theorem Go.tcld (h : Setup k d) {ds : List Reg} {A u : Nat} {y : Src Reg} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .tcLd .s32x32b false ds y 0 0)) (hi : i = pc) (hm : mm = m) (hV : 0 < v) (hd : ds.length = 32 ∧ ds.Nodup)
    (ha : opd (win t) b y = some u) (hu : u = (q.ptr + A) % 2 ^ 32) (hw : 4 ≤ wp t) (hA : ∃ c, A = (wp t - 4) * 2 ^ 21 + c ∧ c + 32 ≤ 512) (hb : ∀ x e, b.lookup x = some e → x ∉ ds)
    (cont : ∀ q' : St, q' = { q with sums := q'.sums, slip := q'.slip } → Go k d t a n (pc + 1) (m + 1) cl q' (ds.zipIdx.map (fun p => (p.1, q'.sums p.2)) ++ b) F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .tcld A, false⟩ :: F) := by
  subst hi hm
  obtain ⟨hl, hn⟩ := hd
  have ht := h.tid t
  have hlt : ln t < 32 := Nat.mod_lt _ (by decide)
  have ew : wp t = t.2.val / 32 := rfl
  have key (s : State) (hs : At s i mm cl q b) := tcld_eq h (ds := ds) (hs.opd h ha)
  have right (h0 : q.ptr = 0) : tmemAt u 0 0 = A ∧ (env k d t).tcCells .s32x32b false ds.length A 0 = some (ldCells t.1 (ln t) A) := by
    obtain ⟨c, hA, hc⟩ := hA
    refine ⟨by unfold tmemAt; omega, ?_⟩
    rw [hl, cells_eq, ldCells]
    refine mapM_all fun j hj => ?_
    rw [List.mem_range] at hj
    rw [ite_eq_left (by unfold tmemLane tmemAt; change _ = t.2.val % 128 / 32; omega), tmem_at (by omega) (by omega)]
  have done {s z : State} {r : Rec} {slip : Nat} (hs : At s i mm cl q b) (h1 : z.pc = i + 1) (h2 : mm + 1 = z.meets + slip) (h3 : z.clu = s.clu)
      (out : ∀ x ∉ ds, z.regs x = s.regs x) (into : ∀ x ∈ ds, (z.regs x).isSome)
      (hd : ∀ sums : Nat → Nat, (∀ j x, ds[j]? = some x → z.regs x = some (sums j)) → Did k d t.1 (wp t) (ln t) i s.meets (.tcld A) q r z.meets { q with sums, slip }) :
      ∃ tg q' F', Step k d t a s.meets q (⟨v, j, i, mm, .tcld A, false⟩ :: F) r tg z.meets q' F' ∧ Sim k d t a n z q' F' := by
    obtain ⟨sums, h4, hz⟩ := hs.sums h1 h2 h3 out into hb
    exact ⟨_, _, _, .did hs.mt nofun (hd sums h4) (fun e => absurd e (by simp only; omega)) nofun nofun, cont { q with sums, slip } rfl z hz⟩
  intro s hs
  have line := hs.fetch (t := t) h hp hc
  have hslip := hs.mt
  have can (h0 : q.ptr = 0) : ∃ r z, Valid (env k d t) s r z := by
    have := key s hs .all .all
    simp only [(right h0).1, (right h0).2, Option.map_some] at this
    exact Can.valid line rfl ⟨_, _, _, _, this⟩
  refine .inr (.inr ⟨?_, fun r z hv => .inl ?_⟩)
  · by_cases h0 : q.ptr = 0
    · exact .inl (can h0)
    · exact .inr (.inl h0)
  rcases hv with hv | hf
  · obtain ⟨told, pick, hr⟩ := took line rfl hv
    rw [key s hs, Option.map_eq_some_iff] at hr
    obtain ⟨ls, hls, hr⟩ := hr
    have len : ls.length = 32 := by rw [cells_eq] at hls; simpa [hl] using (Front.mapM_getElem? hls).1
    obtain ⟨f, hf, out, into⟩ := sets ds ((List.range ls.length).map fun j => (told.unit 0 j).loaded 4 (pick.num j)) s
    have into := into (by simp [hl, len]) hn
    rw [hf] at hr
    have some_of (x) (hx : x ∈ ds) : (f x).isSome := by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [into j _ (List.getElem?_eq_getElem hj)]; simp; omega
    have reads (y : List (Access Loc Nat .unit)) (hy : y ∈ [(ls.zip ((List.range ls.length).map (told.unit 0))).map fun (x, v) => (⟨[x], .read .weak (.feed .tmem) v⟩ : Access Loc Nat .unit)]) : ∀ x ∈ y, x.op.writes = true → ∀ l ∈ x.fp, ∃ c' p q, l = Loc.cell c' p q := by
      obtain rfl := List.mem_singleton.1 hy
      intro x hx hw
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      cases hw
    cases hok : MeetOk s told.ins && ArgOk (tmemAt u 0 0) told.ins with
    | true =>
      simp only [hok, ↓reduceIte, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine done (slip := q.slip) hs (congrArg (· + 1) hs.pc) (by simp only; omega) rfl out some_of fun sums h4 => ?_
      by_cases h0 : q.ptr = 0
      · rw [(right h0).1, (right h0).2] at hls
        cases hls
        rw [(right h0).1, hs.pc]
        refine .tcld h0 (by simp [len]) fun j x hx => ?_
        rw [List.getElem?_map, Option.map_eq_some_iff] at hx
        obtain ⟨j', hj, hx⟩ := hx
        obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
        rw [List.length_range, len] at hj'
        have h5 := h4 j ds[j] (List.getElem?_eq_getElem (by omega))
        rw [show ({ ({ s with regs := f } : State).adv with meets := s.meets + 1 } : State).regs = f from rfl, into j ds[j] (List.getElem?_eq_getElem (by omega)), List.getElem?_map, hj, Option.map_some, hx] at h5
        exact (Option.some.inj (Option.some.inj h5 ▸ rfl)).symm
      · refine .loose h0 (.inr (.inl ⟨_, rfl⟩)) ⟨fun st hst y hy => ?_, reads⟩ (.inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩) rfl
        simp only [met, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        · exact .inr (.inr (.inr (.inl hy)))
        · rcases hy with rfl | rfl
          · exact .inr (.inl ⟨_, _, rfl⟩)
          · exact .inl ⟨_, rfl, fun l hl => .inl (List.mem_singleton.1 hl)⟩
        · subst hy; exact .inl ⟨_, rfl, fun l hl => .inl (List.mem_singleton.1 hl)⟩
    | false =>
      simp only [hok, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine done (slip := q.slip) hs (congrArg (· + 1) hs.pc) (by simp only; omega) rfl (fun x hx => ite_eq_right hx) (fun x hx => by change (if x ∈ ds then _ else _ : Option Nat).isSome; rw [ite_eq_left hx]; rfl) fun sums h4 => ?_
      by_cases h0 : q.ptr = 0
      · rw [(right h0).1, (right h0).2] at hls
        cases hls
        rw [(right h0).1] at hok ⊢
        rw [hs.pc]
        refine .badLd h0 ?_ (by simp [len]) rfl
        rcases Bool.and_eq_false_iff.1 hok with e | e
        · obtain ⟨j, o, h5, h6⟩ := not_all e
          exact ⟨j, o, h5, .inl (by simpa [hs.pc] using h6)⟩
        · obtain ⟨j, o, h5, h6⟩ := not_all e
          exact ⟨j, o, h5, .inr (by simpa using h6)⟩
      · refine .loose h0 (.inr (.inl ⟨_, rfl⟩)) ⟨fun st hst y hy => ?_, reads⟩ (.inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩) rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.1 hy
        · exact .inr (.inr (.inr (.inl rfl)))
        · exact .inr (.inl ⟨_, _, rfl⟩)
        · exact .inr (.inr (.inl rfl))
  · have h0 : q.ptr ≠ 0 := fun h0 => hf.noStep.2 _ _ (can h0).choose_spec.choose_spec
    obtain ⟨rfl, hu, hr⟩ := hf.of_set line fun x hx => by
      obtain rfl := List.mem_singleton.1 (show x ∈ [y] from hx)
      rw [hs.opd h ha]; rfl
    refine done (slip := q.slip + 1) hs (by rw [hu]; exact congrArg (· + 1) hs.pc) (by rw [hu]; simp only; omega) (by rw [hu]) (fun x hx => by have : if x ∈ ds then _ else _ := hr x; rwa [ite_eq_right hx] at this) (fun x hx => by have : if x ∈ ds then _ else _ := hr x; rwa [ite_eq_left hx] at this) fun sums _ => ?_
    exact .loose h0 (.inr (.inl ⟨_, rfl⟩)) (.fail _ _ _) (.inr ⟨rfl, .inr ⟨by rw [hu], rfl⟩⟩) rfl

/-- A product of 32 of a stage's 128 numbers, for both blocks of the pair. -/
theorem Go.mma (h : Setup k d) {s c g e g' : Nat} {acc : Bool} {dr ar br ir er : Src Reg} {m0 m1 m2 m3 m4 m5 m6 m7 : Src Reg} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .mma .f8f6f4 dr 0 ar none br ir [m0, m1, m2, m3, m4, m5, m6, m7] none er)) (hi : i = pc) (hm : mm = m) (hl : le = true → q.fl = true)
    (hd : opd (win t) b dr = some ((q.ptr + 128 * c) % 2 ^ 32)) (ha : opd (win t) b ar = some (prodOf s g c acc).a) (hb : opd (win t) b br = some (prodOf s g c acc).b) (hr : opd (win t) b ir = some 270532624) (he : opd (win t) b er = some e) (hacc : acc = decide (e ≠ 0))
    (hms : ∀ x ∈ [m0, m1, m2, m3, m4, m5, m6, m7], opd (win t) b x = some 0) (hs : s < 8) (hc' : c < 4) (hg : g < 4) (eg : g' = g)
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .mma s c acc g', le⟩ :: F) := by
  subst hacc eg
  have e1 : decide (e ≠ 0) = (e != 0) := by by_cases h : e = 0 <;> simp [h]
  rw [e1] at *
  by_cases h0 : q.ptr = 0
  · have hd : opd (win t) b dr = some (128 * c) := by rw [hd, h0]; congr 1; omega
    have key (x : State) (hx : At x pc m cl q b) := mma_step h (hx.opd h hd) (hx.opd h ha) (hx.opd h hb) (hx.opd h hr) (hx.opd h he) (mapM_all (g := fun _ => 0) fun y hy => hx.opd h (hms y hy)) hs hc' hg
    refine .entry h hp hc hi hm hl ⟨rfl, nofun⟩ (fun x hx => let ⟨_, _, e, _⟩ := key x hx .all .all; ⟨_, _, _, _, e⟩) (fun x r z hx ⟨told, pick, hr⟩ => ?_) cont
    obtain ⟨u0, u1, e, h1, h2⟩ := key x hx told pick
    cases e.symm.trans hr
    exact ⟨.mma h0 h1 h2, rfl⟩
  · have loose {x : State} (hx : At x pc m cl q b) {r : Rec} (hr : Loose k t.1 (wp t) x.meets r) : Step k d t a x.meets q (⟨v, j, i, mm, .mma s c (e != 0) g', le⟩ :: F) r (some ⟨v, j, i, mm, .mma s c (e != 0) g', le⟩) x.meets q F :=
      .did (hm.trans hx.mt) hl (.loose h0 (.inr (.inr ⟨_, _, _, _, rfl⟩)) hr (.inl ⟨rfl, rfl, rfl⟩) rfl) nofun nofun nofun
    refine .frail h hp hc (.inl h0) (fun x hx => ?_) rfl (fun x r z hx ht => ?_) fun x hx _ => ⟨_, q, m, F, loose hx (.fail _ _ _), hx.mt, cont⟩
    · simp only [Instr.srcs, Option.toList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hms
      aesop
    · obtain ⟨h1, rfl⟩ := mma_loose h ht
      exact .inl ⟨_, q, _, _, _, _, F, loose hx h1, hx.next, cont⟩

/-- A commit's signals to the barrier at `o` in the blocks that the mask names. -/
theorem Go.commit (h : Setup k d) {ds : List Nat} {o o' u : Nat} {y cm : Src Reg} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .commit y (some cm))) (hi : i = pc) (hm : mm = m) (hl : le = true → q.fl = true)
    (ha : opd (win t) b y = some (adr (rk k t.1) o)) (hb : opd (win t) b cm = some u) (hu : u < 16) (hds : ds = (List.range 4).filter u.testBit) (hne : ds ≠ []) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0) (eo : o' = o)
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .commit o' ds, le⟩ :: F) := by
  subst hds eo
  have key (s : State) (hs : At s pc m cl q b) (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick (.commit y (some cm)) =
      some (⟨[((List.range 4).filter u.testBit).map fun _ => .issue .commit], ((List.range 4).filter u.testBit).zipIdx.map fun (r, i) => [.signal (mb (bl k t.1 r) o') (.mb 1 0) (told.unit i 0)]⟩, s.adv) := by
    simp only [Instr.step, hs.opd h ha, hs.opd h hb, Option.mapM_some, Option.map_eq_map, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rw [show (guard ((env k d t).dests .cluster (some u) ≠ []) : Option Unit) = some () from ite_eq_left (dests_ne hu hne), Option.bind_some, dests_eq (g := fun p => [Access.signal (mb (bl k t.1 p.1) o') (.mb 1 0) (told.unit p.2 0)]) hu fun p hr _ => ?_, Option.bind_some, List.map_map]
    · simp [Function.comp_def]
    · simp only
      rw [dest_eq h (by rw [h.all t (h.rk_lt t.1) (by omega) (Nat.mod_one _) (Nat.mod_one _)]; rfl) hr (by omega), Option.bind_some, eightB h hr ho.1 ho.2, Option.bind_some]
  refine .entry h hp hc hi hm hl ⟨rfl, nofun⟩ (fun s hs => ⟨_, _, _, _, key s hs .all .all⟩) (fun s r z hs ⟨told, pick, hr⟩ => ?_) cont
  cases (key s hs told pick).symm.trans hr
  exact ⟨.commit (u := fun i => told.unit i 0), rfl⟩

/-- The step of a request to all blocks, for any environment: the kernel would unfold the thread's own. -/
theorem ask_eq {env : Env Reg Loc} {s : State} {y z : Src Reg} {A B e : Nat} (ha : s.val env y = some A) (hb : s.val env z = some B) (he : env.everyCta = e) (told : Told) (pick : Pick) : Instr.step env s told pick (.tryCancel y z true) =
    ((env.dests (.sp .shared) (some e)).zipIdx.mapM fun (p : (Win × (Nat → Option Nat)) × Nat) => (p.1.2 A).bind fun x => (env.bytes p.1.1 16 16 x).bind fun l => (p.1.2 B).bind fun x => (env.mbar p.1.1 x).bind fun m =>
      some [(⟨l, .write .weak (pick.num 0)⟩ : Access Loc Nat .unit), .signal m (.mb 0 (-16)) (told.unit p.2 0)]).bind fun us => some (⟨[us.map fun _ => .issue (.tryCancel (pick.num 0))], us⟩, s.adv) := by
  subst he
  simp only [Instr.step, ha, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ↓reduceIte]

/-- The request for a square: its answer goes to all four blocks. -/
theorem Go.ask (h : Setup k d) {s : Nat} {y z : Src Reg} (hp : Nat.blt pc 1952 = true) (hc : text.line pc = (none, .tryCancel y z true)) (hi : i = pc) (hm : mm = m) (hl : le = true → q.fl = true)
    (ha : opd (win t) b y = some (adr (rk k t.1) (respAt s))) (hb : opd (win t) b z = some (adr (rk k t.1) (ansAt s))) (hs : s < 2)
    (cont : Go k d t a n (pc + 1) m cl q b F) : Go k d t a (n + 1) pc m cl q b (⟨v, j, i, mm, .ask s, le⟩ :: F) := by
  have hb' : smBytes = 230400 := rfl
  have e1 : respAt s = 352 + 16 * s := rfl
  have e2 : ansAt s = 208 + 8 * s := rfl
  have key (s' : State) (hz : At s' pc m cl q b) (told : Told) (pick : Pick) : Instr.step (env k d t) s' told pick (.tryCancel y z true) =
      some (⟨[(List.range 4).map fun _ => .issue (.tryCancel (pick.num 0))], (List.range 4).map fun r => [⟨by_ (bl k t.1 r) (respAt s) 16, .write .weak (pick.num 0)⟩, .signal (mb (bl k t.1 r) (ansAt s)) (.mb 0 (-16)) (told.unit r 0)]⟩, s'.adv) := by
    rw [ask_eq (hz.opd h ha) (hz.opd h hb) (h.everyCta t), dests_eq (g := fun p => [⟨by_ (bl k t.1 p.1) (respAt s) 16, .write .weak (pick.num 0)⟩, .signal (mb (bl k t.1 p.1) (ansAt s)) (.mb 0 (-16)) (told.unit p.2 0)]) (show 15 < 16 by decide) fun p hr _ => ?_, Option.bind_some]
    · rw [show (List.range 4).filter (Nat.testBit 15) = [0, 1, 2, 3] by decide, show List.range 4 = [0, 1, 2, 3] from rfl]
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, Nat.zero_add, Nat.reduceAdd]
    · have hw : (env k d t).bytes .cluster 16 16 (adr p.1 (respAt s)) = some (by_ (bl k t.1 p.1) (respAt s) 16) := by rw [by_]; exact h.bytesAll t hr (by omega) (by decide) (by omega) (by decide)
      have own (o : Nat) (ho : o < smBytes) : ((env k d t).locate (.sp .shared) 1 (adr (rk k t.1) o)).isSome := by rw [h.own t ho (Nat.mod_one _) (Nat.mod_one _)]; rfl
      simp only
      rw [dest_eq h (own _ (by omega)) hr (by omega), Option.bind_some, hw, Option.bind_some, dest_eq h (own _ (by omega)) hr (by omega), Option.bind_some, eightB h hr (by omega) (by omega), Option.bind_some]
  refine .entry h hp hc hi hm hl ⟨rfl, nofun⟩ (fun z hz => ⟨_, _, _, _, key z hz .all .all⟩) (fun s r z hs ⟨told, pick, hr⟩ => ?_) cont
  cases (key s hs told pick).symm.trans hr
  exact ⟨.ask (u := fun r => told.unit r 0), rfl⟩

end Lachesis.GemmListener
