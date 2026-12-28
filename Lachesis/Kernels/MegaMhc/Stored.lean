import Kernels.MegaMhc.Grant

/-! # The first column of a block

Warp 3 stores it once, before the barrier; what a thread loads at line 466 is that. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000

/-- Mates have met equally often before their first ticket. -/
theorem Who.dawn_alike {u v : Who} (m : u.Mate v) (hw : 2 ≤ u.w) : u.dawn = v.dawn := by
  have ht : u.turns = v.turns := by
    obtain ⟨_, _, _, _, _, _, _, _⟩ := u
    obtain ⟨_, _, _, _, _, _, _, _⟩ := v
    obtain ⟨h1, h2, h3, h4, h5⟩ := m
    dsimp only at h1 h2 h3 h4 h5 hw
    subst h1 h2 h3 h4 h5
    unfold turns
    refine (ite_eq_right (by dsimp only; omega)).trans (Eq.trans ?_ (ite_eq_right (by dsimp only; omega)).symm)
    rfl
  unfold dawn
  rw [past_alike m hw, ht, m.w]

namespace Guide
variable {S : Launches} {X : Run S} (W : Guide X)

/-- **What the block's first column is**: each thread that has come to the barrier has found the one word that warp 3's lane 0 stored. `v` is that lane, `i` its step. -/
theorem stores (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) {u : Threads S} {i : Nat} (hi : i < (X.all u).length) (hh : X.Here u (i + 1)) (h0 : crossed (W.st u) i = 0)
    {c o : Nat} (ho : 226584 ≤ o ∧ o < 226588) (hm : Marks ⟨S, u.1⟩ (X.all u)[i] (sm ⟨S, u.1⟩ c o)) :
    u.2.2.val = 96 ∧ (W.st u i).pc = 53 ∧ ∃ ins a b' b l m m' m'' v, (X.all u)[i] = ⟨met ⟨S, u.1⟩ u.2 (W.st u i) (Nat.pair 256 (1024 + 226584)) false ins a b' ++ [[.acc ⟨[(Job.own ⟨S, u.1⟩ (.alloc u.2.1 1) : Loc)], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) m⟩], [.acc ⟨l, .rmw .weak (.alloc b 8) none m'⟩],
      [.acc ⟨smw ⟨S, u.1⟩ u.2.1 226584 4, .write .weak (32 * b)⟩], [.acc ⟨[(Job.own ⟨S, u.1⟩ (.meet u.2.1.val (u.2.2.val / 32) full (W.st u i).meets) : Loc)], .rmw .weak .rendezvousArrive none m''⟩], [.acc ⟨[meetOf u (W.st u i).meets], .read .weak (.wait (.reached 33)) v⟩]], []⟩ ∧ b + 8 ≤ 16 ∧ ∀ x ∈ l, ∃ q j, x = cl ⟨S, u.1⟩ u.2.1 q j := by
  have h53 : (W.st u i).pc = 53 := by by_contra h; exact base_kept (X.setup u.1) (W.tape u) (List.getElem?_eq_getElem hi) h ho hm
  have hne : (X.all u)[i] ≠ ⟨[], []⟩ := by intro he; rw [he] at hm; simp [Marks] at hm
  have hp := W.early hT hi.le (hh.mono (Nat.le_succ i)) h0
  obtain ⟨-, -, -, -, -, -, hw, -⟩ := W.at_alloc hi hp hne h53
  obtain ⟨ins, a, b', rest, v, h1, h2⟩ := W.allocs hT hi hh hp hne h53
  split at h2
  · next hl =>
    obtain ⟨b, l, m, m', m'', h3, -, h4, rfl⟩ := h2
    rw [W.isW] at hw
    refine ⟨by omega, h53, ins, a, b', b, l, m, m', m'', v, h1, ?_, (X.setup u.1).span_cells h3⟩
    obtain ⟨e, he⟩ := own_ev (i := i) (k := 2) (j := 0) hh (by rw [own_rec hi, h1]; rfl)
    exact W.in_room hT he h4
  · subst h2
    exfalso
    rw [h1] at hm
    rcases hm with ⟨us, h2, -⟩ | ⟨st, h2, b, h3, -, h4⟩
    · cases h2
    · simp only [met, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl <;> simp at h3 <;> subst h3 <;> simp [sm] at h4

/-- A write of a block's array is a record's of one of its threads. -/
theorem mark_of {e : X.E} {κ : Fin S.launches.length} {c o : Nat} (hi : ¬X.H.IsInit e) (hw : X.H.Writes e) (hl : X.H.In e (sm ⟨S, κ⟩ c o)) :
    ∃ u n r, u.1 = κ ∧ u.2.1.val = c ∧ (X.all u)[n]? = some r ∧ X.Here u n ∧ Marks ⟨S, u.1⟩ r (sm ⟨S, u.1⟩ c o) ∧ ((∃ (k j : Nat) (b : Access Loc Empty .thread), (r.own[k]?).bind (·[j]?) = some (Ev.acc b) ∧ b.op.writes = true ∧ sm ⟨S, u.1⟩ c o ∈ b.fp ∧ X.H.ev e = .own u (u, n) k (.acc b)) ∨ r.unit ≠ []) := by
  obtain ⟨t, h1, -, h2⟩ := X.at_sm hi (.inr hw) hl
  obtain ⟨name, -, -, hn, -⟩ := X.he
  have lone : (sid S).Lone (sm ⟨S, κ⟩ c o) := Launches.lone nofun
  cases he : X.H.ev e with
  | init l v => exact (hi ⟨l, v, he⟩).elim
  | unit i0 b =>
    obtain ⟨u, n, v, j, r, b0, -, hr, h5, h6, h7⟩ := Prog.unit_name hn he
    obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h5
    unfold Exec.In at hl
    rw [fp_unit he, show b.fp = b0.fp from congrArg Access.fp h7] at hl
    replace hl := lone.mem.1 hl
    have h10 : ∃ x, X.H.ev i0 = .own u (u, n) 0 x := by
      have := hn i0
      rw [h6] at this
      simp only [Prog.evAt, Option.map_eq_some_iff] at this
      obtain ⟨x, -, h⟩ := this
      cases h11 : X.H.ev i0 <;> rw [h11] at h <;> cases h
      exact ⟨_, rfl⟩
    obtain ⟨x, h10⟩ := h10
    obtain rfl : u = ⟨κ, t⟩ := by simpa [thOf, he, h10] using h2
    have hop : b0.op.writes = true := by
      have h := congrArg (fun a : Access Loc _ .unit => a.op.writes) h7
      simp only [Exec.Writes, Exec.acc?, he] at hw
      simp only [Op.writes_mapR] at h
      rw [← h]; simpa using hw
    exact ⟨_, n, r, rfl, h1, hr, Run.here h10, .inl ⟨un, List.mem_of_getElem? h8, b0, List.mem_of_getElem? h9, hop, hl⟩, .inr fun h => by rw [h] at h8; simp at h8⟩
  | own u q k x =>
    obtain ⟨n, j, rfl, -, h4⟩ := Prog.own_name hn he
    obtain ⟨r, hr, h5⟩ := Option.bind_eq_some_iff.1 h4
    obtain ⟨st, h6, h7⟩ := Option.bind_eq_some_iff.1 h5
    obtain rfl : u = ⟨κ, t⟩ := by simpa [thOf, he] using h2
    cases x with
    | acc b =>
      unfold Exec.In at hl
      rw [fp_own he] at hl
      replace hl := lone.mem.1 hl
      have hop : b.op.writes = true := by
        simp only [Exec.Writes, Exec.acc?, he] at hw
        cases b with | mk fp op => cases op <;> simp_all [Op.writes, Op.mapR]
      exact ⟨_, n, r, rfl, h1, hr, Run.here he, .inr ⟨st, List.mem_of_getElem? h6, b, List.mem_of_getElem? h7, hop, hl⟩, .inl ⟨k, j, b, h5, hop, hl, rfl⟩⟩
    | _ => simp [Exec.Writes, Exec.acc?, he] at hw

/-- **What writes the word** is the fifth of the allocation's stages. -/
theorem store_ev (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) {u : Threads S} {i : Nat} (hi : i < (X.all u).length) (hh : X.Here u (i + 1)) (h0 : crossed (W.st u) i = 0)
    {c o : Nat} (ho : 226584 ≤ o ∧ o < 226588) (hm : Marks ⟨S, u.1⟩ (X.all u)[i] (sm ⟨S, u.1⟩ c o)) {e : X.E}
    (he : (∃ (k j : Nat) (b : Access Loc Empty .thread), ((X.all u)[i].own[k]?).bind (·[j]?) = some (Ev.acc b) ∧ b.op.writes = true ∧ sm ⟨S, u.1⟩ c o ∈ b.fp ∧ X.H.ev e = .own u (u, i) k (.acc b)) ∨ (X.all u)[i].unit ≠ []) :
    (∃ b, X.H.ev e = .own u (u, i) 4 (.acc ⟨smw ⟨S, u.1⟩ u.2.1 226584 4, .write .weak (32 * b)⟩)) ∧ ∀ j z, ownAt X.all u i 4 j = some z → j = 0 := by
  obtain ⟨-, -, ins, a, b', b, l, m, m', m'', v', hr, hb, hcl⟩ := W.stores hT hi hh h0 ho hm
  have only : ∀ j z, ownAt X.all u i 4 j = some z → j = 0 := fun j z hz => by
    rw [own_rec hi, hr] at hz
    rcases j with _ | j
    · rfl
    · simp [met] at hz
  refine ⟨?_, only⟩
  rcases he with ⟨k', j', b1, h17, h18, h19, h20⟩ | h16
  · rw [hr] at h17
    rcases k' with _ | _ | _ | _ | _ | _ | _ | k' <;> simp [met] at h17
    · rcases j' with _ | _ | j' <;> simp at h17; subst h17; simp [sm] at h19
    · rcases j' with _ | j' <;> simp at h17; subst h17; simp [sm] at h19
    · rcases j' with _ | j' <;> simp at h17; subst h17; simp [sm] at h19
    · rcases j' with _ | j' <;> simp at h17; subst h17; obtain ⟨_, _, h21⟩ := hcl _ h19; simp [sm] at h21
    · rcases j' with _ | j' <;> simp at h17; subst h17; exact ⟨b, h20⟩
    · rcases j' with _ | j' <;> simp at h17; subst h17; simp [sm] at h19
    · rcases j' with _ | j' <;> simp at h17; subst h17; simp [sm] at h19
  · rw [hr] at h16; simp at h16

/-- **One store makes the block's first column known**, before all that any thread past the barrier does; `b` is its column's number by 32. -/
theorem stored (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) {u : Threads S} {e : X.E} {i k : Nat} {z : Ev Loc} (he : X.H.ev e = .own u (u, i) k z) (h0 : 0 < crossed (W.st u) i) :
    ∃ v : Threads S, v.1 = u.1 ∧ v.2.1.val = u.2.1.val ∧ ∃ i0 b, b + 8 ≤ 16 ∧ ownAt X.all v i0 4 0 = some (.acc ⟨smw ⟨S, u.1⟩ u.2.1 226584 4, .write .weak (32 * b)⟩) ∧
      (∀ u' : Threads S, u'.1 = u.1 → u'.2.1.val = u.2.1.val → ∀ n k j b', ownAt X.all u' n k j = some (.acc ⟨smw ⟨S, u.1⟩ u.2.1 226584 4, .write .weak (32 * b')⟩) → b' = b) ∧
      ∃ w, X.H.ev w = .own v (v, i0) 4 (.acc ⟨smw ⟨S, u.1⟩ u.2.1 226584 4, .write .weak (32 * b)⟩) ∧ (∀ w' o, X.H.Writes w' → ¬X.H.IsInit w' → 226584 ≤ o ∧ o < 226588 → X.H.In w' (sm ⟨S, u.1⟩ u.2.1 o) → w' = w) ∧
        (X.H.tcgen05 e = false → X.H.BasePath w e) := by
  obtain ⟨g, hg, h1, h2, q, vq, hq, hall⟩ := W.opened he h0
  obtain ⟨κ, c, t0⟩ := u
  let v : Threads S := ⟨κ, c, ⟨96, by rw [show S.launches[κ].ℓ.nthreads = 768 from (X.setup κ).nthreads]; decide⟩⟩
  -- every thread of the block keeps to its route as far as it is asked
  have near : ∀ u' : Threads S, u'.1 = κ → u'.2.1.val = c.val → ∀ (n : Nat) (hn : n < (X.all u').length) o, 226584 ≤ o ∧ o < 226588 → Marks ⟨S, u'.1⟩ (X.all u')[n] (sm ⟨S, u'.1⟩ c o) → crossed (W.st u') n = 0 ∧ X.Here u' (n + 1) := by
    intro u' h3 h4 n hn o ho hm
    have h53 : (W.st u' n).pc = 53 := by by_contra h; exact base_kept (X.setup u'.1) (W.tape u') (List.getElem?_eq_getElem hn) h ho hm
    have hz : crossed (W.st u') n = 0 := by
      by_contra h
      have := late_pc (X.setup u'.1) (W.tape u') hn.le (Nat.pos_of_ne_zero h)
      omega
    refine ⟨hz, ?_⟩
    obtain ⟨g', a, w, h5, h6, h7, -⟩ := hall u' h3 h4
    refine (Run.here h7).mono ?_
    by_contra h8
    have h9 : g' ≠ n := by rintro rfl; rw [h53] at h5; cases h5
    have := crossed_lt (st := W.st u') h5 (show g' < n by omega)
    omega
  obtain ⟨g', a, w, h5, h6, h7, -, hbase⟩ := hall v rfl rfl
  have hlg := lt_of h7
  have hrec : ∀ {u' : Threads S} {e' : X.E} {i' k' : Nat} {z' : Ev Loc}, X.H.ev e' = .own u' (u', i') k' z' → ∀ hi : i' < (X.all u').length, (X.all u')[i'] ≠ ⟨[], []⟩ := by
    intro u' e' i' k' z' h hi hne
    obtain ⟨name, -, -, hn, -⟩ := X.he
    obtain ⟨n, j, eq, -, ho⟩ := Prog.own_name hn h
    obtain rfl : i' = n := congrArg Prod.snd eq
    rw [own_rec hi, hne] at ho; simp at ho
  have hpg := W.early hT hlg.le (Run.here h7) h6
  have h462 : (W.st v g').pc = 462 := by
    have := early_pc (X.setup κ) (W.tape v) hlg.le h6
    have h8 : (W.st v g').pc = 462 ∨ (W.st v g').pc = 4179 := by simpa [meetsAll] using h5
    omega
  obtain ⟨i0, h8, hi0, h53, hne⟩ := W.has_alloc (u := v) ((W.isW v).trans (show 96 / 32 = 3 by decide)) hlg hpg (hrec h7 hlg) h462
  have hz0 : crossed (W.st v) i0 = 0 := by have := crossed_mono (st := W.st v) h8.le; omega
  have hh0 : X.Here v (i0 + 1) := (Run.here h7).mono h8
  have hp0 := W.early hT hi0.le (hh0.mono (Nat.le_succ _)) hz0
  have mark : Marks ⟨S, κ⟩ (X.all v)[i0] (sm ⟨S, κ⟩ c 226584) := by
    obtain ⟨ins, a, b, rest, v', h9, h10⟩ := W.allocs hT hi0 hh0 hp0 hne h53
    rw [ite_eq_left (show 96 % 32 = 0 by decide)] at h10
    obtain ⟨b, l, m, m', m'', -, -, -, rfl⟩ := h10
    rw [h9]
    exact .inr ⟨[.acc ⟨smw ⟨S, κ⟩ c 226584 4, .write .weak (32 * b)⟩], List.mem_of_getElem? (i := 4) rfl, _, List.mem_singleton_self _, rfl, List.mem_map.2 ⟨0, by simp, rfl⟩⟩
  obtain ⟨-, -, ins, a, b', b, l, m, m', m'', v', hr, hb, hcl⟩ := W.stores hT hi0 hh0 hz0 ⟨Nat.le_refl _, by decide⟩ mark
  have own4 : ownAt X.all v i0 4 0 = some (.acc ⟨smw ⟨S, κ⟩ c 226584 4, .write .weak (32 * b)⟩) := by rw [own_rec hi0, hr]; rfl
  obtain ⟨w, hw⟩ := own_ev hh0 own4
  have sole : ∀ u' : Threads S, u'.1 = κ → u'.2.1.val = c.val → ∀ (n : Nat) (hn : n < (X.all u').length) o, 226584 ≤ o ∧ o < 226588 → Marks ⟨S, u'.1⟩ (X.all u')[n] (sm ⟨S, u'.1⟩ c o) → u' = v ∧ n = i0 := by
    intro u' h3 h4 n hn o ho hm
    obtain ⟨h9, h10⟩ := near u' h3 h4 n hn o ho hm
    obtain ⟨h11, h12, ins, _, _, _, _, _, _, _, _, h13, -⟩ := W.stores hT hn h10 h9 ho hm
    obtain rfl : u' = v := by
      obtain ⟨κ', c', t'⟩ := u'
      obtain rfl : κ' = κ := h3
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext h4) (Fin.ext h11)))
    exact ⟨rfl, W.one_alloc hn (W.early hT hn.le (h10.mono (Nat.le_succ _)) h9) (by rw [h13]; simp) h12 hi0 hp0 hne h53⟩
  refine ⟨v, rfl, rfl, i0, b, hb, own4, fun u' h2 h3 n k j b1 h4 => ?_, w, hw, ?_, fun ht => ?_⟩
  · obtain ⟨r, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
    obtain ⟨st, h7, h8⟩ := Option.bind_eq_some_iff.1 h6
    obtain ⟨hn, h9⟩ := List.getElem?_eq_some_iff.1 h5
    obtain ⟨rfl, rfl⟩ := sole u' h2 h3 n hn 226584 ⟨Nat.le_refl _, by decide⟩ (by
      rw [h9]
      exact .inr ⟨st, List.mem_of_getElem? h7, _, List.mem_of_getElem? h8, rfl, List.mem_map.2 ⟨0, by simp, by rw [h2]⟩⟩)
    rw [← h9, hr] at h7
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [met] at h7 <;> subst h7 <;> rcases j with _ | _ | j <;> simp at h8 <;> try omega
  · intro w' o h9 h10 ho h11
    obtain ⟨u', n, r, h12, h13, h14, -, h15, h16⟩ := mark_of h10 h9 h11
    obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h14
    obtain ⟨rfl, rfl⟩ := sole u' h12 h13 n hn o ho h15
    obtain ⟨h17, h18⟩ := near _ h12 h13 _ hn o ho h15
    obtain ⟨⟨_, h19⟩, h20⟩ := W.store_ev hT hn h18 h17 ho h15 h16
    exact same_ev h20 h19 hw
  · exact (hbase hw h8 (by simp [Exec.tcgen05, hw])).trans (CausalPo.ordinary (po_of hq he (.inl hg)) (by simp [Exec.tcgen05, hq, stays]) ht).base

theorem base_word {v : Threads S} {w : X.E} {κ : Fin S.launches.length} {c i k b : Nat} (hw : X.H.ev w = .own v (v, i) k (.acc ⟨smw ⟨S, κ⟩ c 226584 4, .write .weak (32 * b)⟩)) {e : X.E} {u : Threads S} {i' k' : Nat} {m : Val}
    (he : X.H.ev e = .own u (u, i') k' (.acc ⟨smw ⟨S, κ⟩ c 226584 4, .read .weak .ret m⟩)) (hb : b + 8 ≤ 16) (hp : X.H.BasePath w e)
    (sole : ∀ w' o, X.H.Writes w' → ¬X.H.IsInit w' → 226584 ≤ o ∧ o < 226588 → X.H.In w' (sm ⟨S, κ⟩ c o) → w' = w) : m = .num (32 * b) := by
  have fp_ : X.H.fp e = smw ⟨S, κ⟩ c 226584 4 := by rw [fp_own he]; simp only [Ev.fp, List.map_map]; exact List.map_congr_left fun q _ => byte_sm (k := ⟨S, κ⟩) _ _
  have fpw : X.H.fp w = smw ⟨S, κ⟩ c 226584 4 := by rw [fp_own hw]; simp only [Ev.fp, List.map_map]; exact List.map_congr_left fun q _ => byte_sm (k := ⟨S, κ⟩) _ _
  have hc : X.H.Cause w e := X.ha.base_cause hp (by simp [Exec.proxy, hw]) (by simp [Exec.proxy, he]) (by simp [Exec.address, hw, he, Ev.fp])
  have hr : X.H.Reads e := by simp [Exec.Reads, Exec.acc?, he, Op.reads]
  have hww : X.H.Writes w := by simp [Exec.Writes, Exec.acc?, hw, Op.writes]
  have h1 : ∀ l, X.H.In e l → X.H.rf w l e := by
    intro l hl
    obtain ⟨w', hrf⟩ := X.ha.wf.rf_total e l hr hl
    obtain ⟨h2, -, h3, -⟩ := X.ha.wf.rf_wf _ _ _ hrf
    have h4 := rf_not_init X.ha hww (by unfold Exec.In at hl ⊢; rw [fpw, ← fp_]; exact hl) (not_init_own hw) hc (not_init_own he) (by rintro rfl; rw [hw] at he; simp at he) hrf
    unfold Exec.In at hl
    rw [fp_] at hl
    obtain ⟨q, h5, rfl⟩ := List.mem_map.1 hl
    rw [List.mem_range] at h5
    rwa [sole w' _ h2 h4 (by omega) h3] at hrf
  have h2 := X.ha.rv_eq hr h1 (fpw.trans fp_.symm) (.inr ⟨32 * b, 8, by simp [Exec.wv, hw, Exec.acc?], fun l hl => ?_, by rw [fp_]; simp; omega⟩)
  · simpa [Exec.rv, Exec.wv, Exec.acc?, he, hw, Op.rv?] using h2
  · rw [fp_] at hl
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
    rw [X.he.space, show S.prog.space (sm ⟨S, κ⟩ c (226584 + q)) = .shared from Setup.space_sm (k := ⟨S, κ⟩) _ _]; rfl

/-- **Line 466 finds what warp 3 has stored.** -/
theorem finds (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) (hF : ∀ u, (W.who u).base = X.first u.1 u.2.1.val) : Finds W := by
  intro u j x it hx hit hpc hi hh hp
  obtain ⟨m, p, hr, hregs⟩ := At.ld_shared (X.setup u.1) (W.at_load hx hit hpc hi hp) (by simp) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨e, he⟩ := own_ev (k := 0) (j := 0) hh (by rw [own_rec hi, hr]; rfl)
  have h466 : (W.st u (W.base u j + it.o)).pc = 466 := ((W.leg u hx (m := it.o) (by omega) hp).item it hit (Nat.le_refl _) hi).pc.trans hpc
  have h0 : 0 < crossed (W.st u) (W.base u j + it.o) := by
    by_contra h
    have := early_pc (X.setup u.1) (W.tape u) hi.le (by omega)
    omega
  obtain ⟨v, hv, hc, i0, b, hb, hown, hone, w, hw, hall, hbase⟩ := W.stored hT he h0
  have hm := base_word hw he hb (hbase (by simp [Exec.tcgen05, he])) hall
  rw [← Nat.add_assoc, hregs 0 369 rfl, hm, hF]
  have hs : X.Stored u.1 u.2.1.val b := ⟨hb, v, hv, hc, _, _, _, hown⟩
  have hx : ∃ b, X.Stored u.1 u.2.1.val b := ⟨b, hs⟩
  have h1 : hx.choose = b := by
    obtain ⟨-, u', h2, h3, n, k, j, h4⟩ := hx.choose_spec
    exact hone u' h2 h3 n k j _ h4
  unfold Run.first
  rw [dite_eq_left hx, h1]
  simp [Val.loaded]; omega
end Guide

/-- A warp from 4 on hears the block's tickets. -/
theorem Run.tells {S : Launches} (X : Run S) : ∀ u, 4 ≤ (X.guide.who u).w → ∀ n, (X.guide.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((X.guide.who u).dawn + 3 * n) := by
  intro u hw n
  have m : (X.who u).Mate { X.crew u.1 u.2.1 (u.2.2 / 32) with tk := (X.who u).tk } := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h1 : (X.who u).dawn = (X.crew u.1 u.2.1 (u.2.2 / 32)).dawn := by
    exact (Who.dawn_alike m (by change 4 ≤ (X.who u).w at hw; omega)).trans (Who.dawn_free (X.crew u.1 u.2.1 (u.2.2 / 32)) (X.who u).tk)
  change X.told _ _ _ ((X.crew u.1 u.2.1 (u.2.2 / 32)).dawn + 3 * n) = X.told _ _ _ ((X.who u).dawn + 3 * n)
  rw [h1]

/-- **Every run gives each of its threads a route that it keeps to.** -/
noncomputable def Run.waysAt {S : Launches} (X : Run S) (st : Threads S → Nat → State) (tape : ∀ u, Tape (S.prog.env u) (X.all u) (st u)) : Ways X where
  toGuide := { X.guide with st, tape }
  paid u i hi hh :=
    Guide.keeps (W := { X.guide with st, tape }) X.tells _ u (.inl (Guide.finds _ X.tells fun _ => rfl)) i hi hh (Nat.le_refl _)
/-- The same, with states that the threads go through. -/
noncomputable def Run.ways {S : Launches} (X : Run S) : Ways X := X.waysAt X.guide.st X.guide.tape
end Lachesis.MegaMhc
