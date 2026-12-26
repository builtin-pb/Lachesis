import Kernels.MegaMoeEightGpus.BetweenPairs

/-!
# What a load of the tokens and of the results gives

The tokens of rank `q` are written by its writers alone, one store a byte in each call. A load that comes after this call's store, and before the next call's, reads that store: a byte of `source`. So a rank knows its rows' experts (`expert_own`: behind its wait for the writer, by `Uses` alone), and a peer's rows as well once it has heard that rank announce (`token_peer`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

theorem digits_eq : ∀ {n N V : Nat}, N < 256 ^ n → (∀ b < n, N / 256 ^ b % 256 = V / 256 ^ b % 256) → N = V % 256 ^ n
  | 0, N, V, h, _ => by rw [pow_zero] at h ⊢; omega
  | n + 1, N, V, h, hb => by
    have h0 := hb 0 (Nat.succ_pos _)
    have h1 : N / 256 = V / 256 % 256 ^ n := digits_eq (by rw [pow_succ] at h; omega) fun b hb' => by
      have := hb (b + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [pow_zero, Nat.div_one, Nat.div_one] at h0
    have h2 : V % 256 ^ (n + 1) = V % 256 + 256 * (V / 256 % 256 ^ n) := by rw [pow_succ', Nat.mod_mul]
    omega

/-- An event of a launch is one of the program's launch of that number. -/
theorem World.mine_of {k : Job} {C : Calls} {W : World k C} {e : W.E} (h : W.Mine e) : W.X.Of (kernel k.j k.r) e := by
  obtain ⟨t, ht⟩ := h; exact ⟨_, ht, W.set.number⟩

namespace Run
variable {S : Launches} {C : Calls} {X : Run S C} {i j q r o : Nat} {a b e p s w : X.E} {l : Loc}

/-- **A load that comes after this call's store and before a later call's reads this call's**: what the writer copied. -/
theorem token_source (U : X.Each Uses) (hq : q < 8) (ho : o < At.sharedInner - At.token) (ended : ∀ t : Threads S, t.1.val = writer i q → ∃ e n k, X.H.ev e = .own t (t, n) k .exit) (he : ¬∃ j, X.Of (writer j q) e)
    (hb : ∀ s, X.Of (writer i q) s → X.H.Writes s → X.H.In s (none, .heap q (At.token + o)) → X.H.Cause s e) (ha : ∀ j s, i < j → X.Of (writer j q) s → X.H.Writes s → X.H.In s (none, .heap q (At.token + o)) → X.H.Cause e s)
    (lt : writer i q < S.launches.length) : ∃ s v, X.Of (writer i q) s ∧ (S.init (source i q) o).map Fin.val = some v ∧ LeavesAt X s (none, .heap q (At.token + o)) v ∧ ∀ w, X.H.rf w (none, .heap q (At.token + o)) e → w = s := by
  obtain ⟨s, v, hs, hv, hl, -⟩ := writer_covers (κ := ⟨_, lt⟩) rfl hq (fun t => ended ⟨⟨_, lt⟩, t⟩ rfl) ho
  refine ⟨s, v, hs, hv, hl, fun w hf => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := X.ha.wf.rf_wf w _ e hf
  have hse : s ≠ e := by rintro rfl; exact he ⟨_, hs⟩
  have cs := hb s hs hl.1 hl.2.1
  by_cases iw : X.H.IsInit w
  · exact (X.ha.no_read_init hf iw hl.1 hl.2.1 hs.not_init hse cs).elim
  obtain ⟨n, hn⟩ := of_some iw
  obtain ⟨-, -, j, r, rfl | rfl⟩ := of_cases hn
  · obtain ⟨rfl, -⟩ := writer_region r.isLt hn g1 g3
    rcases Nat.lt_trichotomy i j with h | rfl | h
    · exact (X.ha.not_cause_rf hf (ha j w h hn g1 g3)).elim
    · exact writer_once (κ := ⟨_, lt⟩) rfl r.isLt hn hs g1 hl.1 g3 hl.2.1
    · have h1 := writer_call (j := i) r.isLt
      have h2 := writer_call (j := j) r.isLt
      have E : Earlier (writer j r) (writer i r) := ⟨by omega, by omega⟩
      have ne := ne_earlier hn hs E
      obtain ⟨t, n, hst⟩ := writer_write (κ := ⟨_, lt⟩) rfl r.isLt hs hl.1
      have c := co_of (Run.cause hn hs E (no_start hl.2.1) (stores_facts (κ := ⟨_, lt⟩) rfl r.isLt t hst).2.2.2.1 hl.1.proxy_ne) g1 hl.1 g3 hl.2.1 ne
      exact (X.ha.no_read_overwritten hf hl.1 hl.2.1 ne.symm hse cs c).elim
  · exact ((kernel_stores U r.isLt hn g1 hq g3).2 ⟨Nat.le_add_right _ _, by unfold At.token At.sharedInner at *; omega⟩).elim

/-- What a load of the tokens is known to read: of each byte, what the writer of call `i` copied there. -/
def Copied (X : Run S C) (i q : Nat) (e : X.E) : Prop := ∀ o, X.H.In e (none, .heap q (At.token + o)) → o < At.sharedInner - At.token → ∃ s v, X.Of (writer i q) s ∧ (S.init (source i q) o).map Fin.val = some v ∧ LeavesAt X s (none, .heap q (At.token + o)) v ∧ ∀ w, X.H.rf w (none, .heap q (At.token + o)) e → w = s

/-- **A rank's load of its own tokens behind the wait for its writer (279)** reads what that has copied. -/
theorem token_own (U : X.Each Uses) (hr : r < 8) (he : X.Of (kernel i r) e) (re : X.H.Reads e) (tx : X.H.proxy e ≠ .texture) {t : Threads S} {n k} (ht : t.1.val = kernel i r) (hw : X.H.ev w = .own t (t, n) k (.asyncWait .grid)) (l : X.H.Later w e) : X.Copied i r e := by
  intro o hl ho
  obtain ⟨κ, hκ⟩ := he.fin
  have me := (mine_iff (h := X.ksetup hκ hr)).2 (hκ ▸ he)
  obtain ⟨pe, te, ge⟩ := (U κ _ ⟨e, me⟩).plain me (.inl re) hl
  have hk := kernel_call (j := i) hr
  refine token_source U hr ho (fun t' ht' => waited hw ht ht' hr) (fun ⟨j, h⟩ => ?_) (fun s hs _ _ => seen hw ht hr hs (past_wait hw (.inr rfl) l pe) (launchAt_unit he ge) ⟨te, tx⟩) (fun j s lt hs ws ls => ?_) (by have := t.1.isLt; unfold writer kernel at *; omega)
  · have := he.unique h; unfold writer kernel at this; omega
  · have hs' := writer_call (j := j) hr
    obtain ⟨κ', hκ'⟩ := hs.fin
    obtain ⟨t, n, hst⟩ := writer_write hκ' hr (hκ' ▸ hs) ws
    exact Run.cause he hs ⟨by omega, by omega⟩ (no_start ls) (stores_facts hκ' hr t hst).2.2.2.1 ws.proxy_ne

/-- **A load of a peer's tokens behind that peer's announcement** (491, 512; a copy's behind 531 too) reads what its writer has copied, if the reader leaves the call after it. -/
theorem token_peer (L : X.Lone) (F : X.Fenced) (U : X.Each Uses) (hr : r < 8) {q d : Fin 8} {x : Fin 48} (he : X.Of (kernel i r) e) (tx : X.H.proxy e ≠ .texture) (hp : X.ranks.poll i d x p) (h : X.Past p e)
    (hl : ∀ {s d' : Fin 8} {a}, s.val = r → X.ranks.leave i s d' a → X.H.BaseCause e a) : X.Copied i q e := by
  intro o le ho
  obtain ⟨a, ha, -⟩ := (L.total hp).2 q
  obtain ⟨w, f, t, n, k, q', k', hw, hf, h1, h2⟩ := F ha
  obtain ⟨t', ht', ⟨q2, k2, b, ea⟩, tc⟩ := ha.1
  have ht : t = t' := by
    obtain ⟨_, _, _, _, _, _, _, e1, e2, -⟩ := h2
    rw [hf] at e1; rw [ea] at e2
    obtain ⟨rfl, -⟩ := Event.own.inj e1
    exact (Event.own.inj e2).1.symm
  subst ht
  have ne {j s} (hs : X.Of (writer j q) s) : s ≠ e := ne_of hs he (by unfold writer kernel; omega)
  have pl {j s} (hs : X.Of (writer j q) s) (ws : X.H.Writes s) : X.H.Plain s ∧ X.H.proxy s = .generic := by
    obtain ⟨κ', hκ'⟩ := hs.fin
    obtain ⟨t, n, hst⟩ := writer_write hκ' q.isLt (hκ' ▸ hs) ws
    exact ⟨(stores_facts hκ' q.isLt t hst).2.2.2.1, (stores_facts hκ' q.isLt t hst).2.2.2.2.1⟩
  refine token_source U q.isLt ho (fun t2 ht2 => waited hw ht' ht2 q.isLt) (fun ⟨j, h⟩ => ne h rfl) (fun s hs ws _ => heard_tokens L F hp h hs (pl hs ws).2 (ne hs)) (fun j s lt hs ws ls => ?_) (by have := t.1.isLt; unfold writer kernel at *; omega)
  exact passed L (s := ⟨r, hr⟩) (r := q) (fun h => hl rfl h) tx hs (writer_call q.isLt) lt (no_start ls) (pl hs ws).1 ws.proxy_ne (ne hs).symm

/-- The byte that such a load reads at each place is the source's. -/
theorem Copied.byte (h : X.Copied i q e) (re : X.H.Reads e) {N b : Nat} (hN : X.H.rv e = .num N) (hb : (X.H.fp e)[b]? = some (none, .heap q (At.token + o))) (ho : o < At.sharedInner - At.token) : (S.init (source i q) o).map Fin.val = some (N / 256 ^ b % 256) := by
  have hl : X.H.In e (none, .heap q (At.token + o)) := List.mem_of_getElem? hb
  obtain ⟨s, v, -, hv, hs, only⟩ := h o hl ho
  obtain ⟨w, hw⟩ := X.ha.wf.rf_total e _ re hl
  obtain rfl := only w hw
  rw [hv, hs.read (space_word (m := q) (off := At.token + o) (n := 1) _ (mem_word.2 ⟨0, by omega, rfl⟩)) hw hN hb]

/-- And a load of nothing else gives a number. -/
theorem Copied.number (h : X.Copied i q e) (re : X.H.Reads e) {n : Nat} (hf : X.H.fp e = wordAt q (At.token + o) n) (hn : o + n ≤ At.sharedInner - At.token) : ∃ N, X.H.rv e = .num N ∧ N < 256 ^ n := by
  obtain ⟨N, hN⟩ := (X.ha.wf.rv_wf e re).number fun w l hw => by
    obtain ⟨-, -, -, g4⟩ := X.ha.wf.rf_wf w l e hw
    rw [Exec.In, hf] at g4
    obtain ⟨b, hb, rfl⟩ := mem_word.1 g4
    obtain ⟨s, v, -, -, hs, only⟩ := h (o + b) (by rw [Exec.In, hf]; exact mem_word.2 ⟨b, hb, by rw [Nat.add_assoc]⟩) (by omega)
    obtain rfl := only w (by rw [← Nat.add_assoc]; exact hw)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hs.2.1
    have := hs.2.2 j hj
    cases hv : X.H.wv w <;> rw [hv] at this <;> first | rfl | cases this
  refine ⟨N, hN, ?_⟩
  have := X.ha.rv_num_lt re hN
  rw [hf, show (wordAt q (At.token + o) n).map (fun l => (X.H.space l).bits) = List.replicate n 8 from List.eq_replicate_iff.2 ⟨by simp [word_length], fun b hb => by obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hb; exact space_word l hl⟩, List.sum_replicate, smul_eq_mul, Nat.mul_comm, pow_mul] at this
  exact this

/-- **A load of a row's expert gives the contract's**: the low `n` bytes of the `p`th of row `x`. -/
theorem Copied.expert (h : X.Copied i q e) (re : X.H.Reads e) (hq : q < 8) {m x p n : Nat} (hm : C.rows[i]? = some m) (hx : x < m) (hp : p < 6) (hn : n ≤ 8) (hf : X.H.fp e = wordAt q (At.expert + 8 * (6 * x + p)) n) : X.H.rv e = .num (C.expert i q x p % 256 ^ n) := by
  obtain ⟨_, hc, -⟩ := X.hosted
  have hm2 : m ≤ 2048 := by obtain ⟨g, -, -, hR⟩ := hc.kernels i m hm q hq; have := hR.rows; omega
  have e1 : At.expert + 8 * (6 * x + p) = At.token + (At.expert - At.token + 8 * (6 * x + p)) := by unfold At.expert At.token; omega
  have lt : At.expert - At.token + 8 * (6 * x + p) + n ≤ At.sharedInner - At.token := by unfold At.expert At.token At.sharedInner; omega
  rw [e1] at hf
  obtain ⟨N, hN, hlt⟩ := h.number re hf lt
  rw [hN, digits_eq hlt fun b hb => ?_]
  have h1 := h.byte (o := At.expert - At.token + 8 * (6 * x + p) + b) re hN (b := b) (by rw [hf, wordAt, List.getElem?_map, List.getElem?_range hb, Option.map_some, Nat.add_assoc At.token]) (by omega)
  have h2 := (hc.experts i m hm q hq x hx p hp).2 b (by omega)
  exact (Option.some.inj (h1.symm.trans h2))

/-! ## The results -/

/-- **A load of a result that comes after a store of the rank that owes it reads that rank's store of this call**, and no other launch's. -/
theorem result_source (L : X.Lone) (U : X.Each Uses) (R : X.Each Rooms) {r' : Nat} (hr : r' < 8) (hq : q < 8) (ha : X.Of (kernel j r') a) (wa : X.H.Writes a) (hb : X.Of (kernel j q) b) (nb : ¬X.H.Writes b) (hab : X.H.Cause a b)
    (h1 : 1965103872 ≤ o) (la : X.H.In a (none, .heap q o)) (hf : X.H.rf w (none, .heap q o) b) : X.Of (kernel j r') w := by
  obtain ⟨g1, g2, g3, g4⟩ := X.ha.wf.rf_wf w _ b hf
  have nab : a ≠ b := by rintro rfl; exact nb wa
  have room {e : X.E} {j r} (hr : r < 8) (he : X.Of (kernel j r) e) : ∃ κ, ∃ h : Setup ⟨S, κ⟩ C, κ.val = kernel j r ∧ X.Of κ.val e ∧ Rooms (X.at (k := ⟨S, κ⟩) h) ∧ Uses (X.at (k := ⟨S, κ⟩) h) := by
    obtain ⟨κ, hκ⟩ := he.fin
    have h := X.ksetup hκ hr
    have b : Begun (X.at (k := ⟨S, κ⟩) h) := ⟨e, mine_iff.2 (hκ ▸ he)⟩
    exact ⟨κ, h, hκ, hκ ▸ he, R κ h b, U κ h b⟩
  obtain ⟨κa, sa, ka, oa, Ra, Ua⟩ := room hr ha
  obtain ⟨κb, sb, kb, ob, Rb, Ub⟩ := room hq hb
  by_cases iw : X.H.IsInit w
  · exact (X.ha.no_read_init hf iw wa la ha.not_init nab hab).elim
  obtain ⟨n, hn⟩ := of_some iw
  obtain ⟨-, -, i, r, rfl | rfl⟩ := of_cases hn
  · obtain ⟨-, h2, h3⟩ := writer_region r.isLt hn g1 g3
    unfold At.sharedInner at h3; omega
  · obtain ⟨κw, sw, kw, ow, Rw, Uw⟩ := room r.isLt hn
    rcases Nat.lt_trichotomy i j with lt | rfl | lt
    · have c := (results_stores L (q := ⟨q, hq⟩) kw r.isLt ka hr Rw Ra ow g1 oa wa h1 g3 la).1 lt
      have ne : w ≠ a := ne_of hn ha (by have := r.isLt; unfold kernel; omega)
      exact (X.ha.no_read_overwritten hf wa la ne.symm nab hab (co_of c g1 wa g3 la ne)).elim
    · rwa [← (results_stores L (q := ⟨q, hq⟩) kw r.isLt ka hr Rw Ra ow g1 oa wa h1 g3 la).2 rfl]
    · exact (X.ha.not_cause_rf hf ((results_order L kw r.isLt kb hq Rw Rb Ub ow g1 ob nb (.inl g2) h1 g3 g4 (by rintro rfl; rw [kw] at kb; have := r.isLt; unfold kernel at kb; omega)).2 lt)).elim

/-! ## A word to which the launch adds once -/

/-- **What a word holds after the launch's one add to it**, where nothing else of its stores. -/
theorem ends_of_add {κ : Fin S.launches.length} (U : X.Each Uses) (h : Setup ⟨S, κ⟩ C) {v n m : Nat} {sc : Scope} (O : Stands (X.at (k := ⟨S, κ⟩) h) o n v) (hv : v < 256 ^ n) (ho : ∀ b < n, ¬Shared (o + b)) (ha : (X.at (k := ⟨S, κ⟩) h).Mine a)
    (A : Adds X.H sc (wordAt (⟨S, κ⟩ : Job).r o n) m a) (sole : ∀ x, (X.at (k := ⟨S, κ⟩) h).Mine x → X.H.Writes x → ∀ b < n, X.H.In x (none, .heap (⟨S, κ⟩ : Job).r (o + b)) → x = a) : Ends (X.at (k := ⟨S, κ⟩) h) o n ((v + m) % 256 ^ n) := by
  obtain ⟨-, fa⟩ := adds_scope A
  have ra : X.H.Reads a ∧ X.H.Writes a := by
    obtain ⟨_, _, _, _, _, _, _, e, -⟩ := A
    exact ⟨by simp [Exec.Reads, acc?, e, Op.mapR, Op.reads], by unfold Exec.Writes; rw [e]; simp [acc?, e, Op.mapR, Op.writes]⟩
  have hr : (⟨S, κ⟩ : Job).r < 8 := h.gpu
  have la b (hb : b < n) : X.H.In a (none, .heap (⟨S, κ⟩ : Job).r (o + b)) := by rw [Exec.In, fa]; exact mem_word.2 ⟨b, hb, rfl⟩
  have oa := mine_iff.1 ha
  have hk := h.number
  have hkc := kernel_call (j := (⟨S, κ⟩ : Job).j) hr
  have src b (hb : b < n) : ∃ z, LeavesAt X z (none, .heap (⟨S, κ⟩ : Job).r (o + b)) (v / 256 ^ b % 256) ∧ X.H.rf z (none, .heap (⟨S, κ⟩ : Job).r (o + b)) a := by
    obtain ⟨z, hz⟩ := O b hb
    obtain ⟨w, hw⟩ := X.ha.wf.rf_total a _ ra.1 (la b hb)
    obtain ⟨g1, -, g3, -⟩ := X.ha.wf.rf_wf w _ a hw
    obtain ⟨pa, ta, -⟩ := (U κ h ⟨a, ha⟩).plain ha (.inl ra.1) (la b hb)
    have key : w = z := by
      have pw : ∀ w, X.H.Writes w → X.H.In w (none, .heap (⟨S, κ⟩ : Job).r (o + b)) → X.H.IsInit w ∨ X.H.Plain w := fun w hw hl => (mine_only U hr (ho b hb) w hw hl).imp_right fun ⟨i, hi⟩ => by
        obtain ⟨κ', hκ'⟩ := hi.fin
        have mw := (mine_iff (h := X.ksetup hκ' hr)).2 (hκ' ▸ hi)
        exact ((U κ' _ ⟨w, mw⟩).plain mw (.inr hw) hl).1
      have ne : a ≠ z := by
        rintro rfl
        rcases hz.old with i | ⟨n', a', -, d⟩
        · exact oa.not_init i
        · have := oa.unique a'; subst this; rw [hk, hkc.1] at d; omega
      rcases hz.read_after hw ne (hz.seen oa (by rw [hk]; exact hkc.2) (by rw [hk, hkc.1]) (no_start (la b hb)) pa ta) with e | ⟨n', a', c, d⟩
      · exact e
      exfalso
      have iw := a'.not_init
      obtain ⟨i, hi⟩ := (mine_only U hr (ho b hb) w g1 g3).resolve_left iw
      obtain rfl := a'.unique hi
      rw [(kernel_call hr).1] at d
      rcases Nat.lt_or_eq_of_le d with lt | e
      · exact X.ha.not_cause_rf hw (Run.cause oa a' (by rw [hk]; exact earlier hr lt) (no_start g3) ((pw w g1 g3).resolve_left iw) g1.proxy_ne)
      · have := sole w (mine_iff.2 (by rw [hk, e]; exact a')) g1 b hb g3
        subst this; exact X.ha.rf_self hw iw
    exact ⟨w, key ▸ hz.leaves, hw⟩
  obtain ⟨N, hN⟩ := (X.ha.wf.rv_wf a ra.1).number fun w l hw => by
    obtain ⟨-, -, -, g4⟩ := X.ha.wf.rf_wf w l a hw
    rw [Exec.In, fa] at g4
    obtain ⟨b, hb, rfl⟩ := mem_word.1 g4
    obtain ⟨z, hz, hf⟩ := src b hb
    obtain rfl := X.ha.wf.rf_unique _ _ _ _ hw hf
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hz.2.1
    have := hz.2.2 j hj
    cases hv : X.H.wv w <;> rw [hv] at this <;> first | rfl | cases this
  have lt : N < 256 ^ n := by
    have := X.ha.rv_num_lt ra.1 hN
    rw [fa, show (wordAt (⟨S, κ⟩ : Job).r o n).map (fun l => (X.H.space l).bits) = List.replicate n 8 from List.eq_replicate_iff.2 ⟨by simp [word_length], fun b hb => by obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hb; exact space_word l hl⟩, List.sum_replicate, smul_eq_mul, Nat.mul_comm, pow_mul] at this
    exact this
  have hNv : N = v := by
    rw [digits_eq (V := v) lt fun b hb => ?_, Nat.mod_eq_of_lt hv]
    obtain ⟨z, hz, hf⟩ := src b hb
    exact hz.read (space_word _ (mem_word.2 ⟨b, hb, rfl⟩)) hf hN (by rw [fa, wordAt, List.getElem?_map, List.getElem?_range hb]; rfl)
  subst hNv
  have wv := A.leaves hN
  rw [word_length, pow_mul] at wv
  refine fun b hb => ⟨a, ha, ⟨ra.2, la b hb, fun i hi => ?_⟩, fun w mw hw hl => .inl (sole w mw hw b hb hl)⟩
  obtain ⟨hi, e⟩ := word_get (fa ▸ hi)
  obtain rfl : i = b := by have e := (Prod.mk.inj e).2; injection e with _ e; omega
  change (X.H.wv a).part 8 i = _
  rw [wv, part_eight]; rfl

end Run

/-! ## The same, for a launch looked at by itself -/
namespace World
variable {k : Job} {C : Calls} {W : World k C} {e : W.E}

/-- **What a kernel loads of its own rows' experts, behind its wait for the writer** (306, 453, 5842), is the contract's. It rests on `Uses` alone. -/
theorem expert_own (U : W.X.Each Uses) (me : W.Mine e) (re : W.H.Reads e) (tx : W.H.proxy e ≠ .texture) (hw : PastWait W e) {x p n : Nat} (hx : x < k.rows) (hp : p < 6) (hn : n ≤ 8) (hf : W.H.fp e = wordAt k.r (At.expert + 8 * (6 * x + p)) n) :
    W.H.rv e = .num (C.expert k.j k.r x p % 256 ^ n) := by
  obtain ⟨w, t, i, j, hw, l⟩ := hw
  exact (Run.token_own U W.set.gpu (mine_of me) re tx (t := k.th t) W.set.number hw l).expert re W.set.gpu W.set.rows hx hp hn hf

/-- **Every load of the tokens that `Rooms` lets a kernel make reads what the writer of that rank copied for this call.** -/
theorem copied (U : W.X.Each Uses) (L : W.X.Lone) (F : W.X.Fenced) (R : Rooms W) (me : W.Mine e) (re : W.H.Reads e) {q : Nat} (hq : q < 8) : W.X.Copied k.j q e := by
  intro o hl ho
  obtain ⟨-, -, tx, ⟨rfl, w, t, i, j, hw, l⟩ | ⟨d, x, p, hd, hp, hb, hv⟩⟩ := R.tokens me (.inl re) hq (Nat.le_add_right _ _) (by unfold At.token At.sharedInner at *; omega) hl
  · exact Run.token_own U W.set.gpu (mine_of me) re tx (t := k.th t) W.set.number hw l o hl ho
  · exact Run.token_peer L F U W.set.gpu (q := ⟨q, hq⟩) (mine_of me) tx hp hb hv o hl ho
end World
end Lachesis.MegaMoeEightGpus
