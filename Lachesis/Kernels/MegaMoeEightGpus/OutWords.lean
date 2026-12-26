import Kernels.MegaMoeEightGpus.BetweenSafe
import Kernels.MegaMoeEightGpus.BetweenData
import Kernels.MegaMoeEightGpus.Layer

/-!
# What a run that has ended leaves in the ranks' buffers (`Output.words`)

The words of a rank alone are as its calls leave them, one after another (`Opening`). What ranks add up for one another is settled once all have left; what they write for one another each call has cleared. And every byte is a number. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec World
namespace Run
variable {S : Launches} {C : Calls} {X : Run S C}

/-- `z` is the last write of byte `l`. -/
def LastAt (X : Run S C) (z : X.E) (l : Loc) : Prop := X.H.Writes z ∧ X.H.In z l ∧ ∀ w, X.H.Writes w → X.H.In w l → ¬X.H.co z w
/-- **The run leaves `v` at byte `o` of memory `m`**: its last write does. -/
def Final (X : Run S C) (m o v : Nat) : Prop := ∀ z, X.LastAt z (none, .heap m o) → LeavesAt X z (none, .heap m o) v

theorem some_last (X : Run S C) (l : Loc) : ∃ z, X.LastAt z l := by
  classical
  obtain ⟨i, hi⟩ := X.inits l
  have hin : X.H.In i l := by simp [Exec.In, Exec.fp, hi]
  have hf : Set.Finite {e | ¬X.H.IsInit e ∧ X.H.Writes e ∧ X.H.In e l} := X.fin.subset fun e h => h.1
  obtain ⟨w, h1, h2, h3⟩ := Exec.last_write (l := l) (A := hf.toFinset) X.ha (fun w hw hl => by
    by_cases h : X.H.IsInit w
    · exact .inl h
    · exact .inr (hf.mem_toFinset.2 ⟨h, hw, hl⟩)) (fun a ha => (hf.mem_toFinset.1 ha).2) ⟨l, _, hi⟩ hin
  exact ⟨w, h1, h2, h3⟩

theorem leaves_final {m off n v : Nat} (h : ∀ b < n, X.Final m (off + b) (v / 256 ^ b % 256)) : Leaves X.H m off n v := by
  intro b hb
  obtain ⟨z, hz⟩ := X.some_last (none, .heap m (off + b))
  obtain ⟨h1, h2, h3⟩ := h b hb z hz
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h2
  have h4 := h3 i hi
  obtain ⟨y, hy⟩ : ∃ y, X.H.wv z = .num y := by cases hv : X.H.wv z <;> rw [hv] at h4 <;> first | exact ⟨_, rfl⟩ | cases h4
  rw [hy] at h4
  simp only [Val.part, Option.some.injEq] at h4
  exact ⟨z, i, y, ⟨h1, h2, fun e' _ hco => hz.2.2 e' (X.ha.wf.co_wf _ _ hco).2.1 ‹_› hco⟩, hi, hy, by rw [h4]; simp [bits, pow_mul]⟩

/-- The number of calls. -/
theorem callOf_lt {n : Nat} {e : X.E} (h : X.Of n e) : callOf n < C.rows.length := by
  obtain ⟨κ, rfl⟩ := h.fin; exact (X.launches κ).1

/-- **What the call after the last would find stands at the end.** -/
theorem _root_.Lachesis.MegaMoeEightGpus.Opening.final {r o v : Nat} {z : X.E} (h : Opening X C.rows.length r (none, .heap r o) v z) : X.Final r o v := fun w hw => by
  rcases h.last w hw.1 hw.2.1 with rfl | hc | ⟨n, hn, -, hj⟩
  · exact h.leaves
  · exact (hw.2.2 z h.leaves.1 h.leaves.2.1 hc).elim
  · have := callOf_lt hn; omega

/-- A byte that no launch writes keeps what it had. -/
theorem final_init {m off n v b : Nat} (h : Starts S m off n v) (hb : b < n) (no : ∀ w, X.H.Writes w → X.H.In w (none, .heap m (off + b)) → X.H.IsInit w) : X.Final m (off + b) (v / 256 ^ b % 256) := fun z hz => by
  have hi := no z hz.1 hz.2.1
  have h1 := X.starts_byte h hb hi hz.2.1
  obtain ⟨l, a, e⟩ := hi
  refine ⟨hz.1, hz.2.1, fun i h2 => ?_⟩
  have h3 : i = 0 := by
    simp only [Exec.fp, e] at h2
    have := (List.getElem?_eq_some_iff.1 h2).1
    simpa using this
  rw [h1, h3]; simp [Val.part, bits, pow_mul]

/-- **A word that each call clears after all that is written to it** is 0 at the end. -/
theorem final_clear {m o : Nat} (hz : Starts S m o 1 0) (sites : ∀ w, X.H.Writes w → X.H.In w (none, .heap m o) → ¬X.H.IsInit w → LeavesAt X w (none, .heap m o) 0 ∨ ∃ z, X.H.Writes z ∧ X.H.In z (none, .heap m o) ∧ z ≠ w ∧ X.H.Cause w z) : X.Final m o 0 := fun w hw => by
  by_cases hi : X.H.IsInit w
  · have h1 := X.starts_byte (i := 0) hz Nat.one_pos hi hw.2.1
    obtain ⟨l, a, e⟩ := hi
    refine ⟨hw.1, hw.2.1, fun i h2 => ?_⟩
    have h3 : i = 0 := by
      simp only [Exec.fp, e] at h2
      have := (List.getElem?_eq_some_iff.1 h2).1
      simpa using this
    rw [h1, h3]; simp [Val.part, bits]
  · refine (sites w hw.1 hw.2.1 hi).resolve_right fun ⟨z, h1, h2, h3, h4⟩ => ?_
    exact hw.2.2 z h1 h2 (co_of h4 hw.1 h1 hw.2.1 h2 h3.symm)

/-! ## The words of a rank alone -/

/-- **What the call `j` leaves** at a private byte of its rank stands when it is over: its last write there, -/
theorem opening_ends {κ : Fin S.launches.length} (U : X.Each Uses) (h : Setup ⟨S, κ⟩ C) {j r o u v : Nat} (hk : κ.val = kernel j r) (hr : r < 8) (hs : ¬Shared o) {z0 : X.E} (O : Opening X j r (none, .heap r o) u z0)
    (E : ∃ z, (X.at (k := ⟨S, κ⟩) h).Mine z ∧ LeavesAt X z (none, .heap r o) v ∧ ∀ w, (X.at (k := ⟨S, κ⟩) h).Mine w → X.H.Writes w → X.H.In w (none, .heap r o) → w = z ∨ X.H.co w z) : ∃ z, Opening X (j + 1) r (none, .heap r o) v z := by
  obtain ⟨z, hm, hz, top⟩ := E
  have hm' : X.Of (kernel j r) z := hk ▸ mine_iff.1 hm
  have pz : X.H.Plain z := ((U κ h ⟨z, hm⟩).plain hm (.inr hz.1) hz.2.1).1
  refine ⟨z, O.after hz hm' (kernel_call hr).2 (kernel_call hr).1 pz fun w m hw hwl a _ c => ?_⟩
  rcases mine_only U hr hs w hw hwl with i | ⟨i, a'⟩
  · exact (a.not_init i).elim
  · obtain rfl := a.unique a'
    obtain rfl : i = j := (kernel_call hr).1.symm.trans c
    exact top w ((mine_iff (h := h)).2 (hk ▸ a)) hw hwl
/-- or what was there, if it wrote nothing. -/
theorem opening_zero {κ : Fin S.launches.length} (U : X.Each Uses) (h : Setup ⟨S, κ⟩ C) {j r o : Nat} (hk : κ.val = kernel j r) (hr : r < 8) (hs : ¬Shared o) {z0 : X.E} (O : Opening X j r (none, .heap r o) 0 z0) (E : Zeroed (X.at (k := ⟨S, κ⟩) h) o) : ∃ z, Opening X (j + 1) r (none, .heap r o) 0 z := by
  have hl : buf ⟨S, κ⟩ o = (none, .heap r o) := by unfold buf bufOf; rw [(job_kernel hk hr).2]
  rcases E with no | E
  · refine ⟨z0, O.keep fun w n hw hwl a _ c => ?_⟩
    rcases mine_only U hr hs w hw hwl with i | ⟨i, a'⟩
    · exact a.not_init i
    · obtain rfl := a.unique a'
      obtain rfl : i = j := (kernel_call hr).1.symm.trans c
      exact no w ((mine_iff (h := h)).2 (hk ▸ a)) hw (by rw [hl]; exact hwl)
  · obtain ⟨z, h1, h2, h3⟩ := E 0 Nat.one_pos
    rw [Nat.add_zero, hl] at h2 h3
    exact opening_ends U h hk hr hs O ⟨z, h1, by simp only [Nat.zero_div, Nat.zero_mod] at h2; exact h2, h3⟩

/-- **What the words at the end rest on**: every kernel is over, and what the parts show of the calls. -/
structure Ended_ (X : Run S C) : Prop where
  uses : X.Each Uses
  rooms : X.Each Rooms
  lone : X.Lone
  counts : X.Posted (counts C)
  slots : X.Posted (slots C)
  opened : X.Each Opened
  closes : ∀ (κ : Fin S.launches.length) (h : Setup ⟨S, κ⟩ C), Closes (X.at (k := ⟨S, κ⟩) h)
  clears : ∀ (κ : Fin S.launches.length) (h : Setup ⟨S, κ⟩ C), Clears (X.at (k := ⟨S, κ⟩) h)
  ended : ∀ (κ : Fin S.launches.length) (h : Setup ⟨S, κ⟩ C), Over (X.at (k := ⟨S, κ⟩) h)

variable (E : Ended_ X)
include E

/-- The last call's kernel on a rank. -/
theorem last_kernel {r : Nat} (hr : r < 8) : ∃ (κ : Fin S.launches.length) (j : Nat) (h : Setup ⟨S, κ⟩ C), κ.val = kernel j r ∧ C.rows.length = j + 1 ∧ Opened (X.at (k := ⟨S, κ⟩) h) := by
  obtain ⟨_, hC, -⟩ := X.hosted
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show C.rows.length ≠ 0 by have := hC.calls.1; simpa [List.length_eq_zero_iff] using this)
  have lt : kernel j r < S.launches.length := by rw [hC.calls.2, hj]; unfold kernel; omega
  have h := X.ksetup (κ := ⟨_, lt⟩) rfl hr
  refine ⟨⟨_, lt⟩, j, h, rfl, hj, E.opened _ h ?_⟩
  obtain ⟨t⟩ := X.a_thread ⟨_, lt⟩
  obtain ⟨x, n, q, hx⟩ := E.ended _ h t
  exact ⟨x, mine_iff.2 (.own hx)⟩

/-- **The grid's words and the count of calls**, at the end. -/
theorem final_head {r : Nat} (hr : r < 8) {o v : Nat} (h : (o, v) ∈ [(0, 2 ^ 31 * ((C.before + C.rows.length) % 2)), (4, 2 ^ 31 * ((C.before + C.rows.length) % 2)), (16, (C.before + C.rows.length) % 2 ^ 32)]) : ∀ b < 4, X.Final r (o + b) (v / 256 ^ b % 256) := fun b hb => by
  obtain ⟨κ, j, hs, hk, hj, O⟩ := last_kernel E hr
  have c := E.closes κ hs
  obtain ⟨e1, e2⟩ := job_kernel hk hr
  have key : ∀ {o u v}, o < 20 → o + 4 ≤ 20 → Stands (X.at (k := ⟨S, κ⟩) hs) o 4 u → Ends (X.at (k := ⟨S, κ⟩) hs) o 4 v → X.Final r (o + b) (v / 256 ^ b % 256) := fun {o u v} ho ho' h1 h2 => by
    obtain ⟨z0, hz0⟩ := (stands_iff hk hr).1 h1 b hb
    obtain ⟨z, g1, g2, g3⟩ := h2 b hb
    rw [show buf ⟨S, κ⟩ (o + b) = (none, .heap r (o + b)) by unfold buf bufOf; rw [e2]] at g2 g3
    obtain ⟨z', hz'⟩ := opening_ends E.uses hs hk hr (private_ (by omega)) hz0 ⟨z, g1, g2, g3⟩
    rw [← hj] at hz'; exact hz'.final
  have hc : C.before + ((⟨S, κ⟩ : Job).j + 1) = C.before + C.rows.length := by rw [e1, hj]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key (by decide) (by decide) O.grid (hc ▸ c.grid)
  · exact key (by decide) (by decide) O.grid' (hc ▸ c.grid')
  · exact key (by decide) (by decide) O.calls (hc ▸ c.calls)

/-- The other private words are zeros. -/
theorem final_private {r o : Nat} (hr : r < 8) (ho : 28 ≤ o ∧ o < 128 ∨ 768 ≤ o ∧ o < 17152 ∨ 37632 ≤ o ∧ o < 21140224) : X.Final r o 0 := by
  obtain ⟨κ, j, hs, hk, hj, O⟩ := last_kernel E hr
  have hz : Zeroed (X.at (k := ⟨S, κ⟩) hs) o := by
    by_cases h : 768 ≤ o ∧ o < 3840
    · exact (E.closes κ hs).counts o h
    · exact E.clears κ hs o (by omega)
  obtain ⟨z0, hz0⟩ := (stands_iff hk hr).1 (O.zeros o (by omega) (by omega)) 0 Nat.one_pos
  obtain ⟨z', hz'⟩ := opening_zero E.uses hs hk hr (private_ (by omega)) (by simpa using hz0) hz
  rw [← hj] at hz'; exact hz'.final

omit E in
/-- What the launches write of a buffer's words: a kernel, in its own what `Rooms.rest` says, in another's what ranks share. -/
theorem word_writes (R : X.Each Rooms) {w : X.E} {r o : Nat} (hr : r < 8) (ho : o < At.words) (hw : X.H.Writes w) (hl : X.H.In w (none, .heap r o)) (hi : ¬X.H.IsInit w) : Shared o ∨ o < 20 ∨ 28 ≤ o ∧ o < 60 ∨ 768 ≤ o ∧ o < 3840 ∨ 37632 ≤ o ∧ o < 40192 ∨ 4231936 ≤ o ∧ o < 4234496 ∨ 8426240 ≤ o ∧ o < 8431360 ∨ 16814848 ≤ o ∧ o < 16817408 ∨ 21009152 ≤ o ∧ o < 21013472 := by
  obtain ⟨n, hn⟩ := of_some hi
  obtain ⟨κ, hκ, j, q, rfl | rfl⟩ := of_cases hn
  · obtain ⟨-, h1, h2⟩ := writer_region q.isLt hn hw hl
    unfold At.words At.token at *; omega
  · have h := X.ksetup hκ q.isLt
    have hM := (mine_iff (h := h)).2 (hκ ▸ hn)
    have Rk := R κ h ⟨w, hM⟩
    rcases (Rk.abroad hM (.inr hw) hr hl).2 with rfl | hs
    · have := Rk.rest hM (.inr hw) hl
      unfold At.words at ho
      rcases this with h | h
      exacts [.inl h, .inr (by omega)]
    · exact .inl hs

/-- **And whatever nobody ever writes**. -/
theorem final_never {r o : Nat} (hr : r < 8) (ho : 192 ≤ o ∧ o < 768 ∨ 20224 ≤ o ∧ o < 33536 ∨ 33920 ≤ o ∧ o < 37632 ∨ 47682304 ≤ o ∧ o < At.words) : X.Final r o 0 := by
  have h1 : o < At.words := by unfold At.words at *; omega
  have := final_init (X := X) (b := 0) (X.zeros hr (n := 1) (off := o) (by omega) (by omega)) Nat.one_pos fun w hw hl => by
    by_contra hi
    have := word_writes E.rooms hr h1 hw hl hi
    unfold Shared At.token At.sharedInner At.words at *; omega
  simpa using this

/-! ## The words that ranks write for one another -/

theorem all_left {j : Nat} (hj : j < C.rows.length) (s d : Fin 8) : ∃ a, X.ranks.leave j s d a := by
  obtain ⟨_, hC, -⟩ := X.hosted
  have lt : kernel j d < S.launches.length := by rw [hC.calls.2]; unfold kernel; omega
  have h := X.ksetup (κ := ⟨_, lt⟩) rfl d.isLt
  obtain ⟨w, hw⟩ := E.lone.ended lt fun t ht => by
    obtain ⟨κ', t⟩ := t
    obtain rfl : κ' = ⟨_, lt⟩ := Fin.ext ht
    exact E.ended _ h t
  obtain ⟨b, hb, -⟩ := E.lone.passed (s := s) hw
  exact ⟨b, hb⟩
/-- A letter's word is cleared. -/
theorem final_letter {κ : Type} {P : Post κ} (V : X.Posted P) (F : P.Fit X) {w : κ} {b : Nat} (hb : b < P.n) : X.Final (P.to_ w) (P.off w + b) 0 := by
  obtain ⟨h1, h2⟩ := F.low w
  have G := V.good F
  have hin : (none, .heap (P.to_ w).val (P.off w + b)) ∈ (X.letters P).fp w := mem_word.2 ⟨b, hb, rfl⟩
  refine final_clear (X.zeros (P.to_ w).isLt (by omega) (by omega)) fun x hx hl hi => ?_
  rcases G.writes hin hx hl with ⟨h, -⟩ | ⟨j, h⟩ | ⟨j, h⟩
  · exact (hi h).elim
  · right
    have hu := (G.puts h).2.1
    have hj : j < C.rows.length := by
      have := callOf_lt h.1.of
      rwa [(kernel_call (P.from_ w).isLt).1] at this
    obtain ⟨a, ha⟩ := all_left E hj (P.to_ w) 0
    obtain ⟨⟨z, hz⟩, -⟩ := G.cleared hu ha
    have hzx : ¬(X.letters P).clear w j x := fun h' => by
      obtain ⟨-, v, -, _, _, _, _, e1, -⟩ := h
      obtain ⟨-, _, _, _, _, e2, -⟩ := h'
      rw [e1] at e2; cases (Event.own.inj e2).2.2.2
    obtain ⟨⟨_, _, _, _, ez, fz⟩, -⟩ := G.clears hz
    refine ⟨z, by simp [Exec.Writes, Exec.acc?, ez, Op.writes, Op.mapR], by rw [Exec.In, fz]; exact hin, fun e => hzx (e ▸ hz), ?_⟩
    exact G.before E.lone.kept E.lone.alone X.ha E.lone.good (.inl h) hz (.inl ⟨rfl, hzx⟩) (G.generic (.inr (.inr hz))).1
  · left
    obtain ⟨⟨_, _, _, _, ez, fz⟩, -⟩ := G.clears h
    exact ⟨hx, hl, fun i _ => by simp [Exec.wv, Exec.acc?, ez, Op.mapR, Val.part, bits]⟩

omit E in
theorem if_congr_not {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ ¬q) : (if p then 0 else 8) = if q then 8 else 0 := by
  by_cases hq : q
  · rw [ite_eq_right (fun hp => h.1 hp hq), ite_eq_left hq]
  · rw [ite_eq_left (h.2 hq), ite_eq_right hq]
omit E in
/-- **A word to which all ranks add holds its last round**, byte by byte. -/
theorem last_round (L : X.Lone) (ω : Ranks.Word 8 (Fin 48) (Fin 2)) (n : Nat) (hne : ((X.ranks.board.tally X.fin).add ω n).Nonempty ∨ ∃ e' z, n = e' + 1 ∧ (X.ranks.board.tally X.fin).wipe ω e' z)
    (none_ : ∀ m x, (X.ranks.board.tally X.fin).Use ω m x → m ≤ 2 * n) {l : Loc} (hl : l ∈ words ω) {z : X.E} (hz : X.LastAt z l) :
    X.H.fp z = words ω ∧ X.H.wv z = .num ((X.ranks.board.tally X.fin).sum ω n ((X.ranks.board.tally X.fin).add ω n)) := by
  have G := L.good
  obtain ⟨c, -, hcw, hcf, -, hwv, last⟩ := G.leaves X.ha X.fin hne fun _ _ _ _ _ _ _ hr _ => G.told X.ha X.fin hr
  have ef : (X.ranks.board.tally X.fin).fp ω = words ω := board_fp ω
  rw [ef] at hcf last
  by_cases hzc : z = c
  · exact hzc ▸ ⟨hcf, hwv⟩
  · refine (hz.2.2 c hcw (by rw [Exec.In, hcf]; exact hl) (last z l hl hz.1 hz.2.1 ((G.writes ω z l (by rw [ef]; exact hl) hz.1 hz.2.1).imp_right fun hb => ?_) hzc)).elim
    rcases hb with ⟨e', hb⟩ | ⟨e', hb⟩
    exacts [⟨_, none_ _ z (.inl ⟨e', rfl, .inl hb⟩), .inl ⟨e', rfl, .inl hb⟩⟩, ⟨_, none_ _ z (.inr ⟨e', rfl, hb⟩), .inr ⟨e', rfl, hb⟩⟩]
omit E in
theorem act_lt {j r : Nat} {x : X.E} (hr : r < 8) (h : X.Act j r x) : j < C.rows.length := by
  have := callOf_lt h.of
  rwa [(kernel_call hr).1] at this
omit E in
theorem word_final {m o n v b : Nat} {z : X.E} (hz : X.LastAt z (none, .heap m (o + b))) (hf : X.H.fp z = wordAt m o n) (hv : X.H.wv z = .num v) (h8 : v % 2 ^ (8 * n) = v) : LeavesAt X z (none, .heap m (o + b)) (v / 256 ^ b % 256) := by
  refine ⟨hz.1, hz.2.1, fun i hi => ?_⟩
  rw [hf] at hi
  obtain ⟨-, h⟩ := word_get hi
  obtain rfl : b = i := by simpa using h
  rw [hv]; simp [Val.part, bits, pow_mul]

omit E in
theorem use_act {ω : Ranks.Word 8 (Fin 48) (Fin 2)} {n : Nat} {x : X.E} (L : X.Lone) (h : (X.ranks.board.tally X.fin).Use ω n x) : (∃ e, n = 2 * e ∧ X.ranks.board.Uses ω e x) ∨ ∃ d e i, ω = .total d e ∧ n = 2 * i + 1 ∧ X.Act i d x := by
  rcases h with ⟨i, rfl, h⟩ | ⟨i, rfl, h⟩
  · exact .inl ⟨i, rfl, h.imp_left (L.kept.mem_add X.fin).1⟩
  · cases ω with
    | total d e => exact .inr ⟨d, e, i, rfl, rfl, h.1⟩
    | _ => exact h.elim

/-- The ranks' sums are zeros: each call has cleared them. -/
theorem final_total (d : Fin 8) (e : Fin 48) {b : Nat} (hb : b < 8) : X.Final d (At.sum e + b) 0 := fun z hz => by
  obtain ⟨_, j, -, -, hj, -⟩ := last_kernel E d.isLt
  obtain ⟨a, ha⟩ := all_left E (j := j) (by omega) d 0
  obtain ⟨w, hw⟩ := (E.lone.cleared ha e).1
  have hl : (none, .heap d.val (At.sum e + b)) ∈ words (.total d e) := mem_word.2 ⟨b, hb, rfl⟩
  have use : ∀ m x, (X.ranks.board.tally X.fin).Use (.total d e) m x → m ≤ 2 * j + 1 := fun m x h => by
    replace h := use_act E.lone h
    rcases h with ⟨i, rfl, h⟩ | ⟨d', _, i, -, rfl, h⟩
    · have hi : ∃ r : Fin 8, X.Act i r x := by
        rcases h with ⟨s, h⟩ | h | h
        exacts [⟨s, h.1⟩, ⟨d, h.1⟩, ⟨d, h.1⟩]
      obtain ⟨r, hr⟩ := hi
      have := act_lt r.isLt hr; omega
    · have := act_lt d'.isLt h; omega
  have no : (X.ranks.board.tally X.fin).add (.total d e) (j + 1) = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
    have := use _ x (.inl ⟨j + 1, rfl, .inl hx⟩); omega
  obtain ⟨h1, h2⟩ := last_round E.lone (.total d e) (j + 1) (.inr ⟨j, w, rfl, hw⟩) (fun m x h => by have := use m x h; omega) hl hz
  have h3 : X.H.wv z = .num 0 := by
    rw [h2, no]; simp [Tally.sum, Board.tally, Ranks.board]
  simpa using word_final hz h1 h3 rfl

/-- What a rank owed it was given back. -/
theorem final_ready (d s : Fin 8) {b : Nat} (hb : b < 8) : X.Final d (At.back s + b) 0 := fun z hz => by
  obtain ⟨_, j, -, -, hj, -⟩ := last_kernel E d.isLt
  obtain ⟨a, ha⟩ := all_left E (j := j) (by omega) d 0
  obtain ⟨a', ha'⟩ := all_left E (j := j) (by omega) s 0
  have hl : (none, .heap d.val (At.back s + b)) ∈ words (.ready d s) := mem_word.2 ⟨b, hb, rfl⟩
  have h0 : ∃ x, X.ranks.board.part (.ready d s) j false x := E.lone.opened ha s
  have h1 : ∃ x, X.ranks.board.part (.ready d s) j true x := (E.lone.finished ha' d).imp fun _ h => h.1
  have full : X.ranks.board.full (.ready d s) j ((X.ranks.board.tally X.fin).add (.ready d s) j) := fun p => by
    obtain ⟨x, hx⟩ : ∃ x, X.ranks.board.part (.ready d s) j p x := by cases p; exacts [h0, h1]
    exact ⟨x, (E.lone.kept.mem_add X.fin).2 ⟨p, hx⟩, hx⟩
  obtain ⟨x, hx⟩ := h0
  obtain ⟨h1, h2⟩ := last_round E.lone (.ready d s) j (.inl ⟨x, (E.lone.kept.mem_add X.fin).2 ⟨_, hx⟩⟩) (fun m x h => by
    replace h := use_act E.lone h
    rcases h with ⟨i, rfl, h⟩ | ⟨_, _, i, h, -⟩
    · have hi : ∃ r : Fin 8, X.Act i r x := by
        rcases h with ⟨p, h⟩ | h | h
        · cases p; exacts [⟨d, h.1⟩, ⟨s, h.1⟩]
        exacts [⟨d, h.1⟩, ⟨d, h.1⟩]
      obtain ⟨r, hr⟩ := hi
      have := act_lt r.isLt hr; omega
    · cases h) hl hz
  rw [E.lone.kept.whole_sum X.fin full] at h2
  have h3 : X.H.wv z = .num 0 := by
    rw [h2]; show Val.num ((0 + ∑ b : Bool, if b = true then 1 else 2 ^ 64 - 1) % 2 ^ (8 * (words (.ready d s)).length)) = _
    rw [show (words (.ready d s)).length = 8 from word_length]; simp
  simpa using word_final hz h1 h3 rfl

/-- **The barrier's two words**: the calls add 1 to one and to the other in turn, twice up and twice down. -/
theorem final_signal (d : Fin 8) (p : Fin 2) {b : Nat} (hb : b < 4) : X.Final d (At.signal p + b) ((if (C.before + C.rows.length + p.val * 3) % 4 = 1 ∨ (C.before + C.rows.length + p.val * 3) % 4 = 2 then 8 else 0) / 256 ^ b % 256) := by
  obtain ⟨_, J, -, -, hJ, -⟩ := last_kernel E d.isLt
  have hl : (none, .heap d.val (At.signal p + b)) ∈ words (.signal d p) := mem_word.2 ⟨b, hb, rfl⟩
  have use : ∀ m x, (X.ranks.board.tally X.fin).Use (.signal d p) m x → ∃ e, m = 2 * e ∧ 2 * e + (p.val + C.before) % 2 ≤ J := fun m x h => by
    replace h := use_act E.lone h
    rcases h with ⟨i, rfl, h⟩ | ⟨_, _, i, h, -⟩
    · have hi : ∃ r : Fin 8, X.Act (2 * i + (p.val + C.before) % 2) r x := by
        rcases h with ⟨s, h⟩ | h | h
        exacts [⟨s, h.1⟩, ⟨d, h.1⟩, ⟨d, h.1⟩]
      obtain ⟨r, hr⟩ := hi
      have := act_lt r.isLt hr; exact ⟨i, rfl, by omega⟩
    · cases h
  have hp := p.isLt
  by_cases h0 : (p.val + C.before) % 2 ≤ J
  · -- the last round
    obtain ⟨n, hn, hn'⟩ : ∃ n, 2 * n + (p.val + C.before) % 2 ≤ J ∧ J < 2 * (n + 1) + (p.val + C.before) % 2 := ⟨(J - (p.val + C.before) % 2) / 2, by omega, by omega⟩
    intro z hz
    have full : X.ranks.board.full (.signal d p) n ((X.ranks.board.tally X.fin).add (.signal d p) n) := fun s => by
      obtain ⟨x, hx⟩ := all_left E (j := 2 * n + (p.val + C.before) % 2) (by omega) s d
      have hx : X.ranks.board.part (.signal d p) n s x := hx
      exact ⟨x, (E.lone.kept.mem_add X.fin).2 ⟨s, hx⟩, hx⟩
    obtain ⟨x, hx, -⟩ := full (0 : Fin 8)
    obtain ⟨h1, h2⟩ := last_round E.lone (.signal d p) n (.inl ⟨x, hx⟩) (fun m x h => by obtain ⟨e, rfl, h⟩ := use m x h; omega) hl hz
    rw [E.lone.kept.whole_sum X.fin full] at h2
    have h3 : X.H.wv z = .num (if (C.before + C.rows.length + p.val * 3) % 4 = 1 ∨ (C.before + C.rows.length + p.val * 3) % 4 = 2 then 8 else 0) := by
      rw [h2]
      show Val.num (((if C.up (2 * n + (p.val + C.before) % 2) then 0 else 8) + ∑ _s : Fin 8, if C.up (2 * n + (p.val + C.before) % 2) then 1 else 2 ^ 32 - 1) % 2 ^ (8 * (words (.signal d p)).length)) = _
      rw [show (words (.signal d p)).length = 4 from word_length, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      obtain ⟨a, ha⟩ : ∃ a, C.before + (2 * n + (p.val + C.before) % 2) = 2 * a + p.val := ⟨(C.before + (2 * n + (p.val + C.before) % 2)) / 2, by omega⟩
      have key : C.up (2 * n + (p.val + C.before) % 2) ↔ a % 2 = 0 := by unfold Calls.up; rw [ha, show (2 * a + p.val) / 2 = a by omega]
      have hc : C.before + C.rows.length + p.val * 3 = 2 * a + 4 * p.val + 1 ∨ C.before + C.rows.length + p.val * 3 = 2 * a + 4 * p.val + 2 := by omega
      by_cases h : C.up (2 * n + (p.val + C.before) % 2)
      · rw [ite_eq_left (show (C.before + C.rows.length + p.val * 3) % 4 = 1 ∨ (C.before + C.rows.length + p.val * 3) % 4 = 2 by have := key.1 h; omega)]; simp [h]
      · rw [ite_eq_right (show ¬((C.before + C.rows.length + p.val * 3) % 4 = 1 ∨ (C.before + C.rows.length + p.val * 3) % 4 = 2) by have := mt key.2 h; omega)]; simp [h]
    exact word_final hz h1 h3 (by split <;> rfl)
  · -- one call, which used the other word
    have h := X.before_signal d.isLt p
    rw [show (if C.up (2 * 0 + (p.val + C.before) % 2) then 0 else 8) = (if (C.before + C.rows.length + p.val * 3) % 4 = 1 ∨ (C.before + C.rows.length + p.val * 3) % 4 = 2 then 8 else 0) from if_congr_not (by
      obtain ⟨a, ha⟩ : ∃ a, C.before + (2 * 0 + (p.val + C.before) % 2) = 2 * a + p.val := ⟨(C.before + (2 * 0 + (p.val + C.before) % 2)) / 2, by omega⟩
      have hc : C.before + C.rows.length + p.val * 3 = 2 * a + 4 * p.val := by omega
      unfold Calls.up; rw [ha, show (2 * a + p.val) / 2 = a by omega]; omega)] at h
    refine final_init h hb fun w hw hwl => ?_
    by_contra hi
    obtain ⟨m, hm⟩ := of_some hi
    obtain ⟨j, r, -, ⟨e, he⟩, h⟩ := E.lone.sites (ω := .signal d p) hm hw hl hwl
    have hj : X.Act j r w := by
      rcases h with h | ⟨rfl, h | h⟩
      exacts [h.1, h.1, h.1]
    have he : 2 * e + (p.val + C.before) % 2 = j := he
    have := act_lt r.isLt hj
    omega

/-! ## All together -/

/-- **The ranks' words stand as one more call finds them.** -/
theorem words_end {r : Nat} (hr : r < 8) : (∀ p ∈ after (C.before + C.rows.length), Leaves X.H r p.1 4 p.2) ∧ ∀ b, 28 ≤ b → b < At.words → Leaves X.H r b 1 0 := by
  constructor
  · rintro ⟨o, v⟩ hp
    refine leaves_final fun b hb => ?_
    simp only [after, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact final_head E hr (by simp) b hb
    · exact final_head E hr (by simp) b hb
    · exact final_head E hr (by simp) b hb
    · exact final_signal E ⟨r, hr⟩ 0 hb
    · have := final_signal E ⟨r, hr⟩ 1 hb
      rwa [show (if (C.before + C.rows.length + (1 : Fin 2).val * 3) % 4 = 1 ∨ (C.before + C.rows.length + (1 : Fin 2).val * 3) % 4 = 2 then 8 else 0) = (if (C.before + C.rows.length) % 4 = 2 ∨ (C.before + C.rows.length) % 4 = 3 then 8 else 0) by
        show (if (C.before + C.rows.length + 1 * 3) % 4 = 1 ∨ (C.before + C.rows.length + 1 * 3) % 4 = 2 then 8 else 0) = _
        split <;> split <;> omega] at this
  · intro b h1 h2
    refine leaves_final fun i hi => ?_
    obtain rfl : i = 0 := by omega
    show X.Final r b 0
    unfold At.words at h2
    by_cases c1 : 28 ≤ b ∧ b < 128 ∨ 768 ≤ b ∧ b < 17152 ∨ 37632 ≤ b ∧ b < 21140224
    · exact final_private E hr c1
    by_cases c2 : 192 ≤ b ∧ b < 768 ∨ 20224 ≤ b ∧ b < 33536 ∨ 33920 ≤ b ∧ b < 37632 ∨ 47682304 ≤ b ∧ b < At.words
    · exact final_never E hr c2
    unfold At.words at c2
    by_cases c3 : b < 192
    · have := final_ready E ⟨r, hr⟩ ⟨(b - 128) / 8, by omega⟩ (b := (b - 128) % 8) (by omega)
      rwa [show At.back ((b - 128) / 8) + (b - 128) % 8 = b by unfold At.back; omega] at this
    by_cases c4 : b < 20224
    · have := final_letter E E.counts (counts_fit X) (w := (⟨r, hr⟩, ⟨(b - 17152) / 64, by omega⟩, ⟨(b - 17152) % 64 / 8, by omega⟩)) (b := (b - 17152) % 8) (Nat.mod_lt _ (by decide))
      rwa [show (counts C).off _ + (b - 17152) % 8 = b by show 17152 + 64 * ((b - 17152) / 64) + 8 * ((b - 17152) % 64 / 8) + (b - 17152) % 8 = b; omega] at this
    by_cases c5 : b < 33920
    · have := final_total E ⟨r, hr⟩ ⟨(b - 33536) / 8, by omega⟩ (b := (b - 33536) % 8) (by omega)
      rwa [show At.sum ((b - 33536) / 8) + (b - 33536) % 8 = b by unfold At.sum; omega] at this
    · obtain ⟨m, hm⟩ : ∃ m, m = (b - 21140224) / 4 := ⟨_, rfl⟩
      have := final_letter E E.slots (slots_fit X) (w := (⟨r, hr⟩, ⟨m / 138240, by omega⟩, ⟨m % 138240 / 17280, by omega⟩, ⟨m % 17280, by omega⟩)) (b := (b - 21140224) % 4) (Nat.mod_lt _ (by decide))
      rwa [show (slots C).off _ + (b - 21140224) % 4 = b by show 21140224 + 4 * (138240 * (m / 138240) + 17280 * (m % 138240 / 17280) + m % 17280) + (b - 21140224) % 4 = b; omega] at this
end Run
end Lachesis.MegaMoeEightGpus
