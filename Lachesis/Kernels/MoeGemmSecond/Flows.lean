import Kernels.MoeGemmSecond.Values
import Proofs.Kit.Value.Registers.Trace
import Proofs.Kit.Warp.Lanes

/-! # What a thread stores is what it has loaded

Between a warp's loads and the store of what they brought no line branches in or out, so the store's registers are those that the loads set: of the warp that turns scales, as loaded; of the warps that store, two and two rounded to bf16.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring Flow

variable {k : KLaunch} {d : KDecoded}

/-- The halves of the store rounds: the line of the first load of cells, how many lines on the matrix store is, and the first registers of the loads and of what is stored. -/
def halves : List (Nat × Nat × Nat × Nat) := [(1147, 8, 916, 925), (1157, 8, 930, 939), (1193, 8, 957, 966), (1203, 8, 971, 980), (1241, 8, 1000, 1009), (1251, 8, 1014, 1023), (1288, 8, 1042, 1051), (1298, 8, 1056, 1065), (1336, 8, 1085, 1094), (1346, 8, 1099, 1108), (1383, 8, 1127, 1136), (1393, 8, 1141, 1150), (1431, 8, 1170, 1179), (1441, 8, 1184, 1193), (1479, 8, 1213, 1222), (1489, 12, 1227, 1239)]

/-- Where the warp that turns scales loads four words, how far apart the loads are, how many lines on the store is, and the first register: twice in each quarter of a tile. -/
def turns : List (Nat × Nat × Nat × Nat) := [(884, 3, 11, 705), (898, 3, 11, 717), (936, 3, 13, 749), (952, 3, 13, 763), (990, 1, 5, 795), (996, 1, 5, 799), (1018, 1, 5, 815), (1024, 1, 5, 819)]
def turnAt (z β : Nat) : Nat × Nat × Nat × Nat := turns.getD (2 * z + (β - 2)) (0, 0, 0, 0)

/-- A line within a stretch that is only entered from its top. -/
def within (q : Nat) : Bool := (turns.any fun a => a.1 < q && q ≤ a.1 + a.2.2.1) || halves.any fun a => a.1 < q && q ≤ a.1 + a.2.1

theorem only_down : ∀ p < 1536, ∀ q ∈ Warp.succs p (line p).1 (line p).2, within q = true → q = p + 1 := by
  have : ((List.range 1536).all fun p => (Warp.succs p (line p).1 (line p).2).all fun q => !within q || q == p + 1) = true := by decide +kernel
  intro p hp q hq hw
  have h := List.all_eq_true.1 (List.all_eq_true.1 this p (List.mem_range.2 hp)) q hq
  rw [hw] at h; simpa using h

/-- A line that leaves no record. -/
def mute : Instr Reg → Bool | .alu .. => true | _ => false

/-- A run's next state: the line that its step took, one that follows it, and the registers that the line does not write. -/
theorem next_line {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} (x : Tape e rs) (calm : ∀ r ∈ rs, r.fails = false) {i : Nat} (hi : i + 1 < rs.length) :
    ∃ g z, e.code[(x.st i).pc]? = some (g, z) ∧ (x.st (i + 1)).pc ∈ Warp.succs (x.st i).pc g z ∧ (Warp.isBranch z = false → (x.st (i + 1)).pc = (x.st i).pc + 1) ∧ ∀ d, d ∉ Instr.dsts z → (x.st (i + 1)).regs d = (x.st i).regs d := by
  have hr := List.getElem?_eq_getElem (show i < rs.length by omega)
  obtain ⟨g, z, h, hf⟩ := Warp.stepFacts (x.step hr)
  have hp := hf.pc (calm _ (List.mem_of_getElem? hr))
  have he : (x.st (i + 1)).pc ≠ e.code.length := by
    obtain ⟨_, _, hl, -⟩ := Warp.stepFacts (x.step (List.getElem?_eq_getElem hi))
    intro hpc
    simp [hpc] at hl
  exact ⟨g, z, h, (Warp.nextPc_mem hp).resolve_right he, fun hb => (Warp.nextPc_plain hb hp).resolve_right he, hf.regs⟩

section
variable {rs : List Rec} {t : Thread k} (h : Setup k d) (x : Tape (env k d t) rs) (calm : ∀ r ∈ rs, r.fails = false) {i p n : Nat}
include h calm

theorem at_line (hi : i < rs.length) : (x.st i).pc < 1536 ∧ (env k d t).code[(x.st i).pc]? = some (line (x.st i).pc) := by
  have hv := x.step (List.getElem?_eq_getElem hi)
  have hp : (x.st i).pc < 1536 := by
    unfold Valid at hv; split at hv
    · rename_i hc; have := (List.getElem?_eq_some_iff.1 hc).1; rwa [codeLen h] at this
    · exact hv.elim
  exact ⟨hp, h.code t (by rw [Nat.blt_eq]; exact hp)⟩

theorem mute_rec {r : Rec} (hr : rs[i]? = some r) (hm : (line (x.st i).pc).1 = none ∧ mute (line (x.st i).pc).2 = true) : r = ⟨[], []⟩ := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨hp, hc⟩ := at_line h x calm hi
  generalize line (x.st i).pc = l at hc hm
  obtain ⟨g, ins⟩ := l
  obtain ⟨rfl, h2⟩ := hm
  obtain ⟨_, _, hs⟩ := took hc rfl (x.step hr)
  cases ins <;> cases h2
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨_, _, _, _, h3, _⟩ := hs; exact h3.symm

/-- In a stretch the thread came down line by line. -/
theorem down (hi : i < rs.length) : ∀ n p, (x.st i).pc = p + n → (∀ m < n, within (p + m + 1) = true) → ∃ j, j + n = i ∧ ∀ m ≤ n, (x.st (j + m)).pc = p + m
  | 0, p, h1, _ => ⟨i, rfl, fun m hm => by cases Nat.le_zero.1 hm; exact h1⟩
  | n + 1, p, h1, h2 => by
    obtain ⟨j, rfl, hj⟩ := down hi n (p + 1) (by omega) (fun m hm => by have := h2 (m + 1) (by omega); rwa [show p + (m + 1) + 1 = p + 1 + m + 1 by omega] at this)
    have h0 : (x.st j).pc = p + 1 := hj 0 (by omega)
    rcases j with _ | j
    · rw [x.start] at h0; change 0 = p + 1 at h0; omega
    refine ⟨j, by omega, fun m hm => ?_⟩
    rcases m with _ | m
    · obtain ⟨g, z, hc, hs, -, -⟩ := next_line x calm (i := j) (by omega)
      obtain ⟨hp, hc'⟩ := at_line h x calm (i := j) (by omega)
      rw [hc'] at hc
      have e : line (x.st j).pc = (g, z) := Option.some.inj hc
      have := only_down _ hp (p + 1) (by rw [e, ← h0]; exact hs) (h2 0 (by omega))
      change (x.st j).pc = p; omega
    · rw [show j + (m + 1) = j + 1 + m by omega, hj m (by omega)]; omega

theorem kept {j n : Nat} (hl : j + n < rs.length) (hpc : ∀ m ≤ n, (x.st (j + m)).pc = p + m) {a : Nat} (hd : ∀ m < n, a ∉ Instr.dsts (line (p + m)).2) : (x.st (j + n)).regs a = (x.st j).regs a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨g, z, hc, -, -, hr⟩ := next_line x calm (i := j + n) (by omega)
    obtain ⟨-, hc'⟩ := at_line h x calm (i := j + n) (by omega)
    rw [hc'] at hc
    have e : line (x.st (j + n)).pc = (g, z) := Option.some.inj hc
    rw [hpc n (by omega)] at e
    rw [show j + (n + 1) = j + n + 1 by omega, hr a (by have := hd n (by omega); rwa [e] at this)]
    exact ih (by omega) (fun m hm => hpc m (by omega)) fun m hm => hd m (by omega)

/-- And goes on so where no line branches. -/
theorem onward {j : Nat} : ∀ n, j + n < rs.length → (x.st j).pc = p → (∀ m < n, Warp.isBranch (line (p + m)).2 = false) → ∀ m ≤ n, (x.st (j + m)).pc = p + m
  | 0, _, h0, _, m, hm => by cases Nat.le_zero.1 hm; exact h0
  | n + 1, hl, h0, hb, m, hm => by
    have ih := onward (j := j) n (by omega) h0 fun m hm => hb m (by omega)
    rcases Nat.lt_or_eq_of_le hm with h1 | rfl
    · exact ih m (by omega)
    obtain ⟨g, z, hc, -, h2, -⟩ := next_line x calm (i := j + n) (by omega)
    obtain ⟨-, hc'⟩ := at_line h x calm (i := j + n) (by omega)
    rw [hc'] at hc
    have e : line (x.st (j + n)).pc = (g, z) := Option.some.inj hc
    rw [ih n le_rfl] at e
    have := h2 (by have := hb n (by omega); rwa [e] at this)
    rw [ih n le_rfl] at this
    exact this

theorem step_at {r : Rec} {ins : Instr Reg} (hr : rs[i]? = some r) (hp : (x.st i).pc = p) (hl : line p = (none, ins)) : (env k d t).code[(x.st i).pc]? = some (none, ins) ∧ ∃ told pick, Instr.step (env k d t) (x.st i) told pick ins = some (r, x.st (i + 1)) := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨-, hc⟩ := at_line h x calm hi
  rw [hp, hl] at hc
  rw [← hp] at hc
  exact ⟨hc, took hc rfl (x.step hr)⟩

/-- What a load of cells does to the registers. -/
theorem tcld_regs {rc : Rec} {r0 r1 r2 r3 : Reg} {a : Src Reg} (hr : rs[i]? = some rc) (hi : i + 1 < rs.length) (hp : (x.st i).pc = p) (hl : line p = (none, .tcLd .s16x256b false [r0, r1, r2, r3] a 0 0)) (hd : [r0, r1, r2, r3].Nodup) {j : Nat} (hj : j < 4) :
    ∃ l v m, (rc.unit[0]?).bind (·[j]?) = some ⟨[l], .read .weak (.feed .tmem) v⟩ ∧ Loaded 4 v m ∧ (x.st (i + 1)).regs ([r0, r1, r2, r3].getD j 0) = some m := by
  obtain ⟨-, told, pick, hs⟩ := step_at h x calm hr hp hl
  have hq := calm rc (List.mem_of_getElem? hr)
  obtain ⟨A, hA, ls, hls, hm⟩ := tcLdStep_cases hs
  rcases tcIssue_cases hm with ⟨-, rfl, hz⟩ | ⟨-, rfl, -⟩
  swap; · simp [StepOut.fails] at hq
  have hle : ls.length = 4 := by have := (Front.mapM_getElem? (show _ = some ls from hls)).1; simpa using this
  rw [hz]
  obtain ⟨l0, l1, l2, l3, rfl⟩ : ∃ c0 c1 c2 c3, ls = [c0, c1, c2, c3] := by
    match ls, hle with | [c0, c1, c2, c3], _ => exact ⟨_, _, _, _, rfl⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hd
  obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6⟩ := hd
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · exact ⟨_, _, _, rfl, Val.loads 4 _ (pick.num 0), by simp [tcPack, TState.adv, TState.set, List.range_succ, d1, d2, d3, d4, d5, d6]⟩
  · exact ⟨_, _, _, rfl, Val.loads 4 _ (pick.num 1), by simp [tcPack, TState.adv, TState.set, List.range_succ, d1, d2, d3, d4, d5, d6]⟩
  · exact ⟨_, _, _, rfl, Val.loads 4 _ (pick.num 2), by simp [tcPack, TState.adv, TState.set, List.range_succ, d1, d2, d3, d4, d5, d6]⟩
  · exact ⟨_, _, _, rfl, Val.loads 4 _ (pick.num 3), by simp [tcPack, TState.adv, TState.set, List.range_succ, d1, d2, d3, d4, d5, d6]⟩

/-- What a line of arithmetic does. -/
theorem alu_regs {rc : Rec} {o : AluOp} {c : Reg} {as : List (Src Reg)} (hr : rs[i]? = some rc) (hp : (x.st i).pc = p) (hl : line p = (none, .alu o c as)) :
    ∃ ns w, as.mapM ((x.st i).val (env k d t)) = some ns ∧ o.gives ns w ∧ (x.st (i + 1)).regs c = some w := by
  obtain ⟨-, _, pick, hs⟩ := step_at h x calm hr hp hl
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨ns, h1, -, h2, -, h3⟩ := hs
  exact ⟨ns, _, h1, h2.2, by rw [← h3]; simp [TState.adv, TState.set]⟩

/-- What a matrix store stores. -/
theorem stmat_vals {rc : Rec} {r0 r1 r2 r3 : Reg} {a : Src Reg} (hr : rs[i]? = some rc) (hp : (x.st i).pc = p) (hl : line p = (none, .stmatrix 2 true a [.reg r0, .reg r1, .reg r2, .reg r3])) {j : Nat} {fp : Fp} {n : Nat} (hj : j < 8)
    (hev : (rc.own[2]?).bind (·[j]?) = some (.acc ⟨fp, .write .weak n⟩)) : ∃ w, (x.st i).regs ([r0, r1, r2, r3].getD (j / 2) 0) = some w ∧ n = bits w (16 * (j % 2)) 16 := by
  obtain ⟨-, told, pick, hs⟩ := step_at h x calm hr hp hl
  have hq := calm rc (List.mem_of_getElem? hr)
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some'] at hs
  obtain ⟨-, -, ws, hw, A, -, hm⟩ := hs
  obtain ⟨w0, w1, w2, w3, h0, h1, h2, h3, rfl⟩ : ∃ w0 w1 w2 w3, (x.st i).regs r0 = some w0 ∧ (x.st i).regs r1 = some w1 ∧ (x.st i).regs r2 = some w2 ∧ (x.st i).regs r3 = some w3 ∧ ws = [w0, w1, w2, w3] := by
    have hle := (Front.mapM_getElem? hw).1
    match ws, hle with
    | [w0, w1, w2, w3], _ => exact ⟨w0, w1, w2, w3, (Front.mapM_getElem? hw).2 0, (Front.mapM_getElem? hw).2 1, (Front.mapM_getElem? hw).2 2, (Front.mapM_getElem? hw).2 3, rfl⟩
  split at hm
  swap
  · simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨_, -, _, -, _, -, rfl, -⟩ := hm
    simp at hq
  rcases meetStep_cases hm with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  swap; · simp at hev
  simp only [syncEvs, List.cons_append, List.nil_append, List.getElem?_cons_succ] at hev
  simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hev
  obtain ⟨⟨fp', v⟩, h4, h5⟩ := hev
  have h6 := (List.getElem?_zip_eq_some.1 h4).2
  obtain rfl : v = n := by cases h5; rfl
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  · exact ⟨w0, h0, (Option.some.inj h6).symm⟩
  · exact ⟨w0, h0, (Option.some.inj h6).symm⟩
  · exact ⟨w1, h1, (Option.some.inj h6).symm⟩
  · exact ⟨w1, h1, (Option.some.inj h6).symm⟩
  · exact ⟨w2, h2, (Option.some.inj h6).symm⟩
  · exact ⟨w2, h2, (Option.some.inj h6).symm⟩
  · exact ⟨w3, h3, (Option.some.inj h6).symm⟩
  · exact ⟨w3, h3, (Option.some.inj h6).symm⟩
end

theorem uacc_load {c l u j : Nat} {a : Act} {b : Access Loc Nat .unit} {v : Val} (h : UAcc k d c l a u j b) (hb : b.op = .read .weak (.feed .tmem) v) : a.site.isSome ∨ ∃ s A acc q, a = .mma s A acc q := by
  cases h <;> first | exact .inl rfl | exact .inr ⟨_, _, _, _, rfl⟩ | cases hb

/-- What the text of half a store round is: two loads of cells, a wait, four conversions and the matrix store. -/
structure HalfAt (σ n α γ : Nat) : Prop where
  len : 8 ≤ n ∧ n ≤ 12
  lo : ∃ a, line σ = (none, .tcLd .s16x256b false [α, α + 1, α + 2, α + 3] a 0 0)
  hi : ∃ a, line (σ + 2) = (none, .tcLd .s16x256b false [α + 5, α + 6, α + 7, α + 8] a 0 0)
  cvt : ∀ i < 4, line (σ + n - 4 + i) = (none, .alu toBf (γ + i) [.reg (α + (2 * i + 1) + (2 * i + 1) / 4), .reg (α + 2 * i + 2 * i / 4)])
  put : ∃ a, line (σ + n) = (none, .stmatrix 2 true a [.reg γ, .reg (γ + 1), .reg (γ + 2), .reg (γ + 3)])
  meets : ∀ m < n, (line (σ + m)).2.mask.isSome = (m == 0 || m == 2 || m == 3) ∧ (m = 0 ∨ m = 2 ∨ m = 3 → (line (σ + m)).1.isNone = true)
  keepA : ∀ j < 8, ∀ m < n, 2 * (j / 4) < m → (Instr.dsts (line (σ + m)).2).contains (α + j + j / 4) = false
  keepC : ∀ i < 4, ∀ m < n, n - 4 + i < m → (Instr.dsts (line (σ + m)).2).contains (γ + i) = false
  down : ∀ m < n, within (σ + m + 1) = true

theorem half_at : ∀ q < 16, HalfAt (halves.getD q (0, 0, 0, 0)).1 (halves.getD q (0, 0, 0, 0)).2.1 (halves.getD q (0, 0, 0, 0)).2.2.1 (halves.getD q (0, 0, 0, 0)).2.2.2 := by
  have cv {σ n α γ : Nat} (h : line (σ + n - 4 + 0) = (none, .alu toBf (γ + 0) [.reg (α + (2 * 0 + 1) + (2 * 0 + 1) / 4), .reg (α + 2 * 0 + 2 * 0 / 4)]) ∧ line (σ + n - 4 + 1) = (none, .alu toBf (γ + 1) [.reg (α + (2 * 1 + 1) + (2 * 1 + 1) / 4), .reg (α + 2 * 1 + 2 * 1 / 4)]) ∧
      line (σ + n - 4 + 2) = (none, .alu toBf (γ + 2) [.reg (α + (2 * 2 + 1) + (2 * 2 + 1) / 4), .reg (α + 2 * 2 + 2 * 2 / 4)]) ∧ line (σ + n - 4 + 3) = (none, .alu toBf (γ + 3) [.reg (α + (2 * 3 + 1) + (2 * 3 + 1) / 4), .reg (α + 2 * 3 + 2 * 3 / 4)])) :
      ∀ i < 4, line (σ + n - 4 + i) = (none, .alu toBf (γ + i) [.reg (α + (2 * i + 1) + (2 * i + 1) / 4), .reg (α + 2 * i + 2 * i / 4)]) := by
    intro i hi
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]
  intro q hq
  interval_cases q
  all_goals exact ⟨by decide, ⟨_, rfl⟩, ⟨_, rfl⟩, cv ⟨rfl, rfl, rfl, rfl⟩, ⟨_, rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- What such a stretch is: loads into `ρ + σ q`, a meeting, the store, and between them only arithmetic. -/
structure TurnAt (pc σ N ρ : Nat) : Prop where
  gap : σ = 1 ∨ σ = 3
  long : 3 * σ + 1 < N
  ld : ∀ q < 4, ∃ a, line (pc + σ * q) = (none, .ld .weak (.sp .shared) 4 [ρ + σ * q] a)
  st : ∃ a, line (pc + N) = (none, .st .weak (.sp .shared) 4 a [.reg (ρ + σ * 0), .reg (ρ + σ * 1), .reg (ρ + σ * 2), .reg (ρ + σ * 3)])
  keep : ∀ q < 4, ∀ m < N, σ * q < m → (Instr.dsts (line (pc + m)).2).contains (ρ + σ * q) = false
  mute : ∀ m < N, (m % σ ≠ 0 ∧ m ≠ 3 * σ + 1 ∨ 3 * σ + 1 < m) → ((line (pc + m)).1.isNone && MoeGemmSecond.mute (line (pc + m)).2) = true
  flat : ∀ m < N, Warp.isBranch (line (pc + m)).2 = false
  within : ∀ m < 3 * σ + 1, MoeGemmSecond.within (pc + m + 1) = true

theorem turn_lines : ∀ z < 4, ∀ β, (β = 2 ∨ β = 3) → TurnAt (turnAt z β).1 (turnAt z β).2.1 (turnAt z β).2.2.1 (turnAt z β).2.2.2 ∧ (turnAt z β).1 + (3 * (turnAt z β).2.1 + 1) = if β = 2 then pick [894, 946, 994, 1022] z else pick [908, 962, 1000, 1028] z := by
  have go (pc σ N ρ : Nat) (h1 : σ = 1 ∨ σ = 3) (h2 : 3 * σ + 1 < N) (h3 : (∃ a, line (pc + σ * 0) = (none, .ld .weak (.sp .shared) 4 [ρ + σ * 0] a)) ∧ (∃ a, line (pc + σ * 1) = (none, .ld .weak (.sp .shared) 4 [ρ + σ * 1] a)) ∧
      (∃ a, line (pc + σ * 2) = (none, .ld .weak (.sp .shared) 4 [ρ + σ * 2] a)) ∧ ∃ a, line (pc + σ * 3) = (none, .ld .weak (.sp .shared) 4 [ρ + σ * 3] a)) (h4 h5 h6 h7 h8) : TurnAt pc σ N ρ :=
    ⟨h1, h2, fun q hq => by
      obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      exacts [h3.1, h3.2.1, h3.2.2.1, h3.2.2.2], h4, h5, h6, h7, h8⟩
  intro z hz β hβ
  interval_cases z <;> rcases hβ with rfl | rfl
  all_goals exact ⟨go _ _ _ _ (by decide) (by decide) ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ ⟨_, rfl⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), rfl⟩

namespace Over
variable {runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (O : Over k d runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p q g g' β κ κ' : Nat} {x x' y0 : Entry} {rc rc' : Rec} {e e' a b w r f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include O

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

theorem tape (t : Thread k) : Nonempty (Tape (env k d t) (runs t)) := ⟨(Flow.of_run (O.done.run t)).choose⟩

theorem rec_at (hs : Seen k d runs P ts t i x rc) : (runs t)[i]? = some rc := O.W.in_runs hs.rec_

/-- A meeting's record is made at its line. -/
theorem at_site (T : Tape (env k d t) (runs t)) (hs : Seen k d runs P ts t i x rc) (hx : x.act.site = some p) : (T.st i).pc = p := by
  have hr := O.rec_at hs
  obtain ⟨g, ins, -, F⟩ := Warp.stepFacts (T.step hr)
  have hd := hs.is
  unfold Is at hd
  have key : ∃ arg in_ mm, Warp.MeetR rc (.meet t.1 (wp t) full mm) ⟨p, arg⟩ in_ := by
    generalize x.act = a at hd hx
    cases hd <;> cases hx
    case tcld => exact ⟨_, _, _, 1, 0, rfl⟩
    all_goals exact ⟨_, _, _, 0, 0, rfl⟩
  obtain ⟨arg, in_, mm, h⟩ := key
  exact (F.meet _ _ _ h).2.2.2.1.symm

theorem not_empty (hs : Seen k d runs P ts t i x rc) : rc ≠ ⟨[], []⟩ := by
  rintro rfl
  have hd := hs.is
  unfold Is at hd
  generalize x.act = a at hd
  cases hd

/-- A record that is not quiet is an entry's. -/
theorem is_seen (hr : (runs t)[i]? = some rc) (h : rc.unit ≠ [] ∨ ∃ st ∈ rc.own, ∃ y ∈ st, ¬QuietEv k y) : ∃ x, Seen k d runs P ts t i x rc := by
  rcases O.W.on_path (by rw [O.whole]; exact hr) with ⟨-, hu, ho⟩ | h'
  · exfalso
    rcases h with h | ⟨st, hst, y, hy, hq⟩
    · exact h hu
    · rcases ho with ho | ⟨z, ho, hz⟩
      · rw [ho] at hst; cases hst
      · rw [ho] at hst; obtain rfl := List.mem_singleton.1 hst; obtain rfl := List.mem_singleton.1 hy; exact hq hz
  · exact h'

/-- **The entry before is the last record that is not empty.** -/
theorem before (hs : Seen k d runs P ts t (i + n) x rc) (hy : y0 ∈ plan t) (hlt : y0.key (past k t.1) < x.key (past k t.1)) (hb : ∀ y ∈ plan t, y0.key (past k t.1) < y.key (past k t.1) → x.key (past k t.1) ≤ y.key (past k t.1))
    (hs' : Seen k d runs P ts t i x' rc') (hn : 0 < n) (he : ∀ m, 0 < m → m < n → (runs t)[i + m]? = some ⟨[], []⟩) : x' = y0 := by
  obtain ⟨i1, r1, h1, hs1⟩ := O.W.past_ hs hy hlt
  have h2 : i1 ≤ i := by
    by_contra h
    have h3 := he (i1 - i) (by omega) (by omega)
    rw [show i + (i1 - i) = i1 by omega, O.rec_at hs1] at h3
    exact O.not_empty hs1 (Option.some.inj h3)
  have h3 : x'.key (past k t.1) < x.key (past k t.1) := (O.W.lt_iff hs' hs).1 (by omega)
  have h4 : ¬y0.key (past k t.1) < x'.key (past k t.1) := fun h => by have := hb x' hs'.mem h; omega
  have h5 : ¬x'.key (past k t.1) < y0.key (past k t.1) := fun h => by have := (O.W.lt_iff hs' hs1).2 h; omega
  exact (O.W.once hs' hs1 (by omega)).2.1

theorem before_next (h1 : y0.ph = 1) (h2 : x.ph = 1) (hn : x.n = y0.n + 1) : ∀ y ∈ plan t, y0.key (past k t.1) < y.key (past k t.1) → x.key (past k t.1) ≤ y.key (past k t.1) := by
  intro y _ h
  unfold Entry.key at h ⊢; rw [h1] at h; rw [h2, hn]; omega

/-- An entry one before another, where the thread's last record but empty ones was made. -/
theorem step_back (hs : Seen k d runs P ts t (i + n) x rc) (h2 : x.ph = 1) (hy : y0 ∈ plan t) (h1 : y0.ph = 1) (hx : x.n = y0.n + 1) (hr : (runs t)[i]? = some rc') (hb : rc'.unit ≠ [] ∨ ∃ st ∈ rc'.own, ∃ y ∈ st, ¬QuietEv k y) (hn : 0 < n) (he : ∀ m, 0 < m → m < n → (runs t)[i + m]? = some ⟨[], []⟩) : Seen k d runs P ts t i y0 rc' := by
  obtain ⟨x', hs'⟩ := O.is_seen hr hb
  obtain rfl := O.before hs hy (by unfold Entry.key; rw [h1, h2, hx]; omega) (O.before_next h1 h2 hx) hs' hn he
  exact hs'

theorem shared_loud {env' : Env Reg Loc} {n : Nat} {fp : Fp} {v : Val} (he : env' = env k d t) (hf : env'.bytes (.sp .shared) 4 4 n = some fp) : ¬QuietEv k (.acc ⟨fp, .read .weak .ret v⟩) := by
  subst he
  rintro ⟨h1, h2⟩
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ h1
  exact (bytes_low O.W.set (w := .sp .shared) rfl hf true l hl).2 rfl (h2 l hl)

/-- **A lane that turns scales stores the words that it loaded.** -/
theorem turned_from (hs : Seen k d runs P ts t i x rc) (hw : wp t = 2) (hg : g < 16 * its k t.1) (h4 : g % 4 = 0) (hβ : β = 2 ∨ β = 3) (hn : x.ph = 1 ∧ x.n = 64 * g + 6 * (β - 1)) (hq : q < 4) {fp : Fp} (hev : (rc.own[0]?).bind (·[q]?) = some (.acc ⟨fp, .write .weak n⟩)) :
    ∃ i' x' rc' v m, Seen k d runs P ts t i' x' rc' ∧ x'.ph = 1 ∧ x'.n = 64 * g + (6 * β - 11) + q ∧ rc'.own = [[.acc ⟨by_ t.1 (offB β (g % 8) + 128 * q + 4 * ln t) 4, .read .weak .ret v⟩]] ∧ Loaded 4 v m ∧ n = m % 2 ^ 32 := by
  obtain ⟨⟨hσ, hlen, L1, ⟨as, L2⟩, L3, L4, L5, L6⟩, hpick⟩ := turn_lines (g / 4 % 4) (Nat.mod_lt _ (by decide)) β hβ
  generalize (turnAt (g / 4 % 4) β).1 = pc at *; generalize (turnAt (g / 4 % 4) β).2.1 = σ at *; generalize (turnAt (g / 4 % 4) β).2.2.1 = N at *; generalize (turnAt (g / 4 % 4) β).2.2.2 = ρ at *
  obtain ⟨T⟩ := O.tape t
  have hh := O.W.set
  -- the meeting between
  obtain ⟨mm, hbar⟩ : ∃ mm, (⟨1, 64 * g + 6 * (β - 1) - 1, mm, .wbar (pc + (3 * σ + 1))⟩ : Entry) ∈ plan t := by
    rw [hpick]
    rcases hβ with rfl | rfl
    · exact ⟨_, in2 k t.1 (wp t) _ hw hg (y := ⟨1, 64 * g + 5, 6 + 2 * (g / 4), .wbar (pick [894, 946, 994, 1022] (g / 4 % 4))⟩) (by unfold step2; simp [h4])⟩
    · exact ⟨_, in2 k t.1 (wp t) _ hw hg (y := ⟨1, 64 * g + 11, 6 + 2 * (g / 4) + 1, .wbar (pick [908, 962, 1000, 1028] (g / 4 % 4))⟩) (by unfold step2; simp [h4])⟩
  obtain ⟨i5, r5, hlt, h5⟩ := O.W.past_ hs hbar (by unfold Entry.key; rw [hn.1, hn.2]; simp only; omega)
  have hil : i < (runs t).length := (List.getElem?_eq_some_iff.1 (O.rec_at hs)).1
  have p5 : (T.st i5).pc = pc + (3 * σ + 1) := O.at_site T h5 rfl
  obtain ⟨j0, rfl, hd⟩ := down hh T (O.done.fine _) (by omega) (3 * σ + 1) _ p5 L6
  clear hpick hbar
  have h0σ : 0 < σ := by omega
  have hle4 : ∀ q < 4, σ * q ≤ σ * 3 := fun q hq => Nat.mul_le_mul_left _ (by omega)
  -- the store
  have hempty {m : Nat} (hl : j0 + m < (runs t).length) (hpc : (T.st (j0 + m)).pc = pc + m) (hm : m < N) (h1 : m % σ ≠ 0 ∧ m ≠ 3 * σ + 1 ∨ 3 * σ + 1 < m) : (runs t)[j0 + m]? = some ⟨[], []⟩ := by
    rw [List.getElem?_eq_getElem hl]
    exact congrArg some (mute_rec hh T (O.done.fine _) (List.getElem?_eq_getElem hl) (by rw [hpc]; exact (Bool.and_eq_true_iff.1 (L4 m hm h1)).imp_left Option.isNone_iff_eq_none.1))
  have hge : j0 + N ≤ i := by
    by_contra h
    obtain ⟨m, rfl⟩ : ∃ m, i = j0 + (3 * σ + 1) + m := ⟨i - (j0 + (3 * σ + 1)), by omega⟩
    have h7 := onward hh T (O.done.fine _) m hil p5 (fun m' hm' => by have := L5 (3 * σ + 1 + m') (by omega); rwa [← Nat.add_assoc] at this) m le_rfl
    have h8 := hempty (m := 3 * σ + 1 + m) (by omega) (by rw [← Nat.add_assoc, h7]; omega) (by omega) (.inr (by omega))
    rw [← Nat.add_assoc, O.rec_at hs] at h8
    exact O.not_empty hs (Option.some.inj h8)
  have up := onward hh T (O.done.fine _) (N - (3 * σ + 1)) (by omega) p5 fun m' hm' => by have := L5 (3 * σ + 1 + m') (by omega); rwa [← Nat.add_assoc] at this
  have pcs : ∀ m ≤ N, (T.st (j0 + m)).pc = pc + m := fun m hm => by
    by_cases h : m ≤ 3 * σ + 1
    · exact hd m h
    · have := up (m - (3 * σ + 1)) (by omega); rw [show j0 + (3 * σ + 1) + (m - (3 * σ + 1)) = j0 + m by omega] at this; omega
  have hrN := List.getElem?_eq_getElem (show j0 + N < (runs t).length by omega)
  obtain ⟨hcN, -⟩ := step_at hh T (O.done.fine _) hrN (pcs N le_rfl) L2
  obtain ⟨ls, ns, hls, hns, hrr, -⟩ := valid_stv hcN (T.step hrN)
  have hle : ls.length = 4 := by have := elems_length hls; simpa using this
  have hl4 : ns.length = 4 := by have := (Front.mapM_getElem? hns).1; simpa using this
  obtain rfl : i = j0 + N := by
    by_contra hne
    obtain ⟨x', h6⟩ := O.is_seen hrN (.inr (by
      rw [hrr]
      refine ⟨_, List.mem_singleton_self _, _, List.mem_map.2 ⟨(ls[0]'(by omega), ns[0]'(by omega)), List.mem_iff_getElem.2 ⟨0, by simp; omega, by simp⟩, rfl⟩, by simp [QuietEv]⟩))
    have a1 := (O.W.lt_iff h5 h6).1 (by omega); have a2 := (O.W.lt_iff h6 hs).1 (by omega)
    unfold Entry.key at a1 a2; rw [hn.1, hn.2] at a2; simp only at a1; omega
  have hrc := (O.rec_at hs).symm.trans hrN
  rw [Option.some.inj hrc, hrr] at hev
  have hnq : n = ns[q]'(by omega) % 2 ^ 32 := by
    simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hev
    obtain ⟨⟨l, w⟩, h1, h2⟩ := hev
    have h3 := (List.getElem?_zip_eq_some.1 h1).2
    rw [List.getElem?_eq_getElem (by omega)] at h3
    cases h2; cases h3; rfl
  have hreg : (T.st (j0 + N)).regs (ρ + σ * q) = some (ns[q]'(by omega)) := by
    have := (Front.mapM_getElem? hns).2 q
    rw [List.getElem?_eq_getElem (by omega : q < ns.length)] at this
    obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    all_goals exact this
  -- the loads
  have load (q : Nat) (hq : q < 4) : ∃ fp v m, (runs t)[j0 + σ * q]? = some ⟨[[.acc ⟨fp, .read .weak .ret v⟩]], []⟩ ∧ Loaded 4 v m ∧ (T.st (j0 + σ * q + 1)).regs (ρ + σ * q) = some m ∧ ¬QuietEv k (.acc ⟨fp, .read .weak .ret v⟩) := by
    obtain ⟨a, hl⟩ := L1 q hq
    have hb := hle4 q hq
    have hr := List.getElem?_eq_getElem (show j0 + σ * q < (runs t).length by omega)
    obtain ⟨hc, -⟩ := step_at hh T (O.done.fine _) hr (pcs _ (by omega)) hl
    obtain ⟨fp, v, m, h1, h2, h3, h4⟩ := valid_ld hc (T.step hr)
    exact ⟨fp, v, m, by rw [hr, h1], h3, by rw [h4]; simp [TState.adv, TState.set], O.shared_loud rfl h2⟩
  have entries (q : Nat) (hq : q < 4) : ∃ f mm, (⟨1, 64 * g + (6 * β - 11) + q, mm, .ld f⟩ : Entry) ∈ plan t ∧ f (ln t) = offB β (g % 8) + 128 * q + 4 * ln t := by
    obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    all_goals rcases hβ with rfl | rfl
    · exact ⟨fun q => sfaAt (g % 8) + 4 * q, 6 + 2 * (g / 4), in2 k t.1 (wp t) _ hw hg (by unfold step2; simp [h4]), rfl⟩
    · exact ⟨fun q => sfbAt (g % 8) + 4 * q, 6 + 2 * (g / 4) + 1, in2 k t.1 (wp t) _ hw hg (by unfold step2; simp [h4]), rfl⟩
    · exact ⟨fun q => sfaAt (g % 8) + 128 + 4 * q, 6 + 2 * (g / 4), in2 k t.1 (wp t) _ hw hg (by unfold step2; simp [h4]), rfl⟩
    · exact ⟨fun q => sfbAt (g % 8) + 128 + 4 * q, 6 + 2 * (g / 4) + 1, in2 k t.1 (wp t) _ hw hg (by unfold step2; simp [h4]), rfl⟩
    · exact ⟨fun q => sfaAt (g % 8) + 256 + 4 * q, 6 + 2 * (g / 4), in2 k t.1 (wp t) _ hw hg (by unfold step2; simp [h4]), rfl⟩
    · exact ⟨fun q => sfbAt (g % 8) + 256 + 4 * q, 6 + 2 * (g / 4) + 1, in2 k t.1 (wp t) _ hw hg (by unfold step2; simp [h4]), rfl⟩
    · exact ⟨fun q => sfaAt (g % 8) + 384 + 4 * q, 6 + 2 * (g / 4), in2 k t.1 (wp t) _ hw hg (by unfold step2; simp [h4]), rfl⟩
    · exact ⟨fun q => sfbAt (g % 8) + 384 + 4 * q, 6 + 2 * (g / 4) + 1, in2 k t.1 (wp t) _ hw hg (by unfold step2; simp [h4]), rfl⟩
  have there (q : Nat) (hq : q < 4) : ∃ x' rc', Seen k d runs P ts t (j0 + σ * q) x' rc' ∧ x'.ph = 1 ∧ x'.n = 64 * g + (6 * β - 11) + q ∧ ∃ v m, rc'.own = [[.acc ⟨by_ t.1 (offB β (g % 8) + 128 * q + 4 * ln t) 4, .read .weak .ret v⟩]] ∧ Loaded 4 v m ∧ (T.st (j0 + σ * q + 1)).regs (ρ + σ * q) = some m := by
    have go : ∀ f q, q + f = 3 → ∃ x' rc', Seen k d runs P ts t (j0 + σ * q) x' rc' ∧ x'.ph = 1 ∧ x'.n = 64 * g + (6 * β - 11) + q ∧ ∃ v m, rc'.own = [[.acc ⟨by_ t.1 (offB β (g % 8) + 128 * q + 4 * ln t) 4, .read .weak .ret v⟩]] ∧ Loaded 4 v m ∧ (T.st (j0 + σ * q + 1)).regs (ρ + σ * q) = some m := by
      intro f
      induction f with
      | zero =>
        intro q hq0
        obtain rfl : q = 3 := by omega
        obtain ⟨fp, v, m, h1, h2, h3, h6⟩ := load 3 (by decide)
        obtain ⟨f, mm, hm, hf⟩ := entries 3 (by decide)
        have hs9 := O.step_back (i := j0 + σ * 3) (n := 1) (by rw [show j0 + σ * 3 + 1 = j0 + (3 * σ + 1) by omega]; exact h5) rfl hm rfl (by simp only; omega) h1 (.inr ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, h6⟩) (by decide) (fun m h1 h2 => by omega)
        have hd := hs9.is
        unfold Is at hd
        cases hd with
        | ld => exact ⟨_, _, hs9, rfl, rfl, _, m, by rw [hf], h2, h3⟩
      | succ f ih =>
        intro q hqf
        have hb := hle4 (q + 1) (by omega); rw [Nat.mul_succ] at hb
        obtain ⟨x1, rc1, hs1, a1, a2, -⟩ := ih (q + 1) (by omega)
        obtain ⟨fp, v, m, h1, h2, h3, h6⟩ := load q (by omega)
        obtain ⟨f, mm, hm, hf⟩ := entries q (by omega)
        have hs9 := O.step_back (i := j0 + σ * q) (n := σ) (by rw [show j0 + σ * q + σ = j0 + σ * (q + 1) by rw [Nat.mul_succ]; omega]; exact hs1) a1 hm rfl (by rw [a2]; simp only; omega) h1 (.inr ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, h6⟩) (by omega) (fun m h1 h2 => by
          rw [Nat.add_assoc]; exact hempty (by omega) (pcs _ (by omega)) (by omega) (.inl ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]; omega, by omega⟩))
        have hd := hs9.is
        unfold Is at hd
        cases hd with
        | ld => exact ⟨_, _, hs9, rfl, rfl, _, m, by rw [hf], h2, h3⟩
    exact go (3 - q) q (by omega)
  obtain ⟨x', rc', h6, h7, h8, v, m, h9, h10, h11⟩ := there q hq
  have hb := hle4 q hq
  refine ⟨_, x', rc', v, m, h6, h7, h8, h9, h10, ?_⟩
  have := kept hh T (O.done.fine _) (j := j0 + σ * q + 1) (n := N - 1 - σ * q) (p := pc + (σ * q + 1)) (by omega) (fun m hm => by rw [show j0 + σ * q + 1 + m = j0 + (σ * q + 1 + m) by omega, pcs _ (by omega)]; omega) (a := ρ + σ * q)
    (fun m hm h => by have := L3 q hq (σ * q + 1 + m) (by omega) (by omega); rw [show pc + (σ * q + 1 + m) = pc + (σ * q + 1) + m by omega] at this; exact absurd (List.contains_iff_mem.2 h) (by rw [this]; decide))
  rw [show j0 + σ * q + 1 + (N - 1 - σ * q) = j0 + N by omega, hreg, h11] at this
  rw [hnq, Option.some.inj this]

/-- A meeting's number is how many the thread has made. -/
theorem at_meets (T : Tape (env k d t) (runs t)) (hs : Seen k d runs P ts t i x rc) (hx : x.act.site.isSome) : (T.st i).meets = x.m := by
  have hr := O.rec_at hs
  obtain ⟨g, ins, -, F⟩ := Warp.stepFacts (T.step hr)
  have hd := hs.is
  unfold Is at hd
  have key : ∃ o in_, Warp.MeetR rc (.meet t.1 (wp t) full x.m) o in_ := by
    generalize x.act = a at hd hx
    cases hd <;> cases hx
    case tcld => exact ⟨_, _, 1, 0, rfl⟩
    all_goals exact ⟨_, _, 0, 0, rfl⟩
  obtain ⟨o, in_, h⟩ := key
  have := (F.meet _ _ _ h).2.2.1
  change Loc.meet t.1 (wp t) full x.m = Loc.meet t.1 (wp t) _ (T.st i).meets at this
  exact (Loc.meet.inj this).2.2.2.symm

theorem meets_on (T : Tape (env k d t) (runs t)) {b : Bool} (hi : i + 1 < (runs t).length) (hp : (T.st i).pc = p) (hb : (line p).2.mask.isSome = b) (hg : b = true → (line p).1.isNone = true) : (T.st (i + 1)).meets = (T.st i).meets + if b then 1 else 0 := by
  have hr := List.getElem?_eq_getElem (show i < (runs t).length by omega)
  obtain ⟨g, ins, hc, F⟩ := Warp.stepFacts (T.step hr)
  obtain ⟨-, hc'⟩ := at_line O.W.set T (O.done.fine _) (i := i) (by omega)
  rw [hp] at hc' hc
  have e : line p = (g, ins) := Option.some.inj (hc'.symm.trans hc)
  rw [e] at hb hg
  rw [F.meets]
  cases b with
  | false => simp only at hb; simp [hb]
  | true =>
    have := Option.isNone_iff_eq_none.1 (hg rfl)
    simp only at hb this; subst this
    simp [hb, Guard.eval]

/-- Half `h` of round `r` of a warp that stores. -/
def halfOf (r h : Nat) : Nat × Nat × Nat × Nat := halves.getD (2 * (r % 8) + h) (0, 0, 0, 0)

/-- **A warp that stores rounds two and two of the cells that it loaded in the same half round.** -/
theorem stored_from {r h : Nat} (hs : Seen k d runs P ts t i x rc) (hw : 3 < wp t) (hg : r < 8 * its k t.1) (hh : h < 2) (hn : x.ph = 1 ∧ x.n = 64 * r + 8 + 6 * h) (hj : j < 8) {fp : Fp} (hev : (rc.own[2]?).bind (·[j]?) = some (.acc ⟨fp, .write .weak n⟩)) :
    ∃ i1 x1 rc1 l v m m' W, Seen k d runs P ts t i1 x1 rc1 ∧ x1.ph = 1 ∧ x1.n = 64 * r + 5 + j / 4 + 4 * h ∧ (∃ σ, x1.act = .tcld σ ((wp t - 4) * 2 ^ 21 + 128 * (r / 8 % 2) + 16 * (r % 8) + 8 * h + 2 ^ 20 * (j / 4))) ∧
      (rc1.unit[0]?).bind (·[j % 4]?) = some ⟨[l], .read .weak (.feed .tmem) v⟩ ∧ Loaded 4 v m ∧ toBf.gives (if j % 2 = 0 then [m', m] else [m, m']) W ∧ n = bits W (16 * (j % 2)) 16 := by
  obtain ⟨T⟩ := O.tape t
  have hS := O.W.set
  have hil : i < (runs t).length := (List.getElem?_eq_some_iff.1 (O.rec_at hs)).1
  have hA := half_at (2 * (r % 8) + h) (by omega)
  obtain ⟨σ, N, α, γ, hσ⟩ : ∃ σ N α γ, halves.getD (2 * (r % 8) + h) (0, 0, 0, 0) = (σ, N, α, γ) := ⟨_, _, _, _, rfl⟩
  rw [hσ] at hA; simp only at hA
  -- the entries
  have q8 : r % 8 < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨mm, hm⟩ : ∃ mm, (⟨1, 64 * r + 8 + 6 * h, mm + 3, .stmat (σ + N) fun l => 4096 * (r % 8 % 2) + 1024 * h + rowAt (wp t) l⟩ : Entry) ∈ plan t ∧
      ∀ u < 2, (⟨1, 64 * r + 5 + u + 4 * h, mm + u, .tcld (σ + 2 * u) ((wp t - 4) * 2 ^ 21 + 128 * (r / 8 % 2) + 16 * (r % 8) + 8 * h + 2 ^ 20 * u)⟩ : Entry) ∈ plan t := by
    have e0 : ∀ q < 8, ∀ h < 2, (halves.getD (2 * q + h) (0, 0, 0, 0)).1 = (if h = 0 then pick [1147, 1193, 1241, 1288, 1336, 1383, 1431, 1479] q else pick [1157, 1203, 1251, 1298, 1346, 1393, 1441, 1489] q) ∧
        (halves.getD (2 * q + h) (0, 0, 0, 0)).1 + 2 = (if h = 0 then pick [1149, 1195, 1243, 1290, 1338, 1385, 1433, 1481] q else pick [1159, 1205, 1253, 1300, 1348, 1395, 1443, 1491] q) ∧
        (halves.getD (2 * q + h) (0, 0, 0, 0)).1 + (halves.getD (2 * q + h) (0, 0, 0, 0)).2.1 = (if h = 0 then pick [1155, 1201, 1249, 1296, 1344, 1391, 1439, 1487] q else pick [1165, 1211, 1259, 1306, 1354, 1401, 1449, 1501] q) := by decide +kernel
    obtain ⟨e1, e2, e3⟩ := e0 _ q8 h hh
    rw [hσ] at e1 e2 e3; simp only at e1 e2 e3
    obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
    · refine ⟨5 + (if wp t = 4 then 12 else 11) * r + 1, in3 k t.1 (wp t) _ hw hg (by unfold step3; rw [e3]; simp), fun u hu => ?_⟩
      obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
      · exact in3 k t.1 (wp t) _ hw hg (by unfold step3; rw [show σ + 2 * 0 = σ from rfl, e1]; simp)
      · exact in3 k t.1 (wp t) _ hw hg (by unfold step3; rw [show σ + 2 * 1 = σ + 2 from rfl, e2]; simp)
    · refine ⟨5 + (if wp t = 4 then 12 else 11) * r + 5, in3 k t.1 (wp t) _ hw hg (by unfold step3; rw [e3]; simp), fun u hu => ?_⟩
      obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
      · exact in3 k t.1 (wp t) _ hw hg (by unfold step3; rw [show σ + 2 * 0 = σ from rfl, e1]; simp)
      · exact in3 k t.1 (wp t) _ hw hg (by unfold step3; rw [show σ + 2 * 1 = σ + 2 from rfl, e2]; simp [Nat.add_assoc])
  obtain ⟨hm, hld⟩ := hm
  obtain ⟨⟨rc0, hs0⟩, hx⟩ : (∃ r, Seen k d runs P ts t i x r) ∧ x = _ := ⟨⟨_, hs⟩, by
    obtain ⟨i', r', hs'⟩ := O.W.seen_all O.done O.X hm
    exact (O.W.once hs hs' (by unfold Entry.key; rw [hn.1, hn.2])).2.1⟩
  have hpc : (T.st i).pc = σ + N := O.at_site T hs (by rw [hx]; rfl)
  have hmt : (T.st i).meets = mm + 3 := by rw [O.at_meets T hs (by rw [hx]; rfl), hx]
  obtain ⟨j0, rfl, hd⟩ := down hS T (O.done.fine _) hil N σ hpc hA.down
  have hN := hA.len
  -- how many meetings by each line
  have cnt : ∀ m ≤ N, (T.st (j0 + m)).meets = (T.st j0).meets + (if m = 0 then 0 else if m ≤ 2 then 1 else if m = 3 then 2 else 3) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := hA.meets m (by omega)
      have := O.meets_on T (i := j0 + m) (by omega) (hd m (by omega)) h1 (fun hb => h2 (by simpa [or_assoc] using hb))
      rw [← Nat.add_assoc, this, ih (by omega)]
      by_cases a0 : m = 0
      · subst a0; rfl
      by_cases a2 : m = 2
      · subst a2; simp
      by_cases a3 : m = 3
      · subst a3; simp
      have : (m == 0 || m == 2 || m == 3) = false := by simp [a0, a2, a3]
      rw [this]
      by_cases a1 : m = 1
      · subst a1; rfl
      simp only [a0, a3, show ¬m ≤ 2 by omega, show ¬m + 1 = 0 by omega, show ¬m + 1 ≤ 2 by omega, show ¬m + 1 = 3 by omega, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
  have hj0 : (T.st j0).meets = mm := by have := cnt N le_rfl; rw [hmt] at this; split at this <;> (try split at this) <;> (try split at this) <;> omega
  -- the loads' records are those entries'
  have load (u : Nat) (hu : u < 2) : ∃ rc', Seen k d runs P ts t (j0 + 2 * u) ⟨1, 64 * r + 5 + u + 4 * h, mm + u, .tcld (σ + 2 * u) ((wp t - 4) * 2 ^ 21 + 128 * (r / 8 % 2) + 16 * (r % 8) + 8 * h + 2 ^ 20 * u)⟩ rc' ∧
      ∀ j < 4, ∃ l v m, (rc'.unit[0]?).bind (·[j]?) = some ⟨[l], .read .weak (.feed .tmem) v⟩ ∧ Loaded 4 v m ∧ (T.st (j0 + 2 * u + 1)).regs (α + 5 * u + j) = some m := by
    have hr := List.getElem?_eq_getElem (show j0 + 2 * u < (runs t).length by omega)
    have hregs : ∀ j < 4, ∃ l v m, ((runs t)[j0 + 2 * u].unit[0]?).bind (·[j]?) = some ⟨[l], .read .weak (.feed .tmem) v⟩ ∧ Loaded 4 v m ∧ (T.st (j0 + 2 * u + 1)).regs (α + 5 * u + j) = some m := by
      intro j hj
      obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
      · obtain ⟨a, hl⟩ := hA.lo
        obtain ⟨l, v, m, h1, h2, h3⟩ := tcld_regs hS T (O.done.fine _) hr (by omega) (hd 0 (by omega)) hl (by simp) hj
        refine ⟨l, v, m, h1, h2, ?_⟩
        rw [← h3]; obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        all_goals rfl
      · obtain ⟨a, hl⟩ := hA.hi
        obtain ⟨l, v, m, h1, h2, h3⟩ := tcld_regs hS T (O.done.fine _) hr (by omega) (hd 2 (by omega)) hl (by simp) hj
        refine ⟨l, v, m, h1, h2, ?_⟩
        rw [← h3]; obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        all_goals rfl
    obtain ⟨x', hs'⟩ := O.is_seen hr (.inl fun h => by obtain ⟨_, _, _, h1, -⟩ := hregs 0 (by decide); rw [h] at h1; cases h1)
    have hsite : x'.act.site.isSome := by
      have hd' := hs'.is
      unfold Is at hd'
      obtain ⟨l, v, m, h1, -⟩ := hregs 0 (by decide)
      have hu' := hd'.uacc h1
      rcases uacc_load hu' rfl with h | ⟨_, _, _, _, h⟩
      · exact h
      · exact absurd (at_mma (stands _ _ _ _ hs'.mem) h).1 (by omega)
    have hmm : x'.m = mm + u := by
      rw [← O.at_meets T hs' hsite, cnt (2 * u) (by omega), hj0]
      obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
      all_goals rfl
    obtain rfl := same_meet hs'.mem (hld u hu) hsite rfl hmm
    exact ⟨_, hs', hregs⟩
  obtain ⟨a, hput⟩ := hA.put
  obtain ⟨w, hw1, hw2⟩ := stmat_vals hS T (O.done.fine _) (O.rec_at hs) hpc hput hj hev
  -- the conversion
  have hq4 : j / 2 < 4 := by omega
  have hcr := List.getElem?_eq_getElem (show j0 + (N - 4 + j / 2) < (runs t).length by omega)
  obtain ⟨ns, W, c1, c2, c3⟩ := alu_regs hS T (O.done.fine _) hcr (hd _ (by omega)) (by have := hA.cvt (j / 2) hq4; rwa [show σ + N - 4 + j / 2 = σ + (N - 4 + j / 2) by omega] at this)
  have hC := kept hS T (O.done.fine _) (j := j0 + (N - 4 + j / 2) + 1) (n := 3 - j / 2) (p := σ + (N - 4 + j / 2 + 1)) (by omega) (fun m hm => by rw [show j0 + (N - 4 + j / 2) + 1 + m = j0 + (N - 4 + j / 2 + 1 + m) by omega, hd _ (by omega)]; omega) (a := γ + j / 2)
    (fun m hm h => by have := hA.keepC (j / 2) hq4 (N - 4 + j / 2 + 1 + m) (by omega) (by omega); rw [← Nat.add_assoc] at this; exact absurd (List.contains_iff_mem.2 h) (by rw [this]; decide))
  rw [show j0 + (N - 4 + j / 2) + 1 + (3 - j / 2) = j0 + N by omega, c3] at hC
  obtain rfl : W = w := by
    have e : [γ, γ + 1, γ + 2, γ + 3].getD (j / 2) 0 = γ + j / 2 := by
      rcases (show j / 2 = 0 ∨ j / 2 = 1 ∨ j / 2 = 2 ∨ j / 2 = 3 by omega) with h | h | h | h <;> rw [h] <;> rfl
    rw [e, hC] at hw1; exact Option.some.inj hw1
  -- what the conversion took
  have arg (j' : Nat) (hj' : j' < 8) (hjj : j' / 2 = j / 2) : ∃ rc' l v m, Seen k d runs P ts t (j0 + 2 * (j' / 4)) ⟨1, 64 * r + 5 + j' / 4 + 4 * h, mm + j' / 4, .tcld (σ + 2 * (j' / 4)) ((wp t - 4) * 2 ^ 21 + 128 * (r / 8 % 2) + 16 * (r % 8) + 8 * h + 2 ^ 20 * (j' / 4))⟩ rc' ∧
      (rc'.unit[0]?).bind (·[j' % 4]?) = some ⟨[l], .read .weak (.feed .tmem) v⟩ ∧ Loaded 4 v m ∧ (T.st (j0 + (N - 4 + j / 2))).regs (α + j' + j' / 4) = some m := by
    obtain ⟨rc', h1, h2⟩ := load (j' / 4) (by omega)
    obtain ⟨l, v, m, h3, h4, h5⟩ := h2 (j' % 4) (Nat.mod_lt _ (by decide))
    refine ⟨rc', l, v, m, h1, h3, h4, ?_⟩
    have := kept hS T (O.done.fine _) (j := j0 + 2 * (j' / 4) + 1) (n := N - 4 + j / 2 - 2 * (j' / 4) - 1) (p := σ + (2 * (j' / 4) + 1)) (by omega) (fun m hm => by rw [show j0 + 2 * (j' / 4) + 1 + m = j0 + (2 * (j' / 4) + 1 + m) by omega, hd _ (by omega)]; omega) (a := α + j' + j' / 4)
      (fun m hm h => by have := hA.keepA j' hj' (2 * (j' / 4) + 1 + m) (by omega) (by omega); rw [← Nat.add_assoc] at this; exact absurd (List.contains_iff_mem.2 h) (by rw [this]; decide))
    rw [show j0 + 2 * (j' / 4) + 1 + (N - 4 + j / 2 - 2 * (j' / 4) - 1) = j0 + (N - 4 + j / 2) by omega] at this
    rw [this, ← h5]; congr 1; omega
  obtain ⟨r0, l0, v0, m0, a1, a2, a3, a4⟩ := arg (2 * (j / 2)) (by omega) (by omega)
  obtain ⟨r1, l1, v1, m1, b1, b2, b3, b4⟩ := arg (2 * (j / 2) + 1) (by omega) (by omega)
  have hns : ns = [m1, m0] := by
    have h1 := (Front.mapM_getElem? c1).1
    have h2 := (Front.mapM_getElem? c1).2
    match ns, h1 with
    | [n1, n0], _ =>
      have e1 := h2 0; have e0 := h2 1
      change (T.st (j0 + (N - 4 + j / 2))).regs (α + (2 * (j / 2) + 1) + (2 * (j / 2) + 1) / 4) = some n1 at e1
      change (T.st (j0 + (N - 4 + j / 2))).regs (α + 2 * (j / 2) + 2 * (j / 2) / 4) = some n0 at e0
      rw [b4] at e1; rw [a4] at e0; cases e1; cases e0; rfl
  subst hns
  by_cases hpar : j % 2 = 0
  · have hj2 : 2 * (j / 2) = j := by omega
    rw [hj2] at a1 a2
    exact ⟨_, _, r0, l0, v0, m0, m1, W, a1, rfl, rfl, ⟨_, rfl⟩, a2, a3, by rw [ite_eq_left hpar]; exact c2, hw2⟩
  · have hj2 : 2 * (j / 2) + 1 = j := by omega
    rw [hj2] at b1 b2
    exact ⟨_, _, r1, l1, v1, m1, m0, W, b1, rfl, rfl, ⟨_, rfl⟩, b2, b3, by rw [ite_eq_right hpar]; exact c2, hw2⟩
end Over
end Lachesis.MoeGemmSecond
