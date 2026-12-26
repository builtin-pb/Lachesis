import Kernels.MegaMoeEightGpus.UseF
import Kernels.MegaMoeEightGpus.FarewellAll
import Kernels.MegaMoeEightGpus.Pull3

/-! # What a kernel only reads of the ranks' words

The words between ranks are read, and not written, by the lines that wait for them alone: the sums at 491, 512, 2721 and 2743, the counts at 588 and 981, the slots at 623, the words for the results at 5857, the ranks' barrier at 1082. Each reads one whole word of its own rank's buffer, strongly and for all devices (`World.reader`); so the three fields `reads`, `readsCounts` and `readsSlots` of `Rooms`. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- Where the ranks' words lie. -/
def Zone (o : Nat) : Prop := 20 ≤ o ∧ o < 28 ∨ 128 ≤ o ∧ o < 192 ∨ 17152 ≤ o ∧ o < 20224 ∨ 33536 ≤ o ∧ o < 33920 ∨ 21140224 ≤ o ∧ o < 47682304
/-- The lines that wait for them. -/
def lookLs : List Nat := [491, 512, 2721, 2743, 588, 981, 5857, 1082, 623]
/-- A store or a `red`. -/
def storeI (p : Nat) : Bool := match line p with | (none, .st ..) => true | (none, .red _ _ _ _ (.alu _) ..) => true | _ => false
theorem zone_lines : (allL.all fun x => ([(20, 28), (128, 192), (17152, 20224), (33536, 33920), (21140224, 47682304)].all fun (a, b) => Nat.ble x.2.2.2 a || Nat.ble b x.2.2.1) || lookLs.any (Nat.beq x.1) || storeI x.1) = true := by decide +kernel

namespace World
/-- What a store's or a `red`'s line records writes. -/
theorem storing_line {e : W.E} {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} (h : W.H.ev e = .own t (t, i) j (.acc b)) (hs : storeI (W.pc t i) = true) : W.H.Writes e := by
  have hr := List.getElem?_eq_getElem (in_run h)
  have hv := valid_of_ev h (by simp) hr
  obtain ⟨_, n, _, e1, h2, h3⟩ := own_pos h
  cases e1
  rw [hr] at h2; cases h2
  obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  have h4 := List.mem_of_getElem? h4
  have h5 := List.mem_of_getElem? h5
  unfold storeI at hs
  split at hs
  · rename_i hl
    obtain ⟨told, pick, hv⟩ := (W.nx hr).step_of hl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨_, -, _, -, _, -, hv, -⟩ := hv
    rw [← hv, List.mem_singleton] at h4; subst h4
    obtain ⟨_, -, h6⟩ := List.mem_map.1 h5
    injection h6 with h6; subst h6
    simp [Exec.Writes, Exec.acc?, h, Op.mapR, Op.writes]
  · rename_i hl
    obtain ⟨told, pick, hv⟩ := (W.nx hr).step_of hl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨_, -, _, -, _, -, _, -, hv, -⟩ := hv
    rw [← hv, List.mem_singleton] at h4; subst h4
    obtain ⟨_, -, h6⟩ := List.mem_map.1 h5
    injection h6 with h6; subst h6
    simp [Exec.Writes, Exec.acc?, h, Op.mapR, Op.writes]
  · cases hs

/-- **A line that polls a word for all devices** reads it whole. -/
theorem spin_looks {a : W.E} {t : Thread k} {i j q o w : Nat} {b : Access Loc Empty .thread} (h : W.H.ev a = .own t (t, i) j (.acc b)) {d : Rd} {x p : Nat} {c : Src Nat} {body : LoopBody Nat} {pos : Bool} (hl : line (W.pc t i) = (none, .spin (.strong d .sys) (.sp .global) w x c body p pos))
    (ha : (W.st t i).val (env k t) c = some (C.buffer k.r q + o)) (hq : q < 8) (ho : o + w ≤ At.size) (h0 : 0 < w) (hw : w ∣ 128) (hm : o % w = 0) : W.H.Looks .sys (wordAt q o w) a := by
  have hr := List.getElem?_eq_getElem (in_run h)
  have hv := valid_of_ev h (by simp) hr
  obtain ⟨_, n, _, e1, h2, h3⟩ := own_pos h
  cases e1
  rw [hr] at h2; cases h2
  obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨told, pick, hv⟩ := (W.nx hr).step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨v, h6, ls, h7, _, -, _, -, hv, -⟩ := hv
  rw [ha] at h6; cases h6
  rw [W.set.bytes_buf t hq ho h0 hw hm] at h7; cases h7
  rw [← hv] at h4
  have h4 := List.mem_of_getElem? h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
  have h5 := List.mem_of_getElem? h5
  rcases h4 with rfl | rfl <;> simp only [List.mem_singleton, Ev.acc.injEq] at h5 <;> subst h5 <;> exact ⟨_, _, _, _, _, _, _, h, fp_word hq h⟩

/-- A word that is read so. -/
def OneWord (k : Job) (C : Calls) (o w : Nat) : Prop := w = 8 ∧ (∃ x < 48, o = At.sum x) ∨ w = 8 ∧ (∃ m < 512, o = 17152 + 8 * m) ∨ w = 8 ∧ (∃ r < 8, o = At.back r) ∨ w = 4 ∧ o = At.signal (C.turn k.j) ∨ w = 4 ∧ ∃ e < 48, ∃ q < 8, ∃ s < 17280, o = At.slot e q s

/-- **What a kernel only reads of the ranks' words it reads word by word, of its own rank's**, at the lines that wait for them. -/
theorem reader (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W) (F : Tails W) (TN : ToldAll W) (S : Sums W) (T : CountsRead W) {e : W.E} {q o : Nat} (hM : W.Mine e) (hr : W.H.Reads e) (hw : ¬W.H.Writes e) (hq : q < 8) (ho : Zone o) (hl : W.H.In e (bufOf q o)) :
    q = k.r ∧ W.X.Act k.j W.me e ∧ ∃ o' w, W.H.Looks .sys (wordAt k.r o' w) e ∧ OneWord k C o' w ∧ o' ≤ o ∧ o < o' + w := by
  have hlow : o < 47682304 := by unfold Zone at ho; omega
  rcases touches F TN hM (.inl hr) hl with ⟨t, i, j, a, L, -, -, x, hx, x1, x2, x3, x4⟩ | ⟨_, _, _, _, _, hm, _⟩ | ⟨t, i, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, h, _, _⟩
  · have h := List.all_eq_true.1 zone_lines x hx
    simp only [Bool.or_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h
    have ev := L.ev
    have hi := in_run ev
    have hp := past_of ev
    have hpc := x1
    rcases h with (h | h) | h
    · exfalso; unfold Zone at ho; omega
    swap
    · exact absurd (storing_line ev (x1 ▸ h)) hw
    -- the event is at the word that the line names
    have fin : ∀ {o' w : Nat}, W.H.Looks .sys (wordAt k.r o' w) e → OneWord k C o' w → q = k.r ∧ W.X.Act k.j W.me e ∧ ∃ o' w, W.H.Looks .sys (wordAt k.r o' w) e ∧ OneWord k C o' w ∧ o' ≤ o ∧ o < o' + w := fun {o' w} h1 h2 => by
      obtain ⟨_, _, _, _, _, _, _, h3, h4⟩ := id h1
      have h5 : bufOf q o ∈ wordAt k.r o' w := by unfold Exec.In at hl; rw [h4] at hl; exact hl
      obtain ⟨b, hb, h6⟩ := mem_word.1 h5
      have h7 : q = k.r ∧ o = o' + b := by injection h6 with _ h6; injection h6 with h6 h7; exact ⟨h6, h7⟩
      exact ⟨h7.1, act_of ev (by unfold Exec.tcgen05; rw [h3]), o', w, h1, h2, by omega, by omega⟩
    have hB := (W.set.buf_low W.set.gpu).1
    have hpoll : ∀ P ∈ pollsT, W.pc t i = P.p → q = k.r ∧ W.X.Act k.j W.me e ∧ ∃ o' w, W.H.Looks .sys (wordAt k.r o' w) e ∧ OneWord k C o' w ∧ o' ≤ o ∧ o < o' + w := fun P hP h => by
      obtain ⟨h48, c, u0, u1, pk, hrec, -⟩ := at_poll hP hi hp h
      refine fin (o' := At.sum (P.off + ln t)) (w := 8) ?_ (.inl ⟨rfl, _, h48, rfl⟩)
      rcases duo_ev ev hi hrec with ⟨-, h6⟩ | ⟨-, h6⟩ <;> rw [h6] at ev <;> exact ⟨_, _, _, _, _, _, _, ev, fp_word W.set.gpu ev⟩
    have hcount : W.pc t i = 588 ∨ W.pc t i = 981 → q = k.r ∧ W.X.Act k.j W.me e ∧ ∃ o' w, W.H.Looks .sys (wordAt k.r o' w) e ∧ OneWord k C o' w ∧ o' ≤ o ∧ o < o' + w := fun h => by
      obtain ⟨m, hm, c, x, y, z, hl', ha⟩ := count_reads hi hp h
      exact fin (spin_looks ev hl' ha W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)) (.inr (.inl ⟨rfl, m, hm, rfl⟩))
    simp only [lookLs, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_dec, decide_eq_true_eq, x1] at h
    rcases h with h | h | h | h | h | h | h | h | h
    · exact hpoll _ (.head _) h
    · exact hpoll _ (.tail _ (.head _)) h
    · exact hpoll _ (.tail _ (.tail _ (.head _))) h
    · exact hpoll _ (.tail _ (.tail _ (.tail _ (.head _)))) h
    · exact hcount (.inl h)
    · exact hcount (.inr h)
    · obtain ⟨-, -, ⟨x, y, z, l⟩, -⟩ := spin_lines
      obtain ⟨r, hr, ha⟩ := fetch_at Kn hi hp h
      exact fin (spin_looks ev ((congrArg line h).trans l) (o := 128 + 8 * r) (by rw [ha, Nat.add_assoc]) W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)) (.inr (.inr (.inl ⟨rfl, r, hr, rfl⟩)))
    · obtain ⟨-, -, c, u0, u1, hrec, -⟩ := at1082 U B hi hp h
      refine fin (o' := At.signal (C.turn k.j)) (w := 4) ?_ (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
      rcases duo_ev ev hi hrec with ⟨-, h6⟩ | ⟨-, h6⟩ <;> rw [h6] at ev <;> exact ⟨_, _, _, _, _, _, _, ev, fp_word W.set.gpu ev⟩
    · obtain ⟨e', he, q', hq', s, hs, ha⟩ := poll623 S T hi hp h
      have hs : s < 17280 := by have : C.sent k.j q' k.r e' ≤ 12288 := W.X.sent_le k.j ⟨q', hq'⟩ k.r e'; omega
      have N := W.nx (List.getElem?_eq_getElem hi)
      have ha' : (W.st t i).val (env k t) (.disp 470 64 0) = some (C.buffer k.r k.r + At.slot e' q' s) := by
        rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 623 from h]; exact wait623.2), ha]
      exact fin (spin_looks ev ((congrArg line h).trans l623) ha' W.set.gpu (by unfold At.slot At.size; omega) (by decide) (by decide) (by unfold At.slot; omega)) (.inr (.inr (.inr (.inr ⟨rfl, e', he, q', hq', s, hs, rfl⟩))))
  · exact absurd hm.symm (tensor_ne hq)
  · exfalso
    rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h⟩ | ⟨_, _, hm⟩
    · omega
    · omega
    · unfold At.token at h; omega
    · exact tensor_ne hq hm.symm
  · exact absurd h hw

/-- **`Rooms.reads`.** -/
theorem room_reads (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W) (TN : ToldAll W) (S : Sums W) (T : CountsRead W) {e : W.E} {l : Loc} {ω : Ranks.Word 8 (Fin 48) (Fin 2)} (hM : W.Mine e) (hr : W.H.Reads e) (hw : ¬W.H.Writes e) (hω : l ∈ Run.words ω) (hl : W.H.In e l) (r : Fin 8) (hrk : r.val = k.r) : W.X.ranks.Used k.j r ω e := by
  obtain rfl : r = W.me := Fin.ext hrk
  have F : Tails W := fun hi hp => tail_src hi hp
  cases ω with
  | total d x =>
    have hx := x.isLt
    obtain ⟨b, hb, rfl⟩ := mem_word.1 hω
    obtain ⟨h1, h2, o', w, h3, h4, h5, h6⟩ := reader U B Kn F TN S T hM hr hw d.isLt (by unfold Zone At.sum; omega) hl
    have hd : W.me = d := Fin.ext h1.symm
    obtain ⟨rfl, rfl⟩ : w = 8 ∧ o' = At.sum x := by
      have := (C.turn k.j).isLt
      rcases h4 with ⟨rfl, x', hx', rfl⟩ | ⟨rfl, m, hm, rfl⟩ | ⟨rfl, r', hr', rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, e', he', q', hq', s', hs', rfl⟩ <;> simp only [At.sum, At.count, At.back, At.signal, At.slot] at h5 h6 ⊢ <;> first | omega | exact ⟨trivial, by omega⟩ | exact ⟨trivial, by omega, by omega⟩
    exact .inr ⟨hd, .inr (.inl ⟨hd ▸ h2, by rw [show wordAt k.r = wordAt d.val from by rw [h1]] at h3; exact h3⟩)⟩
  | ready d s =>
    have hs := s.isLt
    obtain ⟨b, hb, rfl⟩ := mem_word.1 hω
    obtain ⟨h1, h2, o', w, h3, h4, h5, h6⟩ := reader U B Kn F TN S T hM hr hw d.isLt (by unfold Zone At.back; omega) hl
    have hd : W.me = d := Fin.ext h1.symm
    obtain ⟨rfl, rfl⟩ : w = 8 ∧ o' = At.back s := by
      have := (C.turn k.j).isLt
      rcases h4 with ⟨rfl, x', hx', rfl⟩ | ⟨rfl, m, hm, rfl⟩ | ⟨rfl, r', hr', rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, e', he', q', hq', s', hs', rfl⟩ <;> simp only [At.sum, At.count, At.back, At.signal, At.slot] at h5 h6 ⊢ <;> first | omega | exact ⟨trivial, by omega⟩ | exact ⟨trivial, by omega, by omega⟩
    exact .inr ⟨hd, .inr (.inr ⟨hd ▸ h2, by rw [show wordAt k.r = wordAt d.val from by rw [h1]] at h3; exact h3⟩)⟩
  | signal d p =>
    have hp := p.isLt
    obtain ⟨b, hb, rfl⟩ := mem_word.1 hω
    obtain ⟨h1, h2, o', w, h3, h4, h5, h6⟩ := reader U B Kn F TN S T hM hr hw d.isLt (by unfold Zone At.signal; omega) hl
    have hd : W.me = d := Fin.ext h1.symm
    obtain ⟨rfl, rfl, h7⟩ : w = 4 ∧ o' = At.signal p ∧ p.val = (C.turn k.j).val := by
      have := (C.turn k.j).isLt
      rcases h4 with ⟨rfl, x', hx', rfl⟩ | ⟨rfl, m, hm, rfl⟩ | ⟨rfl, r', hr', rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, e', he', q', hq', s', hs', rfl⟩ <;> simp only [At.sum, At.count, At.back, At.signal, At.slot] at h5 h6 ⊢ <;> first | omega | exact ⟨trivial, by omega⟩ | exact ⟨trivial, by omega, by omega⟩
    have h7 : p = C.turn k.j := Fin.ext h7
    exact ⟨⟨k.j / 2, by rw [h7]; exact Run.call_turn k.j⟩, .inr ⟨hd, .inr ⟨hd ▸ h2, by rw [show wordAt k.r = wordAt d.val from by rw [h1]] at h3; exact h3⟩⟩⟩

/-- **`Rooms.readsCounts`.** -/
theorem room_readsCounts (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W) (TN : ToldAll W) (S : Sums W) (T : CountsRead W) {e : W.E} {l : Loc} {w : Fin 8 × Fin 48 × Fin 8} (hM : W.Mine e) (hr : W.H.Reads e) (hw : ¬W.H.Writes e) (hω : l ∈ (W.X.letters (Run.counts C)).fp w) (hl : W.H.In e l) : w.1.val = k.r ∧ (W.X.letters (Run.counts C)).read w k.j e := by
  obtain ⟨d, x, y⟩ := w
  have hx := x.isLt; have hy := y.isLt
  have hω : l ∈ wordAt d (At.count x y) 8 := hω
  obtain ⟨b, hb, rfl⟩ := mem_word.1 hω
  obtain ⟨h1, h2, o', w, h3, h4, h5, h6⟩ := reader U B Kn (fun hi hp => tail_src hi hp) TN S T hM hr hw d.isLt (by unfold Zone At.count; omega) hl
  have hd : W.me = d := Fin.ext h1.symm
  obtain ⟨rfl, rfl⟩ : w = 8 ∧ o' = At.count x y := by
      have := (C.turn k.j).isLt
      rcases h4 with ⟨rfl, x', hx', rfl⟩ | ⟨rfl, m, hm, rfl⟩ | ⟨rfl, r', hr', rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, e', he', q', hq', s', hs', rfl⟩ <;> simp only [At.sum, At.count, At.back, At.signal, At.slot] at h5 h6 ⊢ <;> first | omega | exact ⟨trivial, by omega⟩ | exact ⟨trivial, by omega, by omega⟩
  exact ⟨h1, hd ▸ h2, by rw [show wordAt k.r = wordAt d.val from by rw [h1]] at h3; exact h3⟩

/-- **`Rooms.readsSlots`.** -/
theorem room_readsSlots (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W) (TN : ToldAll W) (S : Sums W) (T : CountsRead W) {e : W.E} {l : Loc} {w : Fin 8 × Fin 48 × Fin 8 × Fin 17280} (hM : W.Mine e) (hr : W.H.Reads e) (hw : ¬W.H.Writes e) (hω : l ∈ (W.X.letters (Run.slots C)).fp w) (hl : W.H.In e l) : w.1.val = k.r ∧ (W.X.letters (Run.slots C)).read w k.j e := by
  obtain ⟨d, x, y, s⟩ := w
  have hx := x.isLt; have hy := y.isLt; have hs := s.isLt
  have hω : l ∈ wordAt d (At.slot x y s) 4 := hω
  obtain ⟨b, hb, rfl⟩ := mem_word.1 hω
  obtain ⟨h1, h2, o', w, h3, h4, h5, h6⟩ := reader U B Kn (fun hi hp => tail_src hi hp) TN S T hM hr hw d.isLt (by unfold Zone At.slot; omega) hl
  have hd : W.me = d := Fin.ext h1.symm
  obtain ⟨rfl, rfl⟩ : w = 4 ∧ o' = At.slot x y s := by
      have := (C.turn k.j).isLt
      rcases h4 with ⟨rfl, x', hx', rfl⟩ | ⟨rfl, m, hm, rfl⟩ | ⟨rfl, r', hr', rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, e', he', q', hq', s', hs', rfl⟩ <;> simp only [At.sum, At.count, At.back, At.signal, At.slot] at h5 h6 ⊢ <;> first | omega | exact ⟨trivial, by omega⟩ | exact ⟨trivial, by omega, by omega⟩
  exact ⟨h1, hd ▸ h2, by rw [show wordAt k.r = wordAt d.val from by rw [h1]] at h3; exact h3⟩
end World
end Lachesis.MegaMoeEightGpus
