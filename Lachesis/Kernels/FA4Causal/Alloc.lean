import Kernels.FA4Causal.CellsProt
import Proofs.Kit.Warp.Protect
import Proofs.Kit.RegisterRound

/-! # The block's allocator, its warps' meetings and `setmaxnreg` rounds, and barriers 0 and 2 are used well -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- The line at which a warp sets its registers, and the part of its entry's place. -/
def regLine (w : Nat) : Nat := if 12 ≤ w then 177 else if 8 ≤ w then 4434 else 1383
def regPart (w : Nat) : Nat := if 12 ≤ w then 23 else 30
def Regs (w : Nat) (x : Entry) : Prop := match x.act with | .regs s => s = regLine w ∧ x.place = (0, regPart w, 0) | _ => True

section
variable {c : Nat} {Wo : World} {w l : Nat}
set_option maxHeartbeats 1000000 in
theorem regs_all (hw : w < 16) : Each (Regs w) (prog k q c Wo w l) := by
  refine each_prog hw ?_ ?_ ?_ ?_ ?_ ?_
  · unfold start; each
    all_goals first | trivial | (refine ⟨?_, ?_⟩ <;> simp [regLine, regPart, Entry.place, *])
  · intro h; unfold start0; each
    all_goals first | trivial | (refine ⟨?_, ?_⟩ <;> simp only [regLine, regPart, Entry.place, show ¬12 ≤ w by omega, show ¬8 ≤ w by omega, ↓reduceIte])
  · intro h h'; unfold start8; each
    all_goals first | trivial | (refine ⟨?_, ?_⟩ <;> simp only [regLine, regPart, Entry.place, show ¬12 ≤ w by omega, h, ↓reduceIte])
  · intro h; unfold start12; each
    all_goals trivial
  · intro t _ m; unfold step
    split_ifs with h1 h2 h3 h4 h5
    · unfold step0 part0 soft answer; each
      all_goals trivial
    · unfold step8 part8 scale_ again layOut answer; each
      all_goals trivial
    · unfold step12 part12 weigh eight six done_ answer; each
      all_goals trivial
    · unfold step13 answer; each
      all_goals trivial
    · unfold step14 part14 bring bringQ answer; each
      all_goals trivial
    · unfold step15 answer; each
      all_goals trivial
  · unfold fin; split_ifs
    · unfold fin0; each
      all_goals trivial
    · unfold fin8; each
      all_goals trivial
    · unfold fin12; each
      all_goals trivial
    · unfold fin14; each
      all_goals trivial
    · exact .nil
theorem regs_in (hw : w < 16) : (⟨0, regPart w, 0, .regs (regLine w)⟩ : Entry) ∈ prog k q c Wo w l := by
  rcases show w < 8 ∨ (8 ≤ w ∧ w < 12) ∨ 12 ≤ w by omega with h | h | h
  · refine in_before (List.mem_append_right _ ?_)
    rw [ite_eq_left h, regLine, regPart, ite_eq_right (show ¬12 ≤ w by omega), ite_eq_right (show ¬8 ≤ w by omega), ite_eq_right (show ¬12 ≤ w by omega)]; exact .head _
  · refine in_before (List.mem_append_right _ ?_)
    rw [ite_eq_right (by omega), ite_eq_left h.2, regLine, regPart, ite_eq_right (show ¬12 ≤ w by omega), ite_eq_left h.1, ite_eq_right (show ¬12 ≤ w by omega)]; exact .head _
  · refine in_before (List.mem_append_left _ ?_)
    unfold start
    refine List.mem_append_right _ ?_
    rw [ite_eq_left h, regLine, regPart, ite_eq_left h, ite_eq_left h]; exact .head _
end

/-- The uses of a block's allocator: all by one lane, in this order. -/
inductive Alo (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c : Nat) (e : E) : Prop
  | grant {t x i s b v} (D : Do k q runs P ts F' H t x i 2 (.acc ⟨[.alloc c 1], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩) e) (hx : x.act = .alloc s) (h0 : ln t = 0) (hc : t.1.val = c)
  | relinq {t x i s v} (D : Do k q runs P ts F' H t x i 2 (.acc ⟨[.alloc c 1], .rmw .weak (.relinquish 0) none v⟩) e) (hx : x.act = .relinq s) (h0 : ln t = 0) (hc : t.1.val = c)
  | free {t x i s v} (D : Do k q runs P ts F' H t x i 2 (.acc ⟨[.alloc c 1], .rmw .weak (.dealloc 0 0 16) none v⟩) e) (hx : x.act = .dealloc s) (h0 : ln t = 0) (hc : t.1.val = c)

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' m n p c g s : Nat} {x x' xa : Item} {rc : Rec} {e e' a b f : E} {y y' : Ev Loc} {en en' : Entry} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H

/-- In a run that is over every entry has its record, and what the record holds an event. -/
theorem seen_all (hF : F' t = []) (hx : en ∈ prog k q t.1 (wld runs t) (wp t) (ln t)) : ∃ i m r, Seen k q runs P ts F' t i ⟨en, m⟩ r := by
  obtain ⟨m, hm⟩ := item_mem hx 0
  have hf := (W.L t).path.split
  rw [hF, List.append_nil] at hf
  have hm : (⟨en, m⟩ : Item) ∈ plan q runs t := hm
  rw [hf.1] at hm
  obtain ⟨o, ho, ho'⟩ := List.mem_filterMap.1 hm
  obtain rfl : o = some ⟨en, m⟩ := ho'
  obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 ho
  have hl : i' < (P t).length := by rw [← hf.2]; exact (List.getElem?_eq_some_iff.1 hi').1
  have hr := List.getElem?_eq_getElem hl
  rcases (W.L t).path.at hr with ⟨h3, -⟩ | ⟨x', -, h3, hd, -⟩ <;> rw [hi'] at h3 <;> cases h3
  exact ⟨i', m, _, .inl hi', in_runs W.V W.L hr, hd⟩

theorem word_use (hi : ¬H.IsInit e) (hl : H.In e l) (h1 : ∀ c p, l ≠ sm c p) (h2 : ∀ c r p, l ≠ .cell c r p) (h3 : ∀ i o, l ≠ .heap i o) (h4 : ¬Fixed l) (h5 : ∀ c w m, l ≠ .meet c w full m) (hm : H.IsMemOp e) :
    ∃ t x i j b, Doo t x i j (.acc b) e ∧ OAcc k q t.1 (wp t) (ln t) x.m x.act j b ∧ l ∈ b.fp := by
  have nb {c' o n : Nat} (h : l ∈ by_ c' o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; exact h1 _ _ h
  have nh {o : Nat} (h : k.allocLoc 1 o = some l) : False := by obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h; exact h3 _ _ h
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    have hl' : l ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, i, rfl, D, ha⟩ | ⟨-, -, h⟩ | h | h
      · exact ⟨t, x, i, k1, b, D, ha, hl'⟩
      · exact (h4 (h _ hl')).elim
      · simp only [Ev.fp] at hl'; rw [h] at hl'; cases hl'
      · obtain ⟨_, _, _, h⟩ := h _ hl'; exact (h5 _ _ _ h).elim
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, acc?, hev] at hm
  | unit i0 b =>
    exfalso
    have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, x, i, j, op, b0, hw⟩ | ⟨h, -⟩
    swap; · obtain ⟨_, _, _, h⟩ := h _ hl'; exact h2 _ _ _ h
    rw [hw.fp] at hl'
    have ha := hw.acc
    generalize x.act = act at ha
    have prod {c a0 : Nat} {A B : Fp} {tm ac : Bool} {U : List (Access Loc Nat .unit)} (hU : Product c a0 A B tm ac U) (hj : U[j]? = some b0) (hA : l ∉ A) (hB : l ∉ B) : False := by
      obtain ⟨vA, vB, vC, ws, f, -, rfl, -⟩ := hU
      have pl : l ∉ plate c a0 := fun h => by obtain ⟨_, -, _, -, h⟩ := in_plate.1 h; exact h2 _ _ _ h
      rcases List.mem_append.1 (List.mem_of_getElem? hj) with h | h
      · rcases List.mem_append.1 h with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> [exact hA hl'; exact hB hl']
        · split at h
          · obtain rfl := List.mem_singleton.1 h; exact pl hl'
          · cases h
      · obtain rfl := List.mem_singleton.1 h; exact pl hl'
    have nr {c o i : Nat} : l ∉ rowsOf c o i := fun h => by
      unfold rowsOf at h; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
      obtain ⟨_, -, _, -, _, -, h⟩ := h; exact h1 _ _ h.symm
    have nc {c o i : Nat} : l ∉ colsOf c o i := fun h => by
      unfold colsOf at h; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
      obtain ⟨_, -, _, -, _, -, h⟩ := h; exact h1 _ _ h.symm
    have np {c u i : Nat} : l ∉ probOf c u i := fun h => by obtain ⟨_, -, _, -, h⟩ := mem_prob.1 h; exact h2 _ _ _ h
    cases ha with
    | loadS | commit | askS | askW => exact nb hl'
    | loadW hm => exact nb ((hm.whole _).1 (.inl hl'))
    | loadZ hm _ => exact nb ((hm.whole _).1 (.inr hl'))
    | storeR hm => exact nb (hm.source _ hl')
    | loadR hm => obtain ⟨_, _, _, h⟩ := hm.source _ hl'; exact nh h.2.2.2.2
    | storeW hm => obtain ⟨_, _, _, -, -, -, h⟩ := (hm.place _).1 hl'; exact nh h.2.2.2
    | tcld | tcst => exact h2 _ _ _ (List.mem_singleton.1 hl')
    | scores hU hj => exact prod hU hj nr nr
    | sums hU hj => exact prod hU hj np nc

omit W in
theorem not_fixed (h : ∀ n o, l ≠ .byte n none o) : ¬Fixed l := fun ⟨_, _, _, _, e⟩ => h _ _ e

/-! ## The allocator -/

set_option quotPrecheck false in
local notation "Aloc" => Alo k q runs P ts F' H

theorem alo_at (hi : ¬H.IsInit e) (hl : H.In e (.alloc c 1)) (hm : H.IsMemOp e) : Aloc c e := by
  obtain ⟨t, x, i, j, b, D, ha, hf⟩ := W.word_use hi hl (fun _ _ h => by rw [sm_eq] at h; cases h) nofun nofun (not_fixed nofun) nofun hm
  have nb {c' o n : Nat} (h : Loc.alloc c 1 ∈ by_ c' o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h
  have nc {c' : Nat} (h : Loc.alloc c 1 ∈ cells c') : False := by obtain ⟨_, -, _, -, h⟩ := in_cells.1 h; cases h
  generalize hx : x.act = act at ha
  have two {l1 l2 : Loc} (h : l1 ∈ [l2]) : l1 = l2 := List.mem_singleton.1 h
  cases ha
  case room h0 => cases two hf; exact .grant D hx h0 rfl
  case relinq h0 => cases two hf; exact .relinq D hx h0 rfl
  case free h0 => cases two hf; exact .free D hx h0 rfl
  case stl hg =>
    exfalso
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hf
    obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte (hg.2 n _ hn); cases h
  case init | test | wait | arrive | told | handle | ld | st | stv | handleW => exact (nb hf).elim
  case grant | freeCells => exact (nc hf).elim
  all_goals cases two hf

/-- What an entry of the allocator's is: whose, and where. -/
theorem alo_place (D : Doo t x i j y e) : (∀ s, x.act = .alloc s → wp t = 12 ∧ x.place = (0, 30, 0)) ∧ (∀ s, x.act = .relinq s → wp t = 12 ∧ x.place = ((wld runs t).T + 1, 0, 0)) ∧ ∀ s, x.act = .dealloc s → wp t = 12 ∧ x.place = ((wld runs t).T + 1, 0, 2) := by
  have hr := W.rare_ D
  unfold Rarely at hr
  exact ⟨fun s h => by rw [h] at hr; exact hr, fun s h => by rw [h] at hr; exact hr, fun s h => by rw [h] at hr; exact hr⟩

theorem alo_mod (h : Aloc c e) : ¬H.IsInit e ∧ H.fp e = [.alloc c 1] ∧ H.Reads e ∧ H.Writes e ∧ H.obj e = true ∧ H.proxy e = .generic := by
  cases h with
  | grant D | relinq D | free D => exact ⟨not_init_own D.ev, by simp [Exec.fp, D.ev, Ev.fp], by simp [Exec.Reads, acc?, D.ev, Op.reads], by simp [Exec.Writes, acc?, D.ev, Op.writes], by simp [Exec.obj, acc?, D.ev, Op.obj, Upd.obj], proxy_own D.ev⟩

/-- One lane's two steps are in the order of their entries. -/
theorem alo_po {b1 b2 : Access Loc Empty .thread} (D : Doo t x i j (.acc b1) a) (D' : Doo u x' i' j' (.acc b2) b) (h : wp t = 12 ∧ ln t = 0 ∧ t.1.val = c) (h' : wp u = 12 ∧ ln u = 0 ∧ u.1.val = c) (hl : x.toEntry.lt x'.toEntry) (ha : H.proxy a = .generic) (hb : H.proxy b = .generic) : H.Cause a b ∧ a ≠ b := by
  obtain rfl : u = t := thr_ext (h'.2.2.trans h.2.2.symm) (h'.1.trans h.1.symm) (h'.2.1.trans h.2.1.symm)
  have hlt := W.lt_ D D' hl
  have hne : a ≠ b := by rintro rfl; have := D.ev.symm.trans D'.ev; simp at this; omega
  exact ⟨(BaseCause.of_po_acc (W.po_ D D' (.inl hlt)) D.ev D'.ev).cause hne ha hb, hne⟩

/-! ## Meetings -/

/-- A meeting's word is used well. -/
theorem protect_meeting {done : Prop} (c w m : Nat) : H.Protected (.meet c w full m) done := by
  have hc := Warp.meet_counted (.unpaired W.set.dec.paired) W.V.later W.he c w full m
  exact .resource (by rw [(W.space_ _).1]; rfl) hc.reads hc.atomic (fun _ hl _ h => hc.defined W.he W.ha hl h) (fun _ _ hw _ hl _ => hc.owed W.he W.ha hw hl)

/-! ## Barriers 0 and 2 -/

/-- A barrier of the block that is used as `Uses` says is used well. -/
theorem protect_gate {done : Prop} {b : BarId} {n n' : Nat} (U : Uses H runs c b n n') : H.Protected (.bar c b) done := by
  have mode {e : E} (hi : ¬H.IsInit e) (hl : H.In e (.bar c b)) (hm : H.IsMemOp e) : H.Reads e ∧ H.obj e = true ∧ H.fp e = [.bar c b] := by
    obtain ⟨t, x, i, j, a, D, ha, hf⟩ := W.word_use hi hl (fun _ _ h => by rw [sm_eq] at h; cases h) nofun nofun (not_fixed nofun) nofun hm
    have nb {c' o n : Nat} (h : Loc.bar c b ∈ by_ c' o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h
    have nc {c' : Nat} (h : Loc.bar c b ∈ cells c') : False := by obtain ⟨_, -, _, -, h⟩ := in_cells.1 h; cases h
    generalize hx : x.act = act at ha
    have two {l1 l2 : Loc} (h : l1 ∈ [l2]) : l1 = l2 := List.mem_singleton.1 h
    cases ha
    case barA => cases two hf; exact ⟨by simp [Exec.Reads, acc?, D.ev, Op.reads], by simp [Exec.obj, acc?, D.ev, Op.obj, Upd.obj], by simp [Exec.fp, D.ev, Ev.fp]⟩
    case barW => cases two hf; exact ⟨by simp [Exec.Reads, acc?, D.ev, Op.reads], by simp [Exec.obj, acc?, D.ev, Op.obj, Cond.obj], by simp [Exec.fp, D.ev, Ev.fp]⟩
    case stl hg =>
      exfalso
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hf
      obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte (hg.2 n _ hn); cases h
    case init | test | wait | arrive | told | handle | ld | st | stv | handleW => exact (nb hf).elim
    case grant | freeCells => exact (nc hf).elim
    all_goals cases two hf
  have R := W.V.gate_rules U
  have at_ {e : E} (hi : ¬H.IsInit e) (hl : H.In e (.bar c b)) (hm : H.IsMemOp e) := W.V.at_gate U hi (.inr (.inl (mode hi hl hm).2.1)) hl
  refine .resource (by rw [(W.space_ _).1]; rfl) (fun hm hi hl => ⟨(mode hi hl hm).1, (mode hi hl hm).2.1⟩) (fun hm hm' hi hj hl hl' => .inr ⟨(mode hi hl hm).2.1, (mode hj hl' hm').2.1, fun l => by rw [Exec.In, Exec.In, (mode hi hl hm).2.2, (mode hj hl' hm').2.2]⟩) (fun {e} hi hl op hop => ?_) fun _ a hw hi hl _ => ?_
  · have hm := (acc_mem hop).2
    obtain ⟨t, i, j, u, hn, ⟨m, h⟩ | ⟨m, h⟩⟩ := at_ hi hl hm
    · exact ((R.good W.ha e).arr (w := ()) (m := m) ⟨t, i, j, u, h, rfl, hn⟩).defined op hop
    · have hW : (gatePlan H runs c b n n').wait () m e := ⟨t, i, j, u, h⟩
      obtain ⟨z0, hz⟩ := R.word () ⟨e, .inr ⟨m, hW⟩⟩
      have hr : (gatePlan H runs c b n n').Reading H z0 e := ⟨trivial, (mode hi hl hm).1, hi, .inl (mode hi hl hm).2.1, hz.wait e ⟨m, hW⟩⟩
      obtain ⟨s, hs⟩ := hz.source R W.ha hr
      have ih : (gatePlan H runs c b n n').EarlierGood H e := fun _ _ => R.good W.ha _
      obtain ⟨m', S, hh⟩ := ih.history R W.ha hz hr hs
      have hrv := hh.read W.ha hz hr hs
      obtain ⟨v, hv⟩ := h.ev
      simp [Exec.rv, acc?, hv, waitEv, Op.mapR, Op.rv?] at hrv
      subst hrv
      simp [acc?, hv, waitEv, Op.mapR] at hop; subst hop
      simp [Op.defined, Cond.eval, Mode.state, gatePlan]
  · obtain ⟨t, i, j, u, hn, ⟨m, h⟩ | ⟨m, h⟩⟩ := at_ hi hl (.inr hw)
    · obtain ⟨m', S, hh⟩ := ((R.good W.ha a).arr (w := ()) (m := m) ⟨t, i, j, u, h, rfl, hn⟩).history
      rw [hh.value]; rfl
    · obtain ⟨v, hv⟩ := h.ev
      simp [Exec.Writes, acc?, hv, waitEv, Op.writes] at hw

/-- **Barriers 0 and 2 are used well.** -/
theorem protect_bar0 {done : Prop} (c : Nat) : H.Protected (.bar c 0) done := W.protect_gate (uses0 W.V W.L (W.clean 1 c) le_rfl)
theorem protect_bar2 {done : Prop} (c : Nat) : H.Protected (.bar c 2) done := W.protect_gate (uses2 W.V W.L (W.clean 1 c) le_rfl)

/-! ## The rounds of `setmaxnreg` -/

/-- An access of a warpgroup's word is a lane's one `setmaxnreg`. -/
theorem wg_at (hi : ¬H.IsInit e) (hl : H.In e (.wg c g)) (hm : H.IsMemOp e) : ∃ t x i v, Doo t x i 2 (.acc ⟨[.wg c g], .rmw .weak (.wg (regLine (wp t)) (32 * (wp t % 4) + ln t) (2 ^ 128 - 1)) none v⟩) e ∧ t.1.val = c ∧ wp t / 4 = g ∧ x.place = (0, regPart (wp t), 0) ∧ ∃ s, x.act = .regs s := by
  obtain ⟨t, x, i, j, a, D, ha, hf⟩ := W.word_use hi hl (fun _ _ h => by rw [sm_eq] at h; cases h) nofun nofun (not_fixed nofun) nofun hm
  have nb {c' o n : Nat} (h : Loc.wg c g ∈ by_ c' o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; rw [sm_eq] at h; cases h
  have nc {c' : Nat} (h : Loc.wg c g ∈ cells c') : False := by obtain ⟨_, -, _, -, h⟩ := in_cells.1 h; cases h
  generalize hx : x.act = act at ha
  have two {l1 l2 : Loc} (h : l1 ∈ [l2]) : l1 = l2 := List.mem_singleton.1 h
  cases ha
  case wg s v =>
    cases two hf
    obtain ⟨⟨_, hs⟩, -⟩ := id D
    have hr : Regs (wp t) x.toEntry := (regs_all (W.wp_lt t)).all _ (W.ent hs.came)
    unfold Regs at hr; rw [hx] at hr
    obtain ⟨rfl, hpl⟩ := hr
    exact ⟨t, x, i, v, D, rfl, rfl, hpl, _, hx⟩
  case stl hg =>
    exfalso
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hf
    obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte (hg.2 n _ hn); cases h
  case init | test | wait | arrive | told | handle | ld | st | stv | handleW => exact (nb hf).elim
  case grant | freeCells => exact (nc hf).elim
  all_goals cases two hf

/-- **A warpgroup's word is used well.** -/
theorem protect_wg (hX : (k.prog d).Executes runs H) (hL : (k.prog d).Complete runs → ∀ t, runs t ≠ [] → F' t = [] ∧ Exited (env k d t) (z t))
    (hB : (k.prog d).Complete runs → ∀ t u : Thread k, t.1 = u.1 → runs t ≠ [] → runs u ≠ []) : H.Protected (.wg c g) ((k.prog d).Complete runs) := by
  classical
  have hfin : Set.Finite {e | ¬H.IsInit e ∧ H.Writes e ∧ H.In e (.wg c g)} := W.he.finite_noninitial.subset fun e h => h.1
  have hA : ∀ e, e ∈ hfin.toFinset ↔ ¬H.IsInit e ∧ H.Writes e ∧ H.In e (.wg c g) := fun e => by simp
  let bit : E → Nat := fun e => match H.ev e with | .own _ _ _ (.acc ⟨_, .rmw _ (.wg _ b _) _ _⟩) => b | _ => 0
  have hbit {e : E} {t : Thread k} {r : Thread k × Nat} {j s b m : Nat} {fp : Fp} {v : Val} (h : H.ev e = .own t r j (.acc ⟨fp, .rmw .weak (.wg s b m) none v⟩)) : bit e = b := by simp only [bit, h]
  have line {w : Nat} (h : w / 4 = g) : regLine w = regLine (4 * g) := by unfold regLine; subst h; split_ifs <;> first | rfl | omega
  have hmask : ∀ b, (2 ^ 128 - 1).testBit b = decide (b < 128) := fun b => Nat.testBit_two_pow_sub_one ..
  have hl32 (t : Thread k) : ln t < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨h1, h2⟩ := register_round W.ha (l := .wg c g) (A := hfin.toFinset) (site := regLine (4 * g)) (mask := 2 ^ 128 - 1) (bit := bit)
    (fun w hi hl => by rw [W.init_val hi hl]; rfl)
    (fun w hw hl => by by_cases hi : H.IsInit w <;> [exact .inl hi; exact .inr ((hA w).2 ⟨hi, hw, hl⟩)])
    (fun a ha => by
      obtain ⟨hi, hw, hl⟩ := (hA a).1 ha
      obtain ⟨t, x, i, v, D, hct, hgt, -⟩ := W.wg_at hi hl (.inr hw)
      rw [hbit D.ev, ← line hgt]
      exact ⟨t, _, _, v, D.ev⟩)
    (fun a ha => by
      obtain ⟨hi, hw, hl⟩ := (hA a).1 ha
      obtain ⟨t, x, i, v, D, hct, hgt, -⟩ := W.wg_at hi hl (.inr hw)
      rw [hbit D.ev, hmask]; have := hl32 t; simp; omega)
    (fun a ha a' ha' e => by
      obtain ⟨hi, hw, hl⟩ := (hA a).1 ha
      obtain ⟨hi', hw', hl'⟩ := (hA a').1 ha'
      obtain ⟨t, x, i, v, D, hct, hgt, hpl, s, hx⟩ := W.wg_at hi hl (.inr hw)
      obtain ⟨t', x', i', v', D', hct', hgt', hpl', s', hx'⟩ := W.wg_at hi' hl' (.inr hw')
      rw [hbit D.ev, hbit D'.ev] at e
      have b1 := hl32 t; have b2 := hl32 t'
      obtain rfl : t' = t := thr_ext (hct'.trans hct.symm) (by omega) (by omega)
      obtain ⟨⟨rc, hs⟩, e1⟩ := D; obtain ⟨⟨rc', hs'⟩, e2⟩ := D'
      obtain ⟨rfl, rfl⟩ := W.one hs.came hs'.came (hpl.trans hpl'.symm)
      obtain ⟨y, hy⟩ : ∃ y, rc.own[2]? = some [y] := by
        have hd := hs.is
        unfold Is at hd; rw [hx] at hd; cases hd; exact ⟨_, rfl⟩
      obtain ⟨_, _, heq, hr1, j1, hj1⟩ := W.V.of_own e1
      cases heq
      rw [hs.rec_] at hr1; cases hr1
      rw [hy] at hj1
      rcases j1 with _ | j1 <;> simp at hj1
      subst hj1
      exact (W.V.once e1 e2 hs.rec_ hy).1)
  have mode {e : E} (hi : ¬H.IsInit e) (hl : H.In e (.wg c g)) (hm : H.IsMemOp e) : H.Reads e ∧ H.Writes e ∧ H.obj e = true ∧ H.fp e = [.wg c g] := by
    obtain ⟨t, x, i, v, D, -⟩ := W.wg_at hi hl hm
    exact ⟨by simp [Exec.Reads, acc?, D.ev, Op.reads], by simp [Exec.Writes, acc?, D.ev, Op.writes], by simp [Exec.obj, acc?, D.ev, Op.obj, Upd.obj], by simp [Exec.fp, D.ev, Ev.fp]⟩
  refine .resource (by rw [(W.space_ _).1]; rfl) (fun hm hi hl => ⟨(mode hi hl hm).1, (mode hi hl hm).2.2.1⟩) (fun hm hm' hi hj hl hl' => .inr ⟨(mode hi hl hm).2.2.1, (mode hj hl' hm').2.2.1, fun l => by rw [Exec.In, Exec.In, (mode hi hl hm).2.2.2, (mode hj hl' hm').2.2.2]⟩) (fun {e} hi hl op hop => ?_) fun hd a hw hi hl hlast => ?_
  · exact h1 e ((hA e).2 ⟨hi, (mode hi hl (acc_mem hop).2).2.1, hl⟩) op hop
  · -- every lane of the group has come
    rw [h2 (fun b hb => ?_) a ((hA a).2 ⟨hi, hw, hl⟩) hlast]; · rfl
    rw [hmask, decide_eq_true_eq] at hb
    obtain ⟨t0, x0, i0, v0, D0, hc0, hg0, -⟩ := W.wg_at hi hl (.inr hw)
    have hw0 := W.wp_lt t0
    have hne0 : runs t0 ≠ [] := by obtain ⟨⟨_, h1⟩, -⟩ := id D0; intro h0; have := h1.rec_; rw [h0] at this; cases this
    obtain ⟨t, ht0, ht2⟩ : ∃ t : Thread k, t.1 = t0.1 ∧ t.2.val = 128 * g + b := ⟨(t0.1, ⟨128 * g + b, by rw [W.set.nthreads]; omega⟩), rfl, rfl⟩
    have ht1 : t.1.val = c := (congrArg Fin.val ht0).trans hc0
    have hwt : wp t = (128 * g + b) / 32 := by change t.2.val / 32 = _; rw [ht2]
    have hlt : ln t = (128 * g + b) % 32 := by change t.2.val % 32 = _; rw [ht2]
    obtain ⟨i, m, r, hs⟩ := W.seen_all (hL hd t (hB hd t0 t ht0.symm hne0)).1 (regs_in (k := k) (q := q) (c := t.1) (Wo := wld runs t) (l := ln t) (W.wp_lt t))
    obtain ⟨v, hv⟩ : ∃ v, (r.own[2]?).bind (·[0]?) = some (.acc ⟨[.wg t.1 (wp t / 4)], .rmw .weak (.wg (regLine (wp t)) (32 * (wp t % 4) + ln t) (2 ^ 128 - 1)) none v⟩) := by
      have hd := hs.is
      unfold Is at hd; cases hd; exact ⟨_, rfl⟩
    obtain ⟨f, hf⟩ := hX.own_event (t := t) (i := i) (k := 2) (j := 0) (by simp only [ownAt, hs.rec_, Option.bind_some]; exact hv)
    refine ⟨f, (hA f).2 ⟨not_init_own hf, by simp [Exec.Writes, acc?, hf, Op.writes], ?_⟩, ?_⟩
    · simp only [Exec.In, Exec.fp, hf, Ev.fp, List.mem_singleton]; rw [ht1, show wp t / 4 = g by omega]
    · rw [hbit hf]; omega

/-! ## The allocator's steps -/

variable (hP : ∀ t, P t = runs t)
include hP

/-- Each step of the allocator is made once. -/
theorem alo_one {b1 b2 : Access Loc Empty .thread} (D : Doo t x i 2 (.acc b1) a) (D' : Doo u x' i' 2 (.acc b2) b) (h : wp t = 12 ∧ ln t = 0 ∧ t.1.val = c) (h' : wp u = 12 ∧ ln u = 0 ∧ u.1.val = c) (hp : x.place = x'.place) (f1 : b1.fp = [.alloc c 1]) (f2 : b2.fp = [.alloc c 1])
    (hx : (∃ s, x.act = .alloc s) ∨ (∃ s, x.act = .relinq s) ∨ ∃ s, x.act = .dealloc s) : a = b := by
  obtain rfl : u = t := thr_ext (h'.2.2.trans h.2.2.symm) (h'.1.trans h.1.symm) (h'.2.1.trans h.2.1.symm)
  obtain ⟨⟨rc, hs⟩, e1⟩ := D; obtain ⟨⟨rc', hs'⟩, e2⟩ := D'
  obtain ⟨rfl, rfl⟩ := W.one hs.came hs'.came hp
  refine W.one_ev hP hs.rec_ e1 e2 fun st j1 j2 g1 g2 g3 => ?_
  have hne : ∀ c', cells c' ≠ [Loc.alloc c 1] := fun c' h => by
    have : Loc.cell c' 0 0 ∈ cells c' := in_cells.2 ⟨0, by decide, 0, by decide, rfl⟩
    rw [h] at this; cases List.mem_singleton.1 this
  have hd := hs.is
  unfold Is at hd
  rcases hx with ⟨s, hx⟩ | ⟨s, hx⟩ | ⟨s, hx⟩ <;> rw [hx] at hd <;> cases hd
  · rename_i hl; exact (hl h.2.1).elim
  · simp [met] at g1; subst g1
    rcases j1 with _ | j1 <;> rcases j2 with _ | j2 <;> simp at g2 g3; rfl
  · rw [ite_eq_left h.2.1] at g1
    simp [met] at g1; subst g1
    rcases j1 with _ | j1 <;> rcases j2 with _ | j2 <;> simp at g2 g3; rfl
  · rw [ite_eq_left h.2.1] at g1
    simp [met] at g1; subst g1
    rcases j1 with _ | _ | j1 <;> rcases j2 with _ | _ | j2 <;> simp at g2 g3 <;> first | rfl | (subst g2; exact (hne _ f1).elim) | (subst g3; exact (hne _ f2).elim)

/-- **The grant is of all columns**, there being no other. -/
theorem grant_val {b0 : Nat} {v : Val} (D : Doo t x i 2 (.acc ⟨[.alloc c 1], .rmw .weak (.alloc b0 16) (some (.wait (.room 16))) v⟩) a) (hx : x.act = .alloc s) (h0 : ln t = 0) (hc : t.1.val = c) : v = .tmem [TmemState.init] ∧ b0 = 0 := by
  have h1 := (W.alo_place D).1 _ hx
  have ga : H.proxy a = .generic := proxy_own D.ev
  have hr := W.ha.read_initial (r := a) (v := .tmem [TmemState.init]) (by simp [Exec.Reads, acc?, D.ev, Op.reads]) (not_init_own D.ev) ⟨.alloc c 1, by simp [Exec.In, Exec.fp, D.ev, Ev.fp]⟩ rfl
    (fun {y l} hy hl hl' => by
      obtain rfl : l = .alloc c 1 := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl'
      rw [W.init_val hy hl]; rfl)
    (fun {y l} hw hy hl hl' hne => by
      obtain rfl : l = .alloc c 1 := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl'
      have hA := W.alo_at hy hl (.inr hw)
      have gy := (W.alo_mod hA).2.2.2.2.2
      cases hA with
      | grant D' hx' h0' hc' => exact (hne (W.alo_one hP D' D ⟨((W.alo_place D').1 _ hx').1, h0', hc'⟩ ⟨h1.1, h0, hc⟩ (((W.alo_place D').1 _ hx').2.trans h1.2.symm) rfl rfl (.inl ⟨_, hx'⟩))).elim
      | relinq D' hx' h0' hc' => exact (W.alo_po D D' ⟨h1.1, h0, hc⟩ ⟨((W.alo_place D').2.1 _ hx').1, h0', hc'⟩ (lt_place h1.2 ((W.alo_place D').2.1 _ hx').2 (by omega)) ga gy).1
      | free D' hx' h0' hc' => exact (W.alo_po D D' ⟨h1.1, h0, hc⟩ ⟨((W.alo_place D').2.2 _ hx').1, h0', hc'⟩ (lt_place h1.2 ((W.alo_place D').2.2 _ hx').2 (by omega)) ga gy).1)
  have hv : v = .tmem [TmemState.init] := by simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr
  subst hv
  refine ⟨rfl, ?_⟩
  have hf : TmemState.fits TmemState.init b0 16 = true := by
    obtain ⟨⟨rc, hs⟩, hev⟩ := D
    obtain ⟨i1, m1, r1, g1, g2, g3⟩ := W.he.own_at hev
    cases g1
    obtain rfl := Option.some.inj (hs.rec_.symm.trans g2)
    have hd := hs.is
    unfold Is at hd; rw [hx] at hd
    cases hd with
    | allocLane hl => exact (hl h0).elim
    | allocLead hl hb hf =>
      rcases m1 with _ | m1 <;> simp [met] at g3
      obtain ⟨-, rfl, rfl⟩ := g3
      simpa [Val.fits] using hf (by decide)
  unfold TmemState.fits at hf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
  have h16 : allocUnits = 16 := rfl
  omega

/-- What stands before the relinquishment and the freeing. -/
theorem relinq_val {v : Val} (D : Doo t x i 2 (.acc ⟨[.alloc c 1], .rmw .weak (.relinquish 0) none v⟩) b) (hx : x.act = .relinq s) (h0 : ln t = 0) (hc : t.1.val = c) : v = .tmem [⟨TmemState.init.sizes.set 0 16, 16⟩] := by
  have h1 := (W.alo_place D).2.1 _ hx
  have hm : (⟨0, 30, 0, .alloc 746⟩ : Entry) ∈ prog k q t.1 (wld runs t) (wp t) (ln t) := by rw [h1.1]; exact in_before (List.mem_append_right _ (.head _))
  obtain ⟨⟨_, hs⟩, hev⟩ := id D
  obtain ⟨i2, m2, r2, hi2, hs2⟩ := W.done_ hs.came hm (lt_place rfl h1.2 (by plc))
  obtain ⟨b0, v0, h3⟩ : ∃ b0 v, (r2.own[2]?).bind (·[0]?) = some (.acc ⟨[.alloc t.1 1], .rmw .weak (.alloc b0 16) (some (.wait (.room 16))) v⟩) := by
    have hd := hs2.is
    unfold Is at hd
    cases hd with
    | allocLane hl => exact (hl h0).elim
    | allocLead hl hb => exact ⟨_, _, rfl⟩
  obtain ⟨a, Da⟩ := W.there hs2 hev (.inl hi2) h3
  rw [hc] at Da
  obtain ⟨rfl, rfl⟩ := W.grant_val hP Da rfl h0 hc
  have hwv : H.wv a = .tmem [⟨TmemState.init.sizes.set 0 16, 16⟩] := by simp only [Exec.wv, acc?, Da.ev]; rfl
  have ga : H.proxy a = .generic := proxy_own Da.ev
  have gb : H.proxy b = .generic := proxy_own D.ev
  obtain ⟨hca, hne⟩ := W.alo_po Da D ⟨h1.1, h0, hc⟩ ⟨h1.1, h0, hc⟩ (lt_place rfl h1.2 (by plc)) ga gb
  have hr := W.ha.read_last (r := b) (x := a) (by simp [Exec.Reads, acc?, D.ev, Op.reads]) (not_init_own D.ev) (by simp [Exec.Writes, acc?, Da.ev, Op.writes]) (not_init_own Da.ev) (by simp [Exec.fp, D.ev, Da.ev, Ev.fp]) (.inl ⟨by rw [hwv]; rfl, by simp [Exec.fp, D.ev, Ev.fp]⟩) hne hca
    (fun {y l} hw hy hl hl' hyb hya => by
      obtain rfl : l = .alloc c 1 := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl'
      have hA := W.alo_at hy hl (.inr hw)
      have gy := (W.alo_mod hA).2.2.2.2.2
      cases hA with
      | grant D' hx' h0' hc' => exact (hya (W.alo_one hP D' Da ⟨((W.alo_place D').1 _ hx').1, h0', hc'⟩ ⟨h1.1, h0, hc⟩ ((W.alo_place D').1 _ hx').2 rfl rfl (.inl ⟨_, hx'⟩))).elim
      | relinq D' hx' h0' hc' =>
        have h2 := (W.alo_place D').2.1 _ hx'
        obtain rfl := thr_ext (hc'.trans hc.symm) (h2.1.trans h1.1.symm) (h0'.trans h0.symm)
        exact (hyb (W.alo_one hP D' D ⟨h2.1, h0', hc'⟩ ⟨h1.1, h0, hc⟩ (h2.2.trans h1.2.symm) rfl rfl (.inr (.inl ⟨_, hx'⟩)))).elim
      | free D' hx' h0' hc' =>
        have h2 := (W.alo_place D').2.2 _ hx'
        obtain rfl := thr_ext (hc'.trans hc.symm) (h2.1.trans h1.1.symm) (h0'.trans h0.symm)
        exact .inr (W.alo_po D D' ⟨h1.1, h0, hc⟩ ⟨h2.1, h0', hc'⟩ (lt_place h1.2 h2.2 (by omega)) gb gy).1)
  rw [hwv] at hr
  simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr

theorem free_val {v : Val} (D : Doo t x i 2 (.acc ⟨[.alloc c 1], .rmw .weak (.dealloc 0 0 16) none v⟩) b) (hx : x.act = .dealloc s) (h0 : ln t = 0) (hc : t.1.val = c) : v = .tmem [⟨TmemState.init.sizes.set 0 16, 0⟩] := by
  have h1 := (W.alo_place D).2.2 _ hx
  have hm : (⟨(wld runs t).T + 1, 0, 0, .relinq 1374⟩ : Entry) ∈ prog k q t.1 (wld runs t) (wp t) (ln t) := by rw [h1.1]; exact in_fin (.head _)
  obtain ⟨⟨_, hs⟩, hev⟩ := id D
  obtain ⟨i2, m2, r2, hi2, hs2⟩ := W.done_ hs.came hm (lt_place rfl h1.2 (by plc))
  obtain ⟨v0, h3⟩ : ∃ v, (r2.own[2]?).bind (·[0]?) = some (.acc ⟨[.alloc t.1 1], .rmw .weak (.relinquish 0) none v⟩) := by
    have hd := hs2.is
    unfold Is at hd
    cases hd; rw [ite_eq_left h0]; exact ⟨_, rfl⟩
  obtain ⟨a, Da⟩ := W.there hs2 hev (.inl hi2) h3
  rw [hc] at Da
  obtain rfl := W.relinq_val hP Da rfl h0 hc
  have hwv : H.wv a = .tmem [⟨TmemState.init.sizes.set 0 16, 0⟩] := by simp only [Exec.wv, acc?, Da.ev]; rfl
  have ga : H.proxy a = .generic := proxy_own Da.ev
  have gb : H.proxy b = .generic := proxy_own D.ev
  obtain ⟨hca, hne⟩ := W.alo_po Da D ⟨h1.1, h0, hc⟩ ⟨h1.1, h0, hc⟩ (lt_place rfl h1.2 (by plc)) ga gb
  have hr := W.ha.read_last (r := b) (x := a) (by simp [Exec.Reads, acc?, D.ev, Op.reads]) (not_init_own D.ev) (by simp [Exec.Writes, acc?, Da.ev, Op.writes]) (not_init_own Da.ev) (by simp [Exec.fp, D.ev, Da.ev, Ev.fp]) (.inl ⟨by rw [hwv]; rfl, by simp [Exec.fp, D.ev, Ev.fp]⟩) hne hca
    (fun {y l} hw hy hl hl' hyb hya => by
      obtain rfl : l = .alloc c 1 := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl'
      have hA := W.alo_at hy hl (.inr hw)
      have gy := (W.alo_mod hA).2.2.2.2.2
      cases hA with
      | grant D' hx' h0' hc' => exact .inl (W.alo_po D' Da ⟨((W.alo_place D').1 _ hx').1, h0', hc'⟩ ⟨h1.1, h0, hc⟩ (lt_place ((W.alo_place D').1 _ hx').2 rfl (by plc)) gy ga).1
      | relinq D' hx' h0' hc' =>
        have h2 := (W.alo_place D').2.1 _ hx'
        obtain rfl := thr_ext (hc'.trans hc.symm) (h2.1.trans h1.1.symm) (h0'.trans h0.symm)
        exact (hya (W.alo_one hP D' Da ⟨h2.1, h0', hc'⟩ ⟨h1.1, h0, hc⟩ h2.2 rfl rfl (.inr (.inl ⟨_, hx'⟩)))).elim
      | free D' hx' h0' hc' =>
        have h2 := (W.alo_place D').2.2 _ hx'
        obtain rfl := thr_ext (hc'.trans hc.symm) (h2.1.trans h1.1.symm) (h0'.trans h0.symm)
        exact (hyb (W.alo_one hP D' D ⟨h2.1, h0', hc'⟩ ⟨h1.1, h0, hc⟩ (h2.2.trans h1.2.symm) rfl rfl (.inr (.inr ⟨_, hx'⟩)))).elim)
  rw [hwv] at hr
  simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr

variable (hX : (k.prog d).Executes runs H) (hL : (k.prog d).Complete runs → ∀ t, runs t ≠ [] → F' t = [] ∧ Exited (env k d t) (z t))
include hX hL

/-- **The block's allocator is used well.** -/
theorem protect_alloc : H.Protected (.alloc c 1) ((k.prog d).Complete runs) := by
  have hs : H.space (.alloc c 1) = .res := by rw [(W.space_ _).1]; rfl
  refine .resource hs (fun hm hi hl => ?_) (fun hm hm' hi hj hl hl' => ?_) (fun {e} hi hl op hop => ?_) (fun hd a hw hi hl hlast => ?_)
  · have := W.alo_mod (W.alo_at hi hl hm); exact ⟨this.2.2.1, this.2.2.2.2.1⟩
  · have h1 := W.alo_mod (W.alo_at hi hl hm); have h2 := W.alo_mod (W.alo_at hj hl' hm')
    exact .inr ⟨h1.2.2.2.2.1, h2.2.2.2.2.1, fun l => by simp [Exec.In, h1.2.1, h2.2.1]⟩
  · cases W.alo_at hi hl (acc_mem hop).2 with
    | grant D hx h0 hc =>
      obtain ⟨rfl, rfl⟩ := W.grant_val hP D hx h0 hc
      simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
    | relinq D hx h0 hc =>
      obtain rfl := W.relinq_val hP D hx h0 hc
      simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
    | free D hx h0 hc =>
      obtain rfl := W.free_val hP D hx h0 hc
      simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
  · -- the freeing comes last
    have hA := W.alo_at hi hl (.inr hw)
    have ga := (W.alo_mod hA).2.2.2.2.2
    have fin {t : Thread k} {x : Item} {i : Nat} {b1 : Access Loc Empty .thread} (D : Doo t x i 2 (.acc b1) a) (h : wp t = 12 ∧ ln t = 0 ∧ t.1.val = c) (hlt : ∀ m, x.toEntry.lt (⟨⟨(wld runs t).T + 1, 0, 2, .dealloc 1377⟩, m⟩ : Item).toEntry) : False := by
      have hm : (⟨(wld runs t).T + 1, 0, 2, .dealloc 1377⟩ : Entry) ∈ prog k q t.1 (wld runs t) (wp t) (ln t) := by rw [h.1]; exact in_fin (.tail _ (.tail _ (.head _)))
      have hne : runs t ≠ [] := by obtain ⟨⟨_, h1⟩, -⟩ := id D; intro h0; have := h1.rec_; rw [h0] at this; cases this
      obtain ⟨i2, m2, r2, hs2⟩ := W.seen_all (hL hd t hne).1 hm
      obtain ⟨v0, h3⟩ : ∃ v, (r2.own[2]?).bind (·[0]?) = some (.acc ⟨[.alloc t.1 1], .rmw .weak (.dealloc 0 0 16) none v⟩) := by
        have hd := hs2.is
        unfold Is at hd
        cases hd; rw [ite_eq_left h.2.1]; exact ⟨_, rfl⟩
      obtain ⟨f, hf⟩ := hX.own_event (t := t) (i := i2) (k := 2) (j := 0) (by simp only [ownAt, hs2.rec_, Option.bind_some]; exact h3)
      have Df : Doo t _ i2 2 _ f := ⟨⟨_, hs2⟩, hf⟩
      obtain ⟨hca, hne⟩ := W.alo_po D Df h h (hlt m2) ga (proxy_own hf)
      exact hlast f (W.ha.co_of_cause hw (by simp [Exec.Writes, acc?, hf, Op.writes]) ⟨.alloc c 1, hl, by simp [Exec.In, Exec.fp, hf, Ev.fp, h.2.2]⟩ hne hca)
    cases hA with
    | grant D hx h0 hc => exact (fin D ⟨((W.alo_place D).1 _ hx).1, h0, hc⟩ fun m => lt_place ((W.alo_place D).1 _ hx).2 rfl (by plc)).elim
    | relinq D hx h0 hc => exact (fin D ⟨((W.alo_place D).2.1 _ hx).1, h0, hc⟩ fun m => lt_place ((W.alo_place D).2.1 _ hx).2 rfl (by plc)).elim
    | free D hx h0 hc =>
      obtain rfl := W.free_val hP D hx h0 hc
      simp only [Exec.wv, acc?, D.ev]; rfl
end Play
end Lachesis.FA4Causal
