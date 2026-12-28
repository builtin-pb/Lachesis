import Kernels.MoeGemmSecond.Barriers

/-! # Every admitted execution is right -/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

/-- Where an access is. -/
inductive Place : Loc → Prop
  | sm {c p} (hc : c < 148) (hp : p < 213236) : Place (sm c p)
  | cell {c r q} (hc : c < 148) (hr : r < 128) (hq : q < 512) : Place (.cell c r q)
  | heap {i o} : Place (.heap i o)
  | par {n j} : Place (.byte n none j)
  | meet {c w m} (hc : c < 148) : Place (.meet c w full m)
  | round {L n} : Place (.cround L n)
  | bar {c eight} : Place (.bar c (barId eight))
  | hand {L} : Place (.hand L)
  | alloc {L} (hL : L < 148) (hld : ld L = L) : Place (.alloc L 2)

theorem Setup.noCancel (h : Setup k d) : ∀ t, ((k.prog d).env t).NoCancel := by
  intro t g a mb cm hm
  have : ((List.range 1750).map line).all (fun gi => !(gi.2 matches .tryCancel ..)) = true := by decide +kernel
  change (g, Instr.tryCancel a mb cm) ∈ d.body at hm
  rw [h.dec.body] at hm
  have := (List.all_eq_true.1 this) _ hm
  simp at this

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g g' β κ κ' q r : Nat} {x x' : Entry} {e e' a b f i0 i1 : E} {y y' : Ev Loc} {l : Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

theorem place (hP : ∀ t, P t = runs t) (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hl : H.In e l) : Place l := by
  have by_ {c o n : Nat} (hc : c < 148) (hn : o + n ≤ 213236) (h : l ∈ by_ c o n) : Place l := by
    obtain ⟨p, rfl, h1, h2⟩ := mem_by.1 h; exact .sm hc (by omega)
  have cel {c : Nat} (hc : c < 148) (h : l ∈ cells c) : Place l := by obtain ⟨r, hr, q, hq, rfl⟩ := mem_cells.1 h; exact .cell hc hr hq
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    have hl' : l ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    have hct := W.set.cta t
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
      · have ho := W.off hs
        have hln : ln t < 32 := Nat.mod_lt _ (by decide)
        unfold Off at ho
        generalize x.act = a at ha ho
        cases ha
        case come | heard | again | last => rw [List.mem_singleton.1 hl']; exact .meet hct
        case roundA | roundW => rw [List.mem_singleton.1 hl']; exact .round
        case barA | barW => rw [List.mem_singleton.1 hl']; exact .bar
        case handW | handP => rw [List.mem_singleton.1 hl']; exact .hand
        case free | peer | grant => rw [List.mem_singleton.1 hl']; exact .alloc (by unfold ld; omega) (ld_idem _)
        case mat q o fp n hf =>
          obtain ⟨m, hm, h, hh, rfl⟩ := mem_stFps hf
          have := ho (8 * m + 2 * (ln t % 4) + h) (by omega)
          exact by_ hct (by omega) hl'
        case ld | stv => have := ho (ln t) hln; exact by_ hct (by omega) hl'
        case ptr | ptrPut => exact by_ hct (by unfold ptrAt; omega) hl'
        case init o cnt n hn => have := (init_offsets ho).2.2; simp only at this; exact by_ hct (by omega) hl'
        case test | wait => unfold Bar at ho; exact by_ hct (by omega) hl'
        case arrive => obtain ⟨ho, h2⟩ := ho; unfold Bar at ho; exact by_ (by unfold ld at h2; omega) (by omega) hl'
        case cells => exact (List.mem_append.1 hl').elim (cel hct) (cel (by omega))
        case freeCells => exact cel hct hl'
      · rcases (h _ hl').kinds with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · exact .par
        · exact .heap
      · subst h; rw [List.mem_singleton.1 hl']; exact .meet hct
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, acc?, hev] at hm
  | unit i0 b =>
    have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, _, _, v, h, -, rc, hrc⟩
    · rw [hw.fp] at hl'
      rcases hw.acc.place hl' with ⟨c, p, rfl⟩ | ⟨c, r, q, rfl⟩ | ⟨_, _, rfl⟩
      · have ho := W.off hw.seen
        have hct := W.set.cta t
        unfold Off at ho
        have ha := hw.acc
        generalize x.act = a at ha ho
        cases ha
        case tcld hq => unfold ldCells at hq; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; have h9 := List.mem_singleton.1 hl'; rw [sm_eq] at h9; cases h9
        case loadS hs => obtain ⟨_, _, h⟩ := (hs.2 _ hl').heap; rw [sm_eq] at h; cases h
        case loadW hg => exact by_ hct (by omega) ((hg _).1 hl')
        case loadE => obtain ⟨-, -, ho, h2⟩ := ho; unfold Bar at ho; exact by_ (by unfold ld at h2; omega) (by omega) hl'
        case storeS hs => exact by_ hct (by omega) ((hs _).1 hl')
        case storeW hg => obtain ⟨_, _, h⟩ := ((hg _).1 hl').heap; rw [sm_eq] at h; cases h
        case cpS hs => exact by_ (by unfold ld; omega) (by omega) (hs _ hl')
        case cpW => simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; rw [sm_eq] at h; cases h
        case mma s A acc U hh hU hj =>
          obtain ⟨rs, ds, n, rfl, -, hds, hrs, -⟩ := hU.parts
          have cell (h : MoeGemmSecond.sm c p ∈ ds) : False := by obtain ⟨_, -, _, -, h⟩ := (hds _).1 h; rw [sm_eq] at h; cases h
          rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
          · obtain ⟨op, v, -, -, h⟩ := hrs _ hj
            rcases h with ⟨-, _, hb1, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
            · obtain ⟨o, h, h'⟩ := h _ hl'
              obtain ⟨rfl, rfl⟩ := sm_inj h
              exact .sm (by unfold ld at hb1; omega) (by unfold tokAt wtAt at h'; omega)
            · exact (cell ((h _).1 hl')).elim
            · rcases h with h | h <;> rw [h] at hl'
              · unfold scaleA at hl'; obtain ⟨_, -, h⟩ := List.mem_map.1 hl'; rw [sm_eq] at h; cases h
              · unfold scaleB at hl'; simp only [List.mem_flatMap, List.mem_map] at hl'; obtain ⟨_, -, _, -, h⟩ := hl'; rw [sm_eq] at h; cases h
          · obtain rfl := List.mem_singleton.1 hj; exact (cell hl').elim
        case commit => unfold Bar at ho; exact by_ (by unfold ld; omega) (by omega) hl'
      · obtain ⟨h1, h2, h3, -⟩ := W.cel_at hP hi hl; exact .cell h1 h2 h3
      · exact .heap
    · rw [hP] at hrc
      have := (List.getElem?_eq_some_iff.1 hrc).1; omega

/-- Each of the two barrier words is used well. -/
theorem protect_bar {done : Prop} (c : Nat) (eight : Bool) : H.Protected' (.bar c (barId eight)) done := by
  have mode {a : E} (hi : ¬H.IsInit a) (hl : H.In a (.bar c (barId eight))) : H.Reads a ∧ H.obj a = true ∧ H.fp a = [.bar c (barId eight)] := by
    obtain ⟨t, x, i, -, -, -, -, -, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.bar_at (eight := eight) hi hl <;> exact ⟨by simp [Exec.Reads, acc?, D.ev, Op.reads], by simp [Exec.obj, acc?, D.ev, Op.obj, Upd.obj, Cond.obj], by simp [Exec.fp, D.ev, Ev.fp]⟩
  have st {a : E} (hi : ¬H.IsInit a) (hl : H.In a (.bar c (barId eight))) : ∃ m S, (H.rv a = (Mode.bar (barCount eight) (barSize eight)).state m S) := by
    obtain ⟨z0, hz⟩ := W.bar_word (eight := eight) hl hi
    obtain ⟨h1, h2, h3⟩ := mode hi hl
    have hr : Plan.Reading H z0 a := ⟨h1, hi, .inl h2, by
      obtain ⟨t, x, i, hc, hw, hph, hb, ⟨N, -, hN⟩, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.bar_at (eight := eight) hi hl
      · exact hz.arr a ⟨N, _, t, x, i, u, hc, hw, hph, hN, rfl, hb, D⟩
      · exact hz.wait a ⟨N + 1, t, x, i, n, v, N, rfl, hc, hw, hph, hN, hb, D⟩⟩
    obtain ⟨s, hs⟩ := hz.source (W.bar_rules eight) W.ha hr
    have ih : (barP k d runs P ts H eight).EarlierGood H a := fun _ _ => (W.bar_rules eight).good W.ha _
    obtain ⟨m, S, hh⟩ := ih.history (W.bar_rules eight) W.ha hz hr hs
    exact ⟨m, S, hh.read W.ha hz hr hs⟩
  refine .resource (by rw [(W.space_ _).1]; rfl) (fun _ hi hl => ⟨(mode hi hl).1, (mode hi hl).2.1⟩) (fun _ _ hi hj hl hm => .inr ⟨(mode hi hl).2.1, (mode hj hm).2.1, fun l => by rw [Exec.In, Exec.In, (mode hi hl).2.2, (mode hj hm).2.2]⟩) (fun {a} hi hl op hop => ?_) fun _ a hw hi hl _ => ?_
  · obtain ⟨t, x, i, hc, hw, hph, hb, ⟨N, -, hN⟩, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.bar_at (eight := eight) hi hl
    · exact (((W.bar_rules eight).good W.ha a).arr (w := c) (m := N) ⟨t, x, i, u, hc, hw, hph, hN, rfl, hb, D⟩).defined op hop
    · obtain ⟨m, S, hs⟩ := st hi hl
      simp [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] at hs
      subst hs
      simp [acc?, D.ev, Op.mapR] at hop; subst hop
      simp [Op.defined, Cond.eval, Mode.state]
  · obtain ⟨t, x, i, hc, hw', hph, hb, ⟨N, -, hN⟩, ⟨u, D⟩ | ⟨n, v, D⟩⟩ := W.bar_at (eight := eight) hi hl
    · obtain ⟨m', S, hh⟩ := (((W.bar_rules eight).good W.ha a).arr (w := c) (m := N) ⟨t, x, i, u, hc, hw', hph, hN, rfl, hb, D⟩).history
      rw [hh.value]; rfl
    · simp [Exec.Writes, acc?, D.ev, Op.writes] at hw

theorem protect_round {done : Prop} (L n : Nat) : H.Protected' (.cround L n) done := by
  have hc := W.round_counted L n
  exact .resource (by rw [(W.space_ _).1]; rfl) hc.reads hc.atomic (fun _ hl _ h => hc.defined W.he W.ha hl h) (fun _ _ hw _ hl _ => hc.owed W.he W.ha hw hl)
theorem protect_meeting {done : Prop} (c w μ m : Nat) : H.Protected' (.meet c w μ m) done := by
  have hc := Warp.meet_counted W.set.apart W.later W.he c w μ m
  exact .resource (by rw [(W.space_ _).1]; rfl) hc.reads hc.atomic (fun _ hl _ h => hc.defined W.he W.ha hl h) (fun _ _ hw _ hl _ => hc.owed W.he W.ha hw hl)

/-- What updates a barrier has its seat there. -/
theorem updates (h : H.mbUpdate a) : ∃ w, (bars k d runs P ts H).Arr w a := by
  have key {t : Thread k} {x : Entry} {c o : Nat} {up : Upd} {i0 : E} (h : Hit k d runs P ts H t x c o up a i0) : ∃ w, (bars k d runs P ts H).Arr w a := by
    obtain ⟨w, m, p, hw, -, rfl, rfl, -⟩ := W.seat h
    obtain ⟨m, p, h, -⟩ := W.arr_of hw h
    exact ⟨w, m, p, h⟩
  cases hev : H.ev a with
  | init l v => simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h
  | own t r0 k1 y =>
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    cases y with
    | acc b =>
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨⟨v, hv⟩, -, -⟩ | ⟨_, -, -, _, h'⟩
      · generalize hx : x.act = a at ha
        cases ha
        case arrive => exact key (.own hs hx hev)
        all_goals simp [Exec.mbUpdate, Exec.upd?, acc?, hev, Op.mapR] at h
      · obtain ⟨fp, op⟩ := b; simp only at hv; subst hv
        simp [Exec.mbUpdate, Exec.upd?, acc?, hev, Op.mapR] at h
      · subst h'; simp [Exec.mbUpdate, Exec.upd?, acc?, hev, Op.mapR] at h
    | _ => simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h
  | unit i0 b =>
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, _, _, v, h1, h2, -⟩
    · have hin : ∃ c p, 212992 ≤ p ∧ p < 213232 ∧ H.In a (sm c p) := by
        have ho := W.off hw.seen
        unfold Off at ho
        have ha := hw.acc
        have hr := hw.read; have hwr := hw.write; have hcp := hw.copy; have hfp := hw.fp
        generalize x.act = aa at ha ho
        obtain ⟨fp, op⟩ := b
        have mbyte {c o : Nat} (ho : Bar o) (hf : fp = mb c o) : ∃ c p, 212992 ≤ p ∧ p < 213232 ∧ H.In a (sm c p) := by
          unfold Bar at ho
          refine ⟨c, o, by omega, by omega, ?_⟩
          simp only [Exec.In, Exec.fp, hev, hf]; exact mem_by.2 ⟨o, rfl, le_rfl, by omega⟩
        have rd {s : Strength Rd} {u : Use .unit} {v : Val} (h' : op = .read s u v) : False := by subst h'; simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h
        have cp {q : E} (h' : op = .copy q) : False := by subst h'; simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h
        have wt {s : Strength Wr} {n : Nat} (h' : op = .write s n) : False := by subst h'; simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h
        cases ha
        case tcld | loadS | storeS | cpS => exact (rd (hr _ _ _ rfl)).elim
        case loadW | storeW | cpW => obtain ⟨e1, h1, -⟩ := hcp _ rfl; exact (cp h1).elim
        case loadE => exact mbyte ho.2.2.1 hfp
        case commit => exact mbyte ho hfp
        case mma s A acc U hh hU hj =>
          obtain ⟨rs, ds, n, rfl, -, hds, hrs, -⟩ := hU.parts
          rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
          · obtain ⟨op', v, h1, -⟩ := hrs _ hj; exact (rd (hr _ _ _ h1)).elim
          · obtain rfl := List.mem_singleton.1 hj; exact (wt (hwr _ _ rfl)).elim
      obtain ⟨c, p, h1, h2, h3⟩ := hin
      cases W.at_bar ⟨h1, h2⟩ (by rintro ⟨_, _, h⟩; rw [hev] at h; cases h) h3 with
      | init _ _ _ _ he => rw [hev] at he; cases he
      | test _ _ _ _ he => rw [hev] at he; cases he
      | stay _ _ h => obtain ⟨_, _, _, -, -, he⟩ := h; rw [hev] at he; cases he
      | hit _ h => exact key h
    · obtain ⟨fp, op⟩ := b; simp only at h2; subst h2
      simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h

/-- An access of no place at all is one of data. -/
theorem empties (hP : ∀ t, P t = runs t) (hfd : H.Fed') (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hfp : H.fp e = []) : H.Data e ∧ (H.Writes e → (H.wv e).owed = false) := by
  have nb {c o n : Nat} (hn : 0 < n) (h : by_ c o n = []) : False := by
    have : sm c o ∈ by_ c o n := mem_by.2 ⟨o, rfl, le_rfl, by omega⟩
    rw [h] at this; cases this
  have nc {c : Nat} (h : cells c = []) : False := by
    have : Loc.cell c 0 0 ∈ cells c := mem_cells.2 ⟨0, by decide, 0, by decide, rfl⟩
    rw [h] at this; cases this
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r0 k1 y =>
    exfalso
    obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
    cases y with
    | acc b =>
      have hf : b.fp = [] := by simpa [Exec.fp, hev, Ev.fp] using hfp
      rcases W.evo hev with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, h, -⟩ | ⟨_, -, -, _, h⟩
      · generalize x.act = a at ha
        cases ha
        case mat hf' => obtain ⟨_, _, _, _, rfl⟩ := mem_stFps hf'; exact nb (by decide) hf
        case init | test | wait | arrive | ld | stv | ptr | ptrPut => exact nb (by decide) hf
        case cells => exact nc (List.append_eq_nil_iff.1 hf).1
        case freeCells => exact nc hf
        all_goals cases hf
      · exact h hf
      · subst h; cases hf
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, acc?, hev] at hm
  | unit i0 b =>
    have hf : b.fp = [] := by simpa [Exec.fp, hev] using hfp
    rcases W.evu hev with ⟨t, i, x, r, u, j, c1, b0, hw⟩ | ⟨t, _, _, v, h, -, rc, hrc⟩
    · have ha := hw.acc
      have hr := hw.read; have hwr := hw.write; have hcp := hw.copy; have hfe := hw.fp
      have hd := hw.seen.is
      unfold Is at hd
      generalize x.act = aa at ha hd
      obtain ⟨fp, op⟩ := b
      simp only at hf; subst hf
      have rd {o : AsyncOperand} {v : Val} (h' : op = .read .weak (.feed o) v) : H.Data e ∧ (H.Writes e → (H.wv e).owed = false) := by
        subst h'; exact ⟨.unit_read hev, by simp [Exec.Writes, acc?, hev, Op.writes]⟩
      have wt {n : Nat} (h' : op = .write .weak n) : H.Data e ∧ (H.Writes e → (H.wv e).owed = false) := by
        subst h'; exact ⟨.unit_write hev, fun _ => by simp [Exec.wv, acc?, hev, Val.owed]⟩
      have cp {q : E} {b1 : Access Loc E .unit} {v : Val} (h' : op = .copy q) (hq : H.ev q = .unit i0 b1) (hb : b1.op = .read .weak (.feed .src) v) : H.Data e ∧ (H.Writes e → (H.wv e).owed = false) := by
        subst h'
        obtain ⟨fp1, op1⟩ := b1
        simp only at hb; subst hb
        obtain ⟨n, hn⟩ := hfd.value W.ha (r := q) (by simp [Exec.Reads, acc?, hq, Op.reads]) (by simp [Exec.obj, acc?, hq, Op.obj])
        have : H.wv e = H.rv q := by simp [Exec.wv, hev, acc?]
        exact ⟨.copy hev, fun _ => by rw [this, hn]; rfl⟩
      cases ha
      case tcld | loadS | storeS | cpS => exact rd (hr _ _ _ rfl)
      case loadW =>
        obtain ⟨e1, h1, b1, b2, h2, h3, h4, h5⟩ := hcp _ rfl
        cases hd; simp at h2; subst h2; exact cp h1 h3 (h5 _ _ _ rfl)
      case storeW =>
        obtain ⟨e1, h1, b1, b2, h2, h3, h4, h5⟩ := hcp _ rfl
        cases hd; simp at h2; subst h2; exact cp h1 h3 (h5 _ _ _ rfl)
      case cpW o col h w hh hw4 =>
        obtain ⟨e1, h1, b1, b2, h2, h3, h4, h5⟩ := hcp _ rfl
        cases hd with
        | cp hl hu =>
          obtain ⟨v, s, g1, -⟩ := hu h hh w hw4
          rw [g1] at h2; simp [cpUnit] at h2; subst h2; exact cp h1 h3 (h5 _ _ _ rfl)
      case loadE | commit => exact (nb (by decide) hfe.symm).elim
      case mma s A acc U hh hU hj =>
        obtain ⟨rs, ds, n, rfl, -, hds, hrs, -⟩ := hU.parts
        rcases List.mem_append.1 (List.mem_of_getElem? hj) with hj | hj
        · obtain ⟨op', v, h1, -, h2⟩ := hrs _ hj
          exact rd (hr _ _ _ h1)
        · obtain rfl := List.mem_singleton.1 hj; exact wt (hwr _ _ rfl)
    · rw [hP] at hrc
      have := (List.getElem?_eq_some_iff.1 hrc).1; omega

/-- **Every admitted execution is right**: its reads are fed, nothing goes wrong, and it leaves no fault when it is over. -/
theorem right (hX : (k.prog d).Executes runs H) (hr : (k.prog d).Runs runs) (hP : ∀ t, P t = runs t) (hL : (k.prog d).Complete runs → Done k d runs F' z) : H.Fed' ∧ ¬H.Wrong ∧ ((k.prog d).Complete runs → ¬H.Faulty) := by
  have hf : ∀ c < 148, ∀ p < 212992, H.FedAt' (sm c p) := fun c hc p hp => (W.protect_shared hX hL hc hp).feed
  have cells {e l} (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hl : H.In e l) : H.Protected' l ((k.prog d).Complete runs) := by
    cases W.place hP hi hm hl with
    | @sm c p hc hp =>
      by_cases h1 : p < 212992
      · exact W.protect_shared hX hL hc h1
      by_cases h2 : p < 213232
      · exact W.protect_mb hX hL ⟨by omega, h2⟩ hc hi hl
      · exact W.protect_ptr hX hL ⟨by unfold ptrAt; omega, by unfold ptrAt; omega⟩
    | cell hc hr' hq => exact W.protect_cell hX hP hL hf hc hr' hq
    | heap => exact W.protect_host hX (.inl ⟨_, _, rfl⟩) (fun c hc p hp => hf c hc p (by omega)) hi hl hm
    | par => exact W.protect_host hX (.inr ⟨_, _, rfl⟩) (fun c hc p hp => hf c hc p (by omega)) hi hl hm
    | meet => exact W.protect_meeting _ _ _ _
    | round => exact W.protect_round _ _
    | bar => exact W.protect_bar _ _
    | hand => exact W.protect_hand hX hL _
    | alloc hc hld => exact W.protect_alloc hX hL hc hld
  have hnc := W.set.noCancel
  have checked := hX.checked' W.ha (k.init_owed d) (hX.noCancelIn hnc hr.1) (fun hfd _ hi hm hfp => W.empties hP hfd hi hm hfp) cells
  obtain ⟨hR, hF, hI, hC⟩ := checked
  have ok : ¬H.Wrong := by
    rintro (h | ⟨r, hobj, w, l, hrf, hleft⟩ | h | h | h | h)
    · exact hR h
    · exact hF.no_leftover W.ha r ⟨hobj, w, l, hrf, hleft⟩
    · exact W.rules.no_window W.ha (fun a h => W.updates h) h
    · exact hI h
    · exact hX.noRetryCancel hnc hr.1 h
    · obtain ⟨t, r, hm, h⟩ := hX.failed_iff.1 h
      exact Bool.noConfusion (((W.L t).path.passes r (by rw [hP]; exact hm)).symm.trans (StepOut.fails_iff.2 h))
  exact ⟨hF, ok, fun hdone h => h.elim ok fun h => h.elim (hC hdone).1 (hC hdone).2⟩
end Play
end Lachesis.MoeGemmSecond
