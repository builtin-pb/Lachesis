import Kernels.GemmListener.HeldPlaces

/-! # The words of the meetings and of the blocks' barriers; every update of a barrier has its seat -/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded}

theorem _root_.Lachesis.Exec.Protected.held {I : Ids} [I.One] {E : Type} {G : Exec I E} {l : I.Loc} {done : Prop} (h : G.Protected l done) : Held G l done :=
  ⟨fun a b c d e f g i => (h.order a b c d e f g fun s => (i s).elim), h.feed, h.defined, h.overwrite, h.nonlocal, h.owed⟩

namespace World
variable {E : Type} {W : World k d E} {t : Thread k} {i j c w m n p : Nat} {x : Entry} {e e' i0 : E} {l : Loc} {y : Ev Loc} {fp : Fp} {up : Upd}

/-- An update from an entry that has a seat at the word is the plan's arrival. -/
theorem Hit.arr (h : W.Hit t i x fp up e i0) (hs : Sits t x fp up) : ∃ w m p, w.place = fp ∧ W.bars.arr w m p e := by
  obtain ⟨w, m, p, hw, rfl, hp, rfl, hs⟩ := hs
  exact ⟨w, m, p, rfl, hw, hp, t, i, x, i0, hs, h⟩

theorem _root_.Lachesis.GemmListener.NoMb.not_mb {op : Op Empty .thread} (hn : NoMb op) {r : Thread k × Nat} (h : W.H.ev e = .own t r j (.acc ⟨fp, op⟩)) : ¬W.H.mbUpdate e := by
  cases op with
  | rmw s u b v => cases u <;> first | exact hn.elim | simp [Exec.mbUpdate, Exec.upd?, acc?, h, Op.mapR]
  | _ => simp [Exec.mbUpdate, Exec.upd?, acc?, h, Op.mapR]

/-- **Every update of an mbarrier is an arrival of the plan.** -/
theorem Right.update (R : W.Right) (h : W.H.mbUpdate e) : ∃ w m p, w.place = W.H.fp e ∧ W.bars.arr w m p e := by
  have hm : W.H.IsMemOp e := by
    unfold Exec.mbUpdate Exec.upd? at h
    unfold Exec.IsMemOp Exec.Reads
    left
    split at h
    · rename_i heq; rw [heq]; rfl
    · rcases h with ⟨_, _, h⟩ | h <;> cases h
  have hi : ¬W.H.IsInit e := by rintro ⟨l, v, hv⟩; simp [Exec.mbUpdate, Exec.upd?, acc?, hv] at h
  rcases access hi hm with ⟨t, r, j, b, he⟩ | ⟨i0, b, he⟩
  · rcases R.acc he with ⟨i, x, -, D, ha⟩ | ⟨⟨v, h1⟩, -⟩
    · have hs := R.sit D
      unfold World.Sit at hs
      generalize x.act = a at ha hs
      cases ha
      case arrive => rw [show W.H.fp e = _ from by simp [Exec.fp, he, Ev.fp]; rfl]; exact (Hit.own D).arr hs.2
      case tmem hn _ | cells hn _ | hand hn => exact (hn.not_mb he h).elim
      all_goals simp [Exec.mbUpdate, Exec.upd?, acc?, he, Op.mapR] at h
    · obtain ⟨fp, op⟩ := b; simp only at h1; subst h1
      simp [Exec.mbUpdate, Exec.upd?, acc?, he, Op.mapR] at h
  · obtain ⟨t, i, x, o, b0, f, D, ha, rfl, -⟩ := R.unit he
    have hs := R.sit D
    unfold World.Sit at hs
    generalize x.act = a at ha hs
    have hfp : W.H.fp e = b0.fp := by simp [Exec.fp, he]
    rw [hfp]
    cases ha
    case askE hr => exact (Hit.unit D he).arr (hs.2 _ hr)
    case loadE hr => exact (Hit.unit D he).arr (hs _ hr).2
    case commit hr => exact (Hit.unit D he).arr (hs.2 _ hr).2
    all_goals simp [Exec.mbUpdate, Exec.upd?, acc?, he, Op.mapR] at h
end World

theorem unwaited {E : Type} {W : World k d E} (R : W.Right) : ¬W.H.UnwaitedPhase :=
  (W.rules R).no_window W.ha fun _ h => let ⟨w, m, p, _, h⟩ := R.update h; ⟨w, m, p, h⟩

namespace World
variable {E : Type} {W : World k d E} {t : Thread k} {i j c w m n p : Nat} {x : Entry} {e e' i0 : E} {l : Loc} {y : Ev Loc} {fp : Fp} {up : Upd}

/-- An event at the word of a meeting or of a barrier of the block's is a meeting, or a thread's action. -/
theorem Right.at_word (R : W.Right) (hw : (∃ c w m, l = .meet c w full m) ∨ (∃ c n, l = .cround c n) ∨ ∃ c i, l = .bar c i) (hi : ¬W.H.IsInit e) (hl : W.H.In e l) : (∃ t r j o ins, W.H.ev e = .own t r j (.meet l o ins)) ∨
    ∃ t i x j b, W.Do t i x j (.acc b) e ∧ Acc k d t.1 (wp t) (ln t) x.m x.act b ∧ b.fp = [l] := by
  have nb {c o n : Nat} (h : l ∈ by_ c o n) : False := by
    obtain ⟨p, rfl, -⟩ := mem_by.1 h
    rcases hw with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [sm_eq] at h <;> cases h
  have nc {c r q : Nat} (h : l = .cell c r q) : False := by subst h; rcases hw with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  have nh {i o : Nat} (h : l = .heap i o) : False := by subst h; rcases hw with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  have ng (h : Given k d l) : False := by obtain ⟨⟨_, _, h⟩, -⟩ := h; exact nh h
  cases he : W.H.ev e with
  | init l v => exact (hi ⟨_, _, he⟩).elim
  | own t r j y =>
    have hl : l ∈ y.fp := by simpa [Exec.In, Exec.fp, he] using hl
    cases y with
    | acc b =>
      rcases R.acc he with ⟨i, x, -, D, ha⟩ | ⟨-, -, hq | hq⟩
      · refine .inr ⟨t, i, x, j, b, D, ha, ?_⟩
        have hl : l ∈ b.fp := hl
        generalize x.act = a at ha
        cases ha
        case cells h _ _ _ => obtain ⟨_, _, _, -, h⟩ := h l hl; exact (nc h).elim
        case scale hf _ _ => exact (ng (hf.2 l hl)).elim
        case ptrPut | ptr | init | test | query | wait | arrive | answer | stage | cols | put => exact (nb hl).elim
        all_goals rw [List.mem_singleton.1 hl]
      · obtain ⟨_, rfl⟩ := hq l hl; rcases hw with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · exact (ng (hq l hl)).elim
    | meet l' o ins => obtain rfl := List.mem_singleton.1 hl; exact .inl ⟨t, r, j, o, ins, rfl⟩
    | _ => cases hl
  | unit i0 b =>
    exfalso
    obtain ⟨t, i, x, o, b0, f, D, ha, rfl, -⟩ := R.unit he
    have hl : l ∈ b0.fp := by simpa [Exec.In, Exec.fp, he] using hl
    generalize x.act = a at ha
    cases ha
    case tcld hq => obtain rfl := List.mem_singleton.1 hl; unfold ldCells at hq; obtain ⟨_, -, h⟩ := List.mem_map.1 hq; exact nc h.symm
    case loadS hf => exact ng (hf l hl)
    case storeW hg =>
      obtain ⟨_, -, _, -, _, -, h⟩ := hg l hl
      unfold Arr.at at h; split at h
      · obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h; exact nh h
      · cases h
    case loadW hg => exact nb (hg l hl)
    case loadZ hg => exact nb (hg l hl)
    case storeS hf => exact nb (hf l hl)
    case mmaS hf => exact (hf l hl).elim nb nb
    case mmaA | mmaW => obtain ⟨_, -, _, -, h⟩ := mem_acc.1 hl; exact nc h
    all_goals exact nb hl

/-- **The words of the warps' meetings and of the cluster's barrier are counted.** -/
theorem Right.counted (R : W.Right) (hl : (∃ c w m, l = .meet c w full m) ∨ ∃ c n, l = .cround c n) : W.H.Counted l := by
  refine ⟨fun w hw hl' => ?_, fun e he hi => ?_⟩
  · rw [W.init_val hw hl']; rcases hl with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · rcases R.at_word (hl.imp_right .inl) hi he with ⟨t, r, j, o, ins, h⟩ | ⟨t, i, x, j, b, D, ha, hb⟩
    · exact .inr (.inl ⟨t, r, j, o, ins, h⟩)
    · have hev := D.ev
      have hm : l ∈ b.fp := hb ▸ List.mem_singleton_self l
      generalize x.act = a at ha
      cases ha
      case meetA | cluA => cases hb; exact .inl ⟨_, _, _, _, _, hev⟩
      case meetW | cluW => cases hb; exact .inr (.inr ⟨_, _, _, _, _, _, hev⟩)
      case cells h _ _ => obtain ⟨_, _, _, -, h⟩ := h l hm; rcases hl with ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
      case scale hf _ => obtain ⟨_, _, h⟩ := (hf.2 l hm).1; rcases hl with ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
      case barA | barW | tmem | hand => cases hb; rcases hl with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      all_goals
        obtain ⟨p, h, -⟩ := mem_by.1 hm
        rcases hl with ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> rw [h', sm_eq] at h <;> cases h

theorem place_bar {w : Wd} {c : Nat} {i : Fin 16} (h : w.place = [.bar c i]) : w = .bar c i := by
  have nb {c' o : Nat} (h : mb c' o = [.bar c i]) : False := by
    obtain ⟨p, h, -⟩ := mem_by.1 (show Loc.bar c i ∈ mb c' o by rw [h]; exact List.mem_singleton_self _)
    rw [sm_eq] at h; cases h
  cases w
  case bar => simp only [Wd.place, List.cons.injEq, and_true, Loc.bar.injEq] at h; rw [h.1, h.2]
  all_goals exact (nb h).elim

/-- An access at a barrier of the block's is an arrival or a wait of the plan. -/
theorem Right.at_bar (R : W.Right) {c : Nat} {id : Fin 16} (hm : W.H.IsMemOp e) (hi : ¬W.H.IsInit e) (hl : W.H.In e (.bar c id)) : W.H.obj e = true ∧ W.H.fp e = [.bar c id] ∧ ∃ m p, W.bars.arr (.bar c id) m p e ∨ W.bars.wait (.bar c id) m e := by
  rcases R.at_word (.inr (.inr ⟨c, id, rfl⟩)) hi hl with ⟨t, r, j, o, ins, h⟩ | ⟨t, i, x, j, b, D, ha, hb⟩
  · simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, acc?, h] at hm
  · have hs := R.sit D
    have hev := D.ev
    have hm : Loc.bar c id ∈ b.fp := hb ▸ List.mem_singleton_self _
    unfold World.Sit at hs
    generalize hx : x.act = a at ha hs
    cases ha
    case meetA | meetW | cluA | cluW | tmem | hand => cases hb
    case barA id' n v hx' =>
      cases hb
      have hs : Sits t x [.bar t.1 id] (.bar (n, none) 0 n 1) := by rcases hx' with rfl | rfl <;> exact hs
      obtain ⟨w, m, p, hw, h1, hp, hu, h2⟩ := hs
      obtain rfl := place_bar h1
      exact ⟨by simp [Exec.obj, acc?, hev, Op.obj, Upd.obj], by simp [Exec.fp, hev, Ev.fp], m, p, .inl ⟨hw, hp, t, i, x, e, h2, by rw [hu]; exact .own D⟩⟩
    case barW =>
      cases hb
      obtain ⟨w, m, p, hw, h1, hp, hu, h2⟩ := hs
      obtain rfl := place_bar h1
      refine ⟨by simp [Exec.obj, acc?, hev, Op.obj, Cond.obj], by simp [Exec.fp, hev, Ev.fp], m + 1, p, .inr ⟨hw, t, i, x, j, _, _, _, D, h2.1, ?_⟩⟩
      rcases h2.2 with ⟨h3, h4, -, -⟩ | ⟨h3, h4, -, h5, h6⟩
      · exact .inl ⟨h3, by rw [h4]⟩
      · exact .inr ⟨h3, h4, h5, by rw [h6]⟩
    case cells h _ _ => obtain ⟨_, _, _, -, h⟩ := h _ hm; cases h
    case scale hf _ => obtain ⟨_, _, h⟩ := (hf.2 _ hm).1; cases h
    all_goals
      obtain ⟨p, h, -⟩ := mem_by.1 hm
      rw [sm_eq] at h; cases h
end World

open World in
theorem held_meets {E : Type} {W : World k d E} (R : W.Right) {l : Loc} (hl : (∃ c w m, l = .meet c w full m) ∨ (∃ c n, l = .cround c n) ∨ ∃ c i, l = .bar c i) : Held W.H l W.Done := by
  have hs : W.H.space l = .res := by rw [(W.place_space _).1]; rcases hl with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have cnt (hC : W.H.Counted l) : Held W.H l W.Done :=
    (Exec.Protected.resource hs hC.reads hC.atomic (fun _ hl _ h => hC.defined W.he W.ha hl h) (fun _ _ hw _ hl _ => hC.owed W.he W.ha hw hl)).held
  rcases hl with hl | hl | ⟨c, id, rfl⟩
  · exact cnt (R.counted (.inl hl))
  · exact cnt (R.counted (.inr hl))
  have H := W.rules R
  have rd {e : E} (h : ∃ m p, W.bars.arr (.bar c id) m p e ∨ W.bars.wait (.bar c id) m e) : W.H.Reads e ∧ ∀ op ∈ W.H.acc? e, op.2.defined := by
    obtain ⟨m, p, h | h⟩ := h
    · exact ⟨((H.update h).modifies (Mode.upd_obj ..)).reads, ((H.good W.ha e).arr h).defined⟩
    · obtain ⟨_, h⟩ := H.returns W.ha ⟨m, h⟩; exact ⟨h.reads, h.defined⟩
  refine (Exec.Protected.resource hs (fun hm hi hl => ?_) (fun hm hm' hi hi' hl hl' => ?_) (fun hi hl op hop => ?_) fun _ e hw hi hl _ => ?_).held
  · obtain ⟨h1, -, h2⟩ := R.at_bar hm hi hl; exact ⟨(rd h2).1, h1⟩
  · obtain ⟨h1, h2, -⟩ := R.at_bar hm hi hl; obtain ⟨h1', h2', -⟩ := R.at_bar hm' hi' hl'
    exact .inr ⟨h1, h1', fun l => by rw [Exec.In, Exec.In, h2, h2']⟩
  · obtain ⟨-, -, h2⟩ := R.at_bar (acc_mem hop).2 hi hl; exact (rd h2).2 op hop
  · obtain ⟨-, -, m, p, h | h⟩ := R.at_bar (.inr hw) hi hl
    · obtain ⟨m', S, hh⟩ := ((H.good W.ha e).arr h).history
      rw [hh.value]; change (((Wd.bar c id).mode k).state m' S).owed = false
      simp only [Wd.mode]; split <;> rfl
    · obtain ⟨_, h⟩ := H.returns W.ha ⟨m, h⟩; exact (h.readOnly hw).elim

end Lachesis.GemmListener
