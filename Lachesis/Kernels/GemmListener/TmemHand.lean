import Kernels.GemmListener.TmemOver

/-! # The byte by which a pair hands an address on -/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded}

theorem Tmz.cell {c r q : Nat} : Tmz (.cell c r q) := .inl ⟨_, _, _, rfl⟩
theorem Tmz.alloc {c n : Nat} : Tmz (.alloc c n) := .inr (.inl ⟨_, _, rfl⟩)
theorem Tmz.hand {c : Nat} : Tmz (.hand c) := .inr (.inr (.inl ⟨_, rfl⟩))
theorem not_cells {c : Nat} {z : Loc} (hz : ∀ c r q, z ≠ .cell c r q) : z ∉ cells c := fun h => by obtain ⟨_, -, _, -, h⟩ := mem_cells.1 h; exact hz _ _ _ h
theorem not_bytes {c o n : Nat} {z : Loc} (hz : ∀ c o, z ≠ sm c o) : z ∉ by_ c o n := fun h => by obtain ⟨_, h, -⟩ := mem_by.1 h; exact hz _ _ h

namespace World
/-- What is done to the byte: the first block of the pair waits until it is 0, and puts an address and 1; the other waits for that, and puts 0. -/
inductive Handed {E : Type} (W : World k d E) (c : Nat) (e : E) : Prop
  | wait {t i x j} {v : Val} (D : W.Do t i x j (.acc ⟨[.hand c], .read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) v⟩) e) (hx : x.act = .alloc) (h0 : ln t = 0) (hr : rk k c % 2 = 0) (hc : t.1.val = c)
  | put {t i x} {n : Nat} (D : W.Do t i x 5 (.acc ⟨[.hand c], .write (.strong .relaxed .cluster) (n + 1)⟩) e) (hx : x.act = .alloc) (h0 : ln t = 0) (hr : rk k c % 2 = 0) (hc : t.1.val = c)
  | get {t i x} {v : Val} (D : W.Do t i x 2 (.acc ⟨[.hand c], .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) v⟩) e) (hx : x.act = .alloc) (h0 : ln t = 0) (hr : rk k t.1 % 2 = 1) (hc : fst k t.1 = c)
  | clear {t i x} (D : W.Do t i x 4 (.acc ⟨[.hand c], .write (.strong .relaxed .cluster) 0⟩) e) (hx : x.act = .alloc) (h0 : ln t = 0) (hr : rk k t.1 % 2 = 1) (hc : fst k t.1 = c)

variable {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' m n c : Nat} {x x' : Entry} {y : Ev Loc} {e a b : E}

/-- What the units do to the places at hand, they do to cells. -/
theorem word_at (R : W.Right) {z : Loc} (hi : ¬W.H.IsInit e) (hl : W.H.In e z) (ht : Tmz z) (hz : ∀ c r q, z ≠ .cell c r q) : ∃ t i x j b, W.Do t i x j (.acc b) e ∧ TAcc k t.1 (ln t) x.act j b ∧ z ∈ b.fp := by
  rcases touch R hi hl ht with h | ⟨t, i, x, r, n, c, b0, i0, b, -, hU, hl⟩
  · exact h
  · exfalso
    generalize x.act = a at hU
    cases hU with
    | tcld => exact hz _ _ _ (List.mem_singleton.1 hl)
    | write | add => obtain ⟨_, -, _, -, h⟩ := mem_acc.1 hl; exact hz _ _ _ h

theorem hand_at (R : W.Right) (hi : ¬W.H.IsInit e) (hl : W.H.In e (.hand c)) : W.Handed c e := by
  have h1 : ∀ c' o, Loc.hand c ≠ sm c' o := fun _ _ h => by unfold sm at h; cases h
  have h2 : ∀ c' r q, Loc.hand c ≠ .cell c' r q := nofun
  obtain ⟨t, i, x, j, b, D, hT, hl⟩ := word_at R hi hl .hand h2
  have hf (h : rk k t.1 % 2 = 1) : bl k t.1 (rk k t.1 - 1) = fst k t.1 := by unfold fst lead; rw [h]
  generalize hx : x.act = a at hT
  cases hT
  case handE h0 hr hj => cases List.mem_singleton.1 hl; exact .wait D hx h0 hr rfl
  case handP h0 hr => cases List.mem_singleton.1 hl; exact .put D hx h0 hr rfl
  case handN h0 hr => cases List.mem_singleton.1 hl; exact .get D hx h0 hr (hf hr).symm
  case handZ h0 hr => cases List.mem_singleton.1 hl; exact .clear D hx h0 hr (hf hr).symm
  case cells => exact ((List.mem_append.1 hl).elim (not_cells h2) (not_cells h2)).elim
  case freeCells => exact (not_cells h2 hl).elim
  case ptrE | ptrO | ptr => exact (not_bytes h1 hl).elim
  all_goals cases List.mem_singleton.1 hl

/-- Such an event: an operation of the cluster's scope on the byte. -/
theorem Handed.op (h : W.Handed c e) : ∃ t r j o, W.H.ev e = .own t r j (.acc ⟨[.hand c], o⟩) ∧ bl k t.1 0 = bl k c 0 ∧ o.scope? = some .cluster ∧ o.obj = false ∧ (o.writes = true → ∃ n, W.H.wv e = .num n) := by
  have cl {t : Thread k} (h : fst k t.1 = c) : bl k t.1 0 = bl k c 0 := by rw [← h, clu_fst W t.1.isLt]
  cases h with
  | wait D _ _ _ hc => exact ⟨_, _, _, _, D.ev, by rw [hc], rfl, rfl, nofun⟩
  | put D _ _ _ hc => exact ⟨_, _, _, _, D.ev, by rw [hc], rfl, rfl, fun _ => ⟨_, by simp only [Exec.wv, acc?, D.ev]; rfl⟩⟩
  | get D _ _ _ hc => exact ⟨_, _, _, _, D.ev, cl hc, rfl, rfl, nofun⟩
  | clear D _ _ _ hc => exact ⟨_, _, _, _, D.ev, cl hc, rfl, rfl, fun _ => ⟨_, by simp only [Exec.wv, acc?, D.ev]; rfl⟩⟩

theorem Handed.moral (h : W.Handed c a) (h' : W.Handed c b) : W.H.MorallyStrong a b := by
  obtain ⟨t, r, j, o, h1, h2, h3, -⟩ := h.op
  obtain ⟨t', r', j', o', h1', h2', h3', -⟩ := h'.op
  have hc : clu t = clu t' := h2.trans h2'.symm
  have sm_ {o : Op Empty .thread} {f : Empty → E} : (o.mapR f).scope? = o.scope? := by
    cases o with
    | read s | write s | rmw s => cases s <;> rfl
    | _ => rfl
  refine .of_acc h1 h1' (.inr ⟨?_, ?_⟩) (by rintro v rfl; cases h3) (by rintro v rfl; cases h3')
  · simp [ScopeIncludes, scope?, acc?, h1, sm_, h3, W.clu_own h1, W.clu_own h1', hc]
  · simp [ScopeIncludes, scope?, acc?, h1', sm_, h3', W.clu_own h1, W.clu_own h1', hc]

theorem hand_num (R : W.Right) (hw : W.H.Writes a) (hl : W.H.In a (.hand c)) : ∃ n, W.H.wv a = .num n := by
  by_cases hi : W.H.IsInit a
  · exact ⟨0, by rw [W.init_val hi hl]; rfl⟩
  obtain ⟨t, r, j, o, h1, -, -, -, h⟩ := (hand_at R hi hl).op
  exact h (by
    have wr {f : Empty → E} : (o.mapR f).writes = o.writes := by cases o <;> rfl
    simpa [Exec.Writes, acc?, h1, wr] using hw)
end World

theorem held_hand {E : Type} {W : World k d E} {c : Nat} (R : W.Right) : Held W.H (.hand c) W.Done := by
  have hsp : W.H.space (.hand c) = .shared := by rw [(W.place_space _).1]; rfl
  refine ⟨fun _ _ _ hi hi' hl hl' _ => .inl (.inl ((World.hand_at R hi hl).moral (World.hand_at R hi' hl'))), fun _ _ _ _ hw hl => .inl (World.hand_num R hw hl), fun _ e hi _ hl op hop => ?_, fun hco _ ho _ _ hl _ => ?_, fun _ _ _ _ _ _ => by rw [hsp]; exact nofun, fun _ _ {a} hw _ hl _ => ?_⟩
  · have wt {t : Thread k} {i j : Nat} {x : Entry} {c' : Cmp} {v : Val} (D : W.Do t i x j (.acc ⟨[.hand c], .read (.strong .relaxed .cluster) (.wait (.cmp c' 8 false 0 false)) v⟩) e) : op.2.defined = true := by
      have h := W.ha.waitsSatisfied e ⟨.thread, .read (.strong .relaxed .cluster) (.wait (.cmp c' 8 false 0 false)) v⟩ (by simp [acc?, D.ev, Op.mapR]) rfl
      simp [acc?, D.ev, Op.mapR] at hop; subst hop
      simp only [Op.answers, beq_iff_eq] at h
      simp [Op.defined, h]
    cases World.hand_at R hi hl with
    | wait D => exact wt D
    | get D => exact wt D
    | put D | clear D => simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
  · obtain ⟨n, hn⟩ := World.hand_num R (W.ha.wf.co_wf _ _ hco).1 hl
    rw [hn] at ho; cases ho
  · obtain ⟨n, hn⟩ := World.hand_num R hw hl
    rw [hn]; rfl
end Lachesis.GemmListener
