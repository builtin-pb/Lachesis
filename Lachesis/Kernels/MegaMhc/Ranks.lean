import Kernels.MegaMhc.Turns

/-! # One order of a slot's uses

The words of a slot go round, `C`, and so do its uses: the one of rank `r` waits at the word `r % C.length` and ends at the next. `Rank` says that a use has a rank, `Rank.before` that a lower rank is done with before a higher one begins, and `Pair` what causality asks of that by proxies. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

variable {S : Launches} {X : Run S}

namespace Ways
variable (W : Ways X)

/-- `P` is so of all that a thread of the block does past the wait that uses of rank `r` begin with. -/
def Stage (P : X.E → Prop) (u : Threads S) (C : List Nat) (r : Nat) : Prop := W.Reaches P u (C.getD (r % C.length) 0) ((r - 1) / C.length)
/-- **The use `e` of a slot has rank `r`**: all that reaches the wait that it begins with reaches it, and `Q`, that ends it, reaches the next. -/
structure Rank (Q : X.E → Prop) (e : X.E) (u : Threads S) (C : List Nat) (r : Nat) : Prop where
  gets : ∀ {P : X.E → Prop}, X.Lasts P → 0 < r → W.Stage P u C r → P e
  gives : W.Stage (X.Since Q) u C (r + 1)

variable {W} in
theorem Rank.map {Q Q' : X.E → Prop} {e : X.E} {u : Threads S} {C : List Nat} {r : Nat} (h : W.Rank Q e u C r) (f : ∀ x, Q x → Q' x) : W.Rank Q' e u C r :=
  ⟨h.gets, fun v a b i lt _ _ _ _ g1 g2 g3 => let ⟨y, h1, h2⟩ := h.gives v a b i lt g1 g2 g3; ⟨y, f y h1, h2⟩⟩

/-- Each word of the round rests on the one before, by arrivals. -/
def spun (C : List Nat) : Bool := !C.isEmpty && (List.range C.length).all fun i => let y := C.getD ((i + 1) % C.length) 0; words.contains y && !commits.contains y && Nat.beq (prior y) (C.getD i 0) && (Nat.beq i 0 || Nat.beq (late y) 1)

variable {W}
theorem Turn.rank {Q : X.E → Prop} {e : X.E} {u : Threads S} {C : List Nat} {r y n y' n' : Nat} (T : W.Turn Q e u y n y' n') (h1 : 0 < r → C.getD (r % C.length) 0 = y ∧ (r - 1) / C.length < n) (h2 : C.getD ((r + 1) % C.length) 0 = y') (h3 : n' ≤ r / C.length) : W.Rank Q e u C r :=
  ⟨fun L h0 R => T.gets L (h1 h0).2 ((h1 h0).1 ▸ R), by unfold Stage; rw [h2]; exact T.gives.mono h3⟩

theorem Stage.next (B : W.Begun) {P : X.E → Prop} (L : X.Lasts P) {u : Threads S} {C : List Nat} (hC : spun C = true) {r : Nat} (h0 : 0 < r) (R : W.Stage P u C r) : W.Stage P u C (r + 1) := by
  unfold spun at hC
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hC
  obtain ⟨hC, hA⟩ := hC
  have hl : 0 < C.length := List.length_pos_iff.2 hC
  have := List.all_eq_true.1 hA (r % C.length) (List.mem_range.2 (Nat.mod_lt _ hl))
  rw [Nat.mod_add_mod] at this
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  unfold Stage at R ⊢
  rw [← h3] at R
  refine (R.next B L (List.contains_iff_mem.1 h1) h2).mono ?_
  rw [Nat.add_sub_cancel]
  generalize C.length = c at *
  have e := Nat.div_add_mod r c
  rcases h4 with h4 | h4
  · have h5 : (r - 1) / c < r / c := by
      rw [Nat.div_lt_iff_lt_mul hl, Nat.mul_comm]; omega
    have h6 := Nat.succ_le_of_lt h5
    exact (Nat.sub_le _ _).trans h6
  · rw [h4]; exact Nat.div_le_div_right (Nat.sub_le _ _)
theorem Stage.later (B : W.Begun) {P : X.E → Prop} (L : X.Lasts P) {u : Threads S} {C : List Nat} (hC : spun C = true) {r r' : Nat} (h0 : 0 < r) (h : r ≤ r') (R : W.Stage P u C r) : W.Stage P u C r' := by
  induction h with
  | refl => exact R
  | step h ih => exact ih.next B L hC (h0.trans_le h)

/-- **What has the lower rank is done with first**, -/
theorem Rank.before (B : W.Begun) {Q Q' : X.E → Prop} {a b : X.E} {u u' : Threads S} {C : List Nat} {r r' : Nat} (ha : W.Rank Q a u C r) (hb : W.Rank Q' b u' C r') (h1 : u.1 = u'.1) (h2 : u.2.1.val = u'.2.1.val) (hC : spun C = true) (h : r < r') : X.Since Q b :=
  hb.gets (Run.since_lasts Q) (by omega) ((ha.gives.later B (Run.since_lasts Q) hC (Nat.succ_pos r) h).into h1.symm h2.symm)
/-- also where commits are in the round, for an odd distance in a round of two. -/
theorem Rank.across {Q Q' : X.E → Prop} {a b : X.E} {u u' : Threads S} {y y' r r' : Nat} (ha : W.Rank Q a u [y, y'] r) (hb : W.Rank Q' b u' [y, y'] r') (h1 : u.1 = u'.1) (h2 : u.2.1.val = u'.2.1.val) (h : r < r') (ho : (r' - r) % 2 = 1) : X.Since Q b := by
  refine hb.gets (Run.since_lasts Q) (by omega) ?_
  have := ha.gives
  unfold Stage at this ⊢
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at this ⊢
  rw [show r' % 2 = (r + 1) % 2 by omega]
  exact (this.mono (by omega)).into h1.symm h2.symm
end Ways

/-! ## By proxies -/

section
variable {κ : Fin S.launches.length} {c : Nat}

/-- All that the access touches is in the shared array of the block. -/
structure Run.Inside (X : Run S) (κ : Fin S.launches.length) (c : Nat) (e : X.E) : Prop where
  addr : X.H.address e = some 0
  all : ∀ l, X.H.In e l → X.H.space l = .shared ∧ X.H.home l = (κ.val, c)
/-- And a unit makes it, so in the asynchronous proxy. -/
structure Run.Async (X : Run S) (κ : Fin S.launches.length) (c : Nat) (e : X.E) : Prop extends X.Inside κ c e where
  proxy : X.H.proxy e = .async
  cta : X.H.ctaOf e = (κ.val, c)

theorem Run.sm_place (X : Run S) (κ : Fin S.launches.length) (c o : Nat) : X.H.space (sm ⟨S, κ⟩ c o) = .shared ∧ X.H.home (sm ⟨S, κ⟩ c o) = (κ.val, c) := by
  obtain ⟨name, -, -, -, -, -, -, hs, hh, -⟩ := id X.he
  exact ⟨by rw [hs]; exact Setup.space_sm (k := ⟨S, κ⟩) c o, by rw [hh]; rfl⟩

theorem Run.inside_of (X : Run S) {e : X.E} (hi : ¬X.H.IsInit e) (hne : ∃ l, X.H.In e l) (h : ∀ l, X.H.In e l → ∃ o, l = sm ⟨S, κ⟩ c o) : X.Inside κ c e := by
  refine ⟨?_, fun l hl => by obtain ⟨o, rfl⟩ := h l hl; exact X.sm_place κ c o⟩
  obtain ⟨fp, h1, h2⟩ := fp_raw hi
  rw [h2]
  obtain ⟨l, hl⟩ := hne
  unfold Exec.In at hl h
  rw [h1] at hl h
  cases fp with
  | nil => simp at hl
  | cons l0 fp =>
    obtain ⟨o, h3⟩ := h _ (List.mem_map_of_mem (List.mem_cons_self ..))
    rw [((Launches.lone nofun : (sid S).Lone (sm ⟨S, κ⟩ c o)).name _).1 h3]
    exact Launches.address_own (l := .byte smem (some (c, none)) o) nofun _

theorem Run.async_of (X : Run S) {e i0 : X.E} {b : Access Loc X.E .unit} {a : AsyncOp} (he : X.H.ev e = .unit i0 b) (hb : b.op.obj = false) (hi : X.H.asyncOp i0 = some a) (ha : a.asyncProxy = true) (hm : ∀ q, b.op.operand? ≠ some (.map q)) (hne : ∃ l, X.H.In e l) (h : ∀ l, X.H.In e l → ∃ o, l = sm ⟨S, κ⟩ c o) : X.Async κ c e := by
  have I := X.inside_of (by rintro ⟨_, _, h⟩; rw [he] at h; cases h) hne h
  have hp : X.H.proxy e = .async := proxy_async he hb hi ha (fun l hl => by
    have h1 := h _ (by unfold Exec.In; rw [Exec.fp_unit he]; exact List.mem_map_of_mem hl)
    obtain ⟨o, h1⟩ := h1
    rw [((Launches.lone nofun : (sid S).Lone (sm ⟨S, κ⟩ c o)).name _).1 h1]; exact fun h => by have := (X.sm_place κ c o).1.symm.trans h; cases this) hm
  exact ⟨I, hp, ctaOf_shared hp I.all (by obtain ⟨l, hl⟩ := hne; exact List.ne_nil_of_mem hl) (fun l hl => by obtain ⟨o, rfl⟩ := h l hl; exact Launches.lone nofun)⟩

theorem Run.Async.cause {a b f : X.E} (ha : X.Async κ c a) (hb : X.Async κ c b) (hf : X.Ends a f) (h : f = b ∨ X.H.BasePath f b) (hne : a ≠ b) : X.H.Cause a b :=
  .inl (BaseCause.one_proxy (h.elim (fun h => h ▸ hf.1.reach) hf.1.reach.path) hne (ha.proxy.trans hb.proxy.symm) (.inr (ha.cta.trans hb.cta.symm)) (ha.addr.trans hb.addr.symm))

theorem Run.Async.ends {a f i0 : X.E} {o : AsyncOp} (ha : X.Async κ c a) (h0 : X.H.issueOf a = some i0) (hu : X.H.asyncOp i0 = some o) (hn : o ≠ .bulkGroup) (hf : X.H.CompletedBy a f) : X.Ends a f := by
  refine ⟨hf, fun t r k n h => ?_⟩
  obtain ⟨-, ⟨-, h1⟩ | ⟨j, c', ⟨h1, h2⟩, h3⟩⟩ := hf
  · simp [Exec.obj, h, Exec.acc?] at h1
  · cases h0.symm.trans h1
    cases hu.symm.trans h2
    rw [TrackedByArm, h] at h3
    rcases h3.1 with h3 | h3
    · exact hn h3
    · rw [ha.proxy] at h3; cases h3

theorem Run.Async.then_own {a b f : X.E} (ha : X.Async κ c a) (hb : X.Inside κ c b) (pb : X.H.proxy b = .generic) (hu : X.H.IsBulk a) (hf : X.Ends a f) (h : X.H.BasePath f b) (hne : a ≠ b) : X.H.Cause a b :=
  .inl (ProxyPreserved.cross hne hf.1.reach (.inr (.inr (.inr ⟨hu, hf.1, .inr hf.2⟩))) (.inl pb) h (ha.addr.trans hb.addr.symm))

theorem Run.Async.after_own {a b f : X.E} {u : Threads S} (hb : X.Async κ c b) (ha : X.Inside κ c a) (pa : X.H.proxy a = .generic) (hf : Ways.Fenced X a u f) (h1 : u.1 = κ) (h2 : u.2.1.val = c) (h : X.H.BasePath f b) (hne : a ≠ b) : X.H.Cause a b := by
  obtain ⟨hp, v, r, k, e1, e2, hf⟩ := hf
  have hc : X.H.ctaOf f = (κ.val, c) := by rw [Run.cta_own hf]; exact Prod.ext (congrArg Fin.val (e1.trans h1)) (e2.trans h2)
  exact .inl (ProxyPreserved.cross hne hp.reach (.inl pa) (.inr (.shared hf hb.proxy (hb.cta.trans hc.symm) (by rw [hc]; exact hb.all))) h (ha.addr.trans hb.addr.symm))
end
end Lachesis.MegaMhc
