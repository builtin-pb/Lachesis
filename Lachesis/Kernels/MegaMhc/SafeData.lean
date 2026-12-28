import Kernels.MegaMhc.SafeWords
import Kernels.MegaMhc.SafeAlloc
import Kernels.MegaMhc.Guarded
import Kernels.MegaMhc.Fed
import Kernels.MegaMhc.BufferSafe
import Kernels.MegaMhc.Drained

/-! # What the stream keeps in memory is used well

The word that holds the base of Tensor Memory, the parameters, and global memory: what is read of each is a number, and nothing races. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000 in
private theorem base_items : (Tag.all.all fun t => t.log.items.all fun it => match it.place with | some (.sm _ 4 226584 _) => Nat.beq it.pc 466 && plainly (lines it.pc).2 && !stores (lines it.pc).2 | _ => true) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem quiet_items : (Tag.all.all fun t => t.log.items.all fun it => match it.place with | some .quiet => still (lines it.pc).2 || plainly (lines it.pc).2 && !stores (lines it.pc).2 | some .scale => plainly (lines it.pc).2 && !stores (lines it.pc).2 | _ => true) = true := by decide +kernel

variable {S : Launches} {X : Run S}

/-- What a plain access does is plain data. -/
theorem Plainly.data {X : Run S} {e : X.E} {st : Bool} {t : Threads S} {r : Threads S × Nat} {k : Nat} {fp : List (sid S).Loc} {op : Op Empty .thread} (h : X.H.ev e = .own t r k (.acc ⟨fp, op⟩)) (P : Plainly st op) : X.H.Data e := by
  rcases P with ⟨-, v, rfl⟩ | ⟨-, V, rfl⟩; exacts [.read h, .write h]

namespace Ways
variable {W : Ways X} {κ : Fin S.launches.length} {c o : Nat} {e w : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr : Bool}

/-! ## The base of Tensor Memory -/

section
variable (W) (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) (hall : ∀ v i, X.Here v i)
include hT hall

/-- What writes the word is the block's allocation. -/
theorem base_store (hi : ¬X.H.IsInit e) (hw : X.H.Writes e) (ho : 226584 ≤ o ∧ o < 226588) (hl : X.H.In e (sm ⟨S, κ⟩ c o)) :
    ∃ (u : Threads S) (i b : Nat) (hn : i < (X.all u).length), u.1 = κ ∧ u.2.1.val = c ∧ u.2.2.val = 96 ∧ (W.st u i).pc = 53 ∧ (X.all u)[i] ≠ ⟨[], []⟩ ∧ (∀ j z, ownAt X.all u i 4 j = some z → j = 0) ∧
      X.H.ev e = .own u (u, i) 4 (.acc ⟨smw ⟨S, u.1⟩ u.2.1 226584 4, .write .weak (32 * b)⟩) := by
  obtain ⟨u, n, r, rfl, h2, h3, h4, hm, h5⟩ := Guide.mark_of hi hw hl
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h3
  have h53 : (W.st u n).pc = 53 := by by_contra h; exact base_kept (X.setup u.1) (W.tape u) h3 h ho hm
  have h0 : crossed (W.st u) n = 0 := by
    by_contra h
    have := late_pc (X.setup u.1) (W.tape u) hn.le (Nat.pos_of_ne_zero h); omega
  obtain ⟨h96, -⟩ := W.stores hT hn (hall _ _) h0 ho hm
  obtain ⟨⟨b, h6⟩, h7⟩ := W.store_ev hT hn (hall _ _) h0 ho hm h5
  exact ⟨u, n, b, hn, rfl, h2, h96, h53, by rintro h; rw [h] at hm; simp [MegaMhc.Marks] at hm, h7, h6⟩

/-- So one store does. -/
theorem base_one (hi : ¬X.H.IsInit e) (hw : X.H.Writes e) (hi' : ¬X.H.IsInit w) (hw' : X.H.Writes w) (ho : 226584 ≤ o ∧ o < 226588) (hl : X.H.In e (sm ⟨S, κ⟩ c o)) (hl' : X.H.In w (sm ⟨S, κ⟩ c o)) : e = w := by
  obtain ⟨u, i, _, hn, rfl, rfl, h1, h2, h3, h4, h5⟩ := W.base_store hT hall hi hw ho hl
  obtain ⟨⟨κ', c', t'⟩, i', _, hn', g1, g2, g3, g4, g5, g6, g7⟩ := W.base_store hT hall hi' hw' ho hl'
  obtain ⟨κ, c, t⟩ := u
  obtain rfl : κ' = κ := g1
  obtain rfl : c' = c := Fin.ext g2
  obtain rfl : t' = t := Fin.ext (g3.trans h1.symm)
  obtain rfl := W.one_alloc hn (W.paid _ _ hn.le (hall _ _)) h3 h2 hn' (W.paid _ _ hn'.le (hall _ _)) g5 g4
  exact Guide.same_ev h4 h5 g7

/-- What only reads it is a load past the barrier, which the store precedes. -/
theorem base_load (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hw : ¬X.H.Writes e) (ho : 226584 ≤ o ∧ o < 226588) (hl : X.H.In e (sm ⟨S, κ⟩ c o)) :
    X.H.Data e ∧ ∃ w, X.H.Writes w ∧ ¬X.H.IsInit w ∧ X.H.In w (sm ⟨S, κ⟩ c o) ∧ X.H.Cause w e := by
  obtain ⟨t, j, x, it, p, wr, rfl, U, D⟩ := W.shared hi hm hl
  obtain rfl : wr = false := by cases wr <;> first | rfl | exact (hw (U.writes.1 rfl)).elim
  obtain ⟨-, -, rfl⟩ := (U.past_slots D (by omega)).resolve_left fun h => by omega
  have hc := List.all_eq_true.1 (List.all_eq_true.1 base_items x.1 (Tag.mem_all _ (W.tag_ok _ U.tag))) it U.item
  rw [U.place] at hc
  simp only [Bool.and_eq_true, Nat.beq_eq] at hc
  obtain ⟨⟨h466, -⟩, -⟩ := hc
  obtain ⟨i0, k0, z0, h0⟩ := U.step.step
  have hn := (List.getElem?_eq_some_iff.1 (Run.own_pos h0).choose_spec.choose_spec.1).1
  have hp := W.paid _ _ hn.le (hall ⟨κ, t⟩ _)
  obtain ⟨m, p, hr, -⟩ := At.ld_shared (X.setup κ) (W.at_load U.tag U.item h466 hn hp) (by simp) (by decide) (by decide) (by decide) (by decide)
  have he : ∃ v, X.H.ev e = .own ⟨κ, t⟩ (⟨κ, t⟩, W.base ⟨κ, t⟩ j + it.o) 0 (.acc ⟨smw ⟨S, κ⟩ t.1 226584 4, .read .weak .ret v⟩) := by
    refine ⟨m 0, U.step.own ?_⟩
    rw [List.getElem?_eq_getElem hn, hr]; rfl
  obtain ⟨v, he⟩ := he
  have hpc : (W.st ⟨κ, t⟩ (W.base ⟨κ, t⟩ j + it.o)).pc = 466 := ((W.leg _ U.tag (m := it.o) (by omega) hp).item it U.item (Nat.le_refl _) hn).pc.trans h466
  have hx : 0 < crossed (W.st ⟨κ, t⟩) (W.base ⟨κ, t⟩ j + it.o) := by
    by_contra h
    have := early_pc (X.setup κ) (W.tape ⟨κ, t⟩) hn.le (by omega)
    omega
  obtain ⟨_, -, -, _, b, -, -, -, w, h1, -, h2⟩ := W.stored hT he hx
  have fw : X.H.fp w = X.H.fp e := by rw [fp_own h1, fp_own he]; rfl
  exact ⟨.read he, w, by simp [Exec.Writes, Exec.acc?, h1, Op.writes], not_init_own h1, by unfold Exec.In at hl ⊢; rwa [fw],
    X.ha.base_cause (h2 (by simp [Exec.tcgen05, he])) (by simp [Exec.proxy, h1]) (by simp [Exec.proxy, he]) (by simp [Exec.address, h1, he, Ev.fp])⟩

/-- **The word of the base is used well.** -/
theorem base_protected (κ : Fin S.launches.length) (c : Nat) (ho : 226584 ≤ o ∧ o < 226588) {done : Prop} : X.H.Protected (sm ⟨S, κ⟩ c o) done := by
  have num {w : X.E} (hw : X.H.Writes w) (hi : ¬X.H.IsInit w) (hl : X.H.In w (sm ⟨S, κ⟩ c o)) : ∃ n, X.H.wv w = .num n := by
    obtain ⟨_, _, b, _, -, -, -, -, -, -, h⟩ := W.base_store hT hall hi hw ho hl
    exact ⟨32 * b, by simp [Exec.wv, h, Exec.acc?]⟩
  refine .of_numbers X.ha ?_ (@fun e w re ie oe le ww lw => ?_) (fun hf e hi hm hl op hop => ?_) init_array num (by rw [(X.sm_place κ c o).1]; nofun) W.near_array
  · rintro ⟨a, b, wa, mb, ia, ib, la, lb, su, at_, h1, h2, -⟩
    by_cases wb : X.H.Writes b
    · exact Exec.ne_of_conflict wa ia su at_ (W.base_one hT hall ia wa ib wb ho la lb)
    · obtain ⟨-, w, ww, iw, lw, h3⟩ := W.base_load hT hall ib mb wb ho lb
      obtain rfl := W.base_one hT hall ia wa iw ww ho la lw
      exact h1 h3
  · by_cases iw : X.H.IsInit w
    swap
    · exact .inl (num ww iw lw)
    have we : ¬X.H.Writes e := fun h => by
      obtain ⟨_, _, _, _, -, -, -, -, -, -, h⟩ := W.base_store hT hall ie h ho le
      simp [Exec.Reads, Exec.acc?, h, Op.reads] at re
    obtain ⟨-, z, wz, iz, lz, h3⟩ := W.base_load hT hall ie (.inl re) we ho le
    exact .inr (.inr ⟨z, wz, lz, X.ha.wf.co_init _ _ iw wz ⟨_, lw, lz⟩ (by rintro rfl; exact iz iw), by rintro rfl; exact we wz, h3⟩)
  · have hd : X.H.Data e := by
      by_cases we : X.H.Writes e
      · obtain ⟨_, _, _, _, -, -, -, -, -, -, h⟩ := W.base_store hT hall hi we ho hl; exact .write h
      · exact (W.base_load hT hall hi hm we ho hl).1
    exact hd.2.2 op hop fun hr => hf.value X.ha hr hd.1

/-- **Every byte of the block's array is used well.** -/
theorem array_protected (B : W.Begun) (κ : Fin S.launches.length) (c o : Nat) {done : Prop} : X.H.Protected (sm ⟨S, κ⟩ c o) done := by
  rcases Nat.lt_or_ge o 226304 with h | h
  · exact W.shared_protected B κ c h
  rcases Nat.lt_or_ge o 226584 with h' | h'
  · exact W.safe_word B κ c ⟨h, h'⟩
  rcases Nat.lt_or_ge o 226588 with h1 | h1
  · exact W.base_protected hT hall κ c ⟨h', h1⟩
  rcases Nat.lt_or_ge o 226592 with h2 | h2
  · exact W.ticket_protected κ c ⟨h1, h2⟩
  -- nothing touches what lies past the tickets
  have none_ {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e (sm ⟨S, κ⟩ c o)) : False := by
    obtain ⟨t, j, x, it, p, wr, rfl, U, D, H⟩ := W.shared_all hi hm hl
    obtain rfl := D.at_ticket (W.fits _) (W.tag_ok _ U.tag) U.item U.place h1
    obtain ⟨l', h3, h4⟩ := H _ hl
    obtain ⟨-, -, rfl⟩ := sm_of X h4 h3
    obtain ⟨-, q, hq, h5⟩ := h4
    have := (sm_inj.1 h5).2.2
    simp only [Rel.at] at this; omega
  exact ⟨fun _ hw _ hi _ hl _ _ => (none_ hi (.inr hw) hl).elim, fun hr hi _ hl _ _ => (none_ hi (.inl hr) hl).elim, fun _ _ hi hm hl => (none_ hi hm hl).elim,
    fun _ _ _ hw hi _ hl => (none_ hi (.inr hw.1) hl).elim, fun _ _ hi hm hl => (none_ hi hm hl).elim, fun _ _ hr => (none_ hr.not_init hr.1 hr.2.1).elim, fun _ _ _ hw hi hl _ => (none_ hi (.inr hw) hl).elim⟩
end

/-! ## The parameters -/

/-- A line that touches a parameter is a load. -/
theorem _root_.Lachesis.MegaMhc.Place.Hits.arg {k : Job} {ρ : Valuation} {c w L d B : Nat} {wr : Bool} {y : String} {q : Nat} {p : Place} (H : p.Hits k ρ c w L d B wr (k.own (.byte y none q))) : p = .quiet := by
  have h1 : ¬Plain k (k.own (.byte y none q)) := fun h => have ⟨_, e, _, _, h⟩ := h.apart; h _ _ _ (Prod.mk.inj e).2.symm
  cases p <;> first | rfl | (simp [Place.Hits, h1, sm, gl, cl, Job.own] at H)
theorem argument (W : Ways X) (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) {y : String} {q : Nat} (hl : X.H.In e ((some κ.val, .byte y none q) : Loc)) : X.H.Data e ∧ ¬X.H.Writes e := by
  obtain ⟨u, j, x, it, r, s', wr, hx, hit, hf, hw, hA, hh⟩ := W.hits hi hm
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 (List.all_eq_true.1 item_place x.1 (Tag.mem_all _ (Who.okay (W.fits u) hx))) it hit)
  have ha := Who.at_of ((W.fits u).w) hx
  have U : W.Use e u j x it p wr := ⟨hx, ha, hit, hp, hf, hw⟩
  obtain ⟨l', h1, h2⟩ := hh _ hl
  have hP := place_hits (X.setup u.1) (W.nums hx ha) (hA U.bare) h2 (p := p) (by unfold Item.place at hp; simpa [U.bare] using hp)
  obtain rfl : l' = Job.own ⟨S, u.1⟩ (.byte y none q) := by
    rcases hP.kind with ⟨l0, rfl, h3, -, -⟩ | ⟨o', rfl⟩ | ⟨b', o', rfl⟩ | ⟨q', j', rfl⟩
    · rw [Launches.byte_own h3] at h1; rw [(Prod.mk.inj h1).2]
    · rw [byte_sm (k := ⟨S, u.1⟩)] at h1; simp [sm] at h1
    · rw [byte_gl (k := ⟨S, u.1⟩) _ _ (X.setup u.1).mem] at h1; simp [MegaMhc.hp] at h1
    · rw [Launches.byte_own (by rintro _ _ ⟨⟩)] at h1; simp at h1
  obtain rfl := hP.arg
  have hc := List.all_eq_true.1 (List.all_eq_true.1 quiet_items x.1 (Tag.mem_all _ (W.tag_ok _ hx))) it hit
  rw [hp] at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc
  rcases hc with hc | ⟨hc, hs⟩
  · obtain ⟨_, e', _, _, h⟩ := (still_plain (X.setup u.1) (hA U.bare) h2 hc).apart
    exact (h _ _ _ (Prod.mk.inj e').2.symm).elim
  · obtain ⟨k, fp, op, h, P⟩ := U.own_of ⟨hc, hs⟩ hm
    refine ⟨P.data h, ?_⟩
    rcases P with ⟨-, v, rfl⟩ | ⟨h, -⟩
    · simp [Exec.Writes, Exec.acc?, h, Op.writes]
    · cases h

/-! ## Global memory -/

theorem heap_space {i o : Nat} : X.H.space ((none, .heap i o) : Loc) = .global := by rw [X.he.space]; rfl
theorem np_hp (X : Run S) {b : Buf} : ∀ l', (sid S).byte l' = hp ⟨S, κ⟩ b o → ¬Plain ⟨S, u.1⟩ l' := by
  intro l' h hp'
  obtain ⟨_, rfl, h3, _, _⟩ := hp'.apart
  rw [Launches.byte_own h3] at h; simp [hp] at h

/-- **An access of a buffer is plain data**, and a write is of a number, where what is read of shared memory is one. -/
theorem heap_data (W : Ways X) (hs : ∀ c o, X.H.FedAt (sm ⟨S, κ⟩ c o)) {b : Buf} (hc : b ≠ .counters) (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e (hp ⟨S, κ⟩ b o)) : X.H.Data e ∧ (X.H.Writes e → ∃ n, X.H.wv e = .num n) := by
  obtain ⟨u, j, x, it, p, wr, h3, U, H⟩ := W.heap hi hm hl
  obtain rfl := h3.resolve_left hc
  rcases H with ⟨hg, rfl, -, rfl, -⟩ | ⟨-, -, rfl, rfl, -, -, -⟩ | ⟨-, rfl, rfl, -, -⟩ | ⟨-, rfl, rfl, -, -⟩
  · obtain ⟨_, _, V, _, -, h⟩ := U.word hg hc
    cases wr
    · exact ⟨.read h, fun hw => by simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw⟩
    · exact ⟨.write h, fun _ => ⟨V, by simp [Exec.wv, Exec.acc?, h]⟩⟩
  · have hc := List.all_eq_true.1 (List.all_eq_true.1 quiet_items x.1 (Tag.mem_all _ (W.tag_ok _ U.tag))) it U.item
    rw [U.place] at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨k, fp, op, h, P⟩ := U.own_of hc hm
    exact ⟨P.data h, fun hw => by have := U.writes.2 hw; cases this⟩
  · have hw : ¬X.H.Writes e := fun hw => by have := U.writes.2 hw; cases this
    obtain ⟨i0, ⟨fp, op⟩, h1, -, D⟩ := U.unit rfl hm hl (np_hp X)
    rcases D with ⟨-, v, rfl⟩ | ⟨s, rfl⟩ | rfl | ⟨-, h2⟩
    · exact ⟨.unit_read h1, fun h => (hw h).elim⟩
    · exact (hw (by simp [Exec.Writes, Exec.acc?, h1, Op.writes])).elim
    · exact (hw (by simp [Exec.Writes, Exec.acc?, h1, Op.writes])).elim
    · exfalso
      unfold Exec.In at hl
      rw [Exec.fp_unit h1] at hl
      obtain ⟨l', h3, h4⟩ := List.mem_map.1 hl
      dsimp only at h2 h3
      rw [h2] at h3
      simp only [mb, List.mem_map] at h3
      obtain ⟨_, -, rfl⟩ := h3
      rw [byte_sm (k := ⟨S, u.1⟩)] at h4; exact hp_ne_sm h4.symm
  · obtain ⟨⟨i0, b', s, h4, h5, h6⟩, -⟩ := U.taken hm hl
    exact ⟨by obtain ⟨fp, op⟩ := b'; dsimp only at h5; subst h5; exact .copy h4, fun _ => U.number hs h4 h5 h6⟩

/-- A byte of the counters that is touched is of a word. -/
theorem in_word (W : Ways X) (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) (hl : X.H.In e (hp ⟨S, κ⟩ .counters o)) : ∃ m < 32768, ((none, .heap 0 o) : Loc) ∈ cntw S m := by
  obtain ⟨u, j, x, it, p, wr, -, U, H⟩ := W.heap hi hm hl
  obtain ⟨m, v, -, hv, rfl, c, rfl⟩ := H.counts U.who
  obtain ⟨g, v', hg, hv', hb, ho⟩ := H.off_of
  have := (heap_range (W.fits u) (show (W.who u).At _ (x.1, x.2) from U.who) hg).2
  rw [hb] at this
  exact ⟨m, by simp only [Buf.bytes] at this; omega, mem_cntw.2 ⟨v, hv, rfl⟩⟩

/-- **Every byte of global memory is used well.** -/
theorem heap_protected (W : Ways X) (hs : ∀ (κ : Fin S.launches.length) c o, X.H.FedAt (sm ⟨S, κ⟩ c o)) (κ : Fin S.launches.length) (b : Buf) (o : Nat) {done : Prop} : X.H.Protected (hp ⟨S, κ⟩ b o) done := by
  have near {e : X.E} : ¬X.H.Remote e (hp ⟨S, κ⟩ b o) := fun hr => by
    have := hr.2.2.1; rw [show X.H.space (hp ⟨S, κ⟩ b o) = .global from heap_space] at this; rcases this with h | h <;> cases h
  have start {w : X.E} (hi : X.H.IsInit w) (hl : X.H.In w (hp ⟨S, κ⟩ b o)) : (X.H.wv w).obj = false := by
    obtain ⟨l', v, he⟩ := id hi
    obtain rfl : l' = _ := by have : _ ∈ X.H.fp w := hl; simpa [Exec.fp, he, eq_comm] using this
    have hv := X.he.initial_value he
    rw [show S.prog.init (hp ⟨S, κ⟩ b o) = _ from (X.setup κ).alloc_init b o] at hv
    have : X.H.wv w = v := by simp [Exec.wv, he]
    rw [this, hv]
    cases ((S.launches[κ].ℓ.allocs[buffers.idxOf b]?).bind (·.init o)) <;> rfl
  by_cases hc : b = .counters
  · subst hc
    refine .of_numbers X.ha (W.count_race o) (W.fed_of_shared hs _ _ _) (fun hf e hi hm hl op hop => ?_) start (fun {w} hw hi hl => ?_) (by rw [show X.H.space (hp ⟨S, κ⟩ .counters o) = .global from heap_space]; nofun) near
    · obtain ⟨m, hm', hw⟩ := W.in_word hi hm hl
      by_cases we : X.H.Writes e
      · obtain ⟨κ', p, F⟩ := W.count_write hi we hw hl
        obtain ⟨-, _, s, bl, v, h⟩ := (W.count_tally hm').adds e (W.mem_adders.2 ⟨_, _, F⟩)
        obtain ⟨n, hn⟩ := hf.value X.ha (r := e) (by simp [Exec.Reads, h, Op.reads]) (by simp [Exec.obj, h, Op.obj, Upd.obj])
        obtain rfl : v = .num n := by simpa [Exec.rv, h, Op.rv?] using hn
        rw [h] at hop; cases hop; rfl
      · obtain ⟨u, i, k, cond, v, hcond, h⟩ := W.count_poll hi hm we hw hl
        have hr : X.H.Reads e := hm.resolve_right we
        have h' : X.H.rv e = v := by simp [Exec.rv, Exec.acc?, h, Op.rv?]
        obtain ⟨n, hn⟩ := hf.value X.ha hr (by simp [Exec.obj, Exec.acc?, h, Op.obj]; rcases hcond with rfl | rfl <;> rfl)
        obtain rfl := h'.symm.trans hn
        simp only [Exec.acc?, h, Option.map_some, Option.mem_def, Option.some.injEq] at hop
        subst hop
        rcases hcond with rfl | rfl <;> simp [Op.defined, zero_eval, Op.mapR]
    · obtain ⟨m, hm, hl'⟩ := W.in_word hi (.inr hw) hl
      have ha := W.mem_adders.2 (W.count_write hi hw hl' hl)
      have T := W.count_tally hm
      exact ⟨_, (T.adds w ha).value ((T.reader w ha).value T X.ha)⟩
  · refine .of_numbers X.ha (W.buffer_race hc) (W.fed_of_shared hs _ _ _) (fun hf e hi hm hl op hop => ?_) start (fun hw hi hl => (W.heap_data (hs κ) hc hi (.inr hw) hl).2 hw) (by rw [show X.H.space (hp ⟨S, κ⟩ b o) = .global from heap_space]; nofun) near
    have hd := (W.heap_data (hs κ) hc hi hm hl).1
    exact hd.2.2 op hop fun hr => hf.value X.ha hr hd.1
end Ways
end Lachesis.MegaMhc
