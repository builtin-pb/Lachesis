import Kernels.MegaMhc.Found

/-! # The numbers that are loaded

A copy into the shared array puts the host's bytes in it, and a load of a slot takes them to registers. -/

namespace Lachesis
open Exec
variable {I : Ids} {E : Type} {G : Exec I E}
/-- `w` leaves byte `n` at `l`. -/
def Exec.Puts (G : Exec I E) (w : E) (l : I.Loc) (n : Nat) : Prop := ∀ i : Nat, (G.fp w)[i]? = some l → (G.wv w).part 8 i = some n
/-- `r` finds byte `n` at `l`. -/
def Exec.Gets (G : Exec I E) (r : E) (l : I.Loc) (n : Nat) : Prop := ∀ i : Nat, (G.fp r)[i]? = some l → (G.rv r).part 8 i = some n
theorem Exec.Puts.gets {w r : E} {l : I.Loc} {n : Nat} (ha : G.Admitted) (h : G.Puts w l n) (hrf : G.rf w l r) (hv : ∃ m, G.rv r = .num m) (h8 : (G.space l).bits = 8) : G.Gets r l n := by
  intro i hi
  obtain ⟨-, rr, lw, -⟩ := ha.wf.rf_wf _ _ _ hrf
  obtain ⟨m, hm⟩ := hv
  rcases ha.wf.rv_wf r rr with ⟨ho, -⟩ | ⟨-, H⟩
  · rw [hm] at ho; cases ho
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (show l ∈ G.fp w from lw)
    have := (H w l hrf).2 i j n hi hj
    rw [h8] at this
    exact this (h j hj)
theorem filter_at {α β : Type} (f : α → Option β) : ∀ (L : List α) (i : Nat) (v : α), (L.filter fun u => (f u).isSome)[i]? = some v → (L.filterMap f)[i]? = f v
  | [], _, _, h => by simp at h
  | a :: L, i, v, h => by
    cases hf : f a with
    | none => rw [List.filter_cons_of_neg (by simp [hf])] at h; rw [List.filterMap_cons_none hf]; exact filter_at f L i v h
    | some b =>
      rw [List.filter_cons_of_pos (by simp [hf])] at h; rw [List.filterMap_cons_some hf]
      cases i with
      | zero => simp at h; subst h; simp [hf]
      | succ i => simp at h ⊢; exact filter_at f L i v h
end Lachesis

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- The byte of an input at the launch. -/
def Job.byteAt (k : Job) (b : Buf) (o : Nat) : Nat := k.ℓ.word (b.addr k.ℓ + 4 * (o / 4)) / 256 ^ (o % 4) % 256

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X} {κ : Fin S.launches.length} {c o : Nat} {a e w : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr : Bool}

theorem hp_bits (X : Run S) {b : Buf} : (X.H.space (hp ⟨S, κ⟩ b o)).bits = 8 := by
  obtain ⟨name, -, -, -, -, -, -, hs, hh, -⟩ := id X.he
  rw [hs, show S.prog.space (hp ⟨S, κ⟩ b o) = .global from Setup.space_hp (k := ⟨S, κ⟩) ..]; rfl
theorem sm_bits (X : Run S) : (X.H.space (sm ⟨S, κ⟩ c o)).bits = 8 := by rw [(X.sm_place κ c o).1]; rfl

/-- **Who reads an input finds the host's bytes.** -/
theorem input_byte (W : Ways X) {b : Buf} (hin : b ∈ inputs) (hrf : X.H.rf w (hp ⟨S, κ⟩ b o) e) : X.H.Puts w (hp ⟨S, κ⟩ b o) (Job.byteAt ⟨S, κ⟩ b o) := by
  obtain ⟨ww, rr, lw, lr⟩ := X.ha.wf.rf_wf _ _ _ hrf
  have hi : X.H.IsInit w := by
    by_contra hi
    exact W.unwritten hi (.inr ww) lw (by simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at hin; tauto) ww
  obtain ⟨l', v, he⟩ := id hi
  obtain rfl : l' = _ := by have : _ ∈ X.H.fp w := lw; simpa [Exec.fp, he, eq_comm] using this
  have hv := X.he.initial_value he
  have ir := rr.not_init
  have hc : b ≠ .counters := by rintro rfl; simp [inputs] at hin
  have ho : o < b.bytes (Job.rows ⟨S, κ⟩) := by
    obtain ⟨u, j, x, it, p, wr, h1, U, H⟩ := W.heap ir (.inl rr) lr
    obtain rfl := h1.resolve_left hc
    rcases H with @⟨n, g, v, hg, hp, hv, rfl, ho⟩ | ⟨-, -, -, -, rfl, hv, ho⟩ | ⟨hb, -, -, hv, ho⟩ | ⟨-, -, hw, -, -⟩
    · have := (heap_range (W.fits u) (show (W.who u).At _ (x.1, x.2) from U.who) hg).2
      rw [W.rows_eq] at this; omega
    · change o < 12; split_ifs at ho <;> omega
    · exact at_bytes hb ho hv
    · subst hw; exact (W.unwritten ir (.inl rr) lr (by simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at hin; tauto) (U.writes.1 rfl)).elim
  rw [show S.prog.init (hp ⟨S, κ⟩ b o) = _ from (X.setup κ).init_input hin ho] at hv
  intro i h
  have : i = 0 := by simp [Exec.fp, he] at h; exact (List.getElem?_eq_some_iff.1 h).1 |> fun h => by simpa using h
  subst this
  simp only [Exec.wv, he, hv, Val.part, bits]
  rw [Nat.mul_zero, pow_zero, Nat.div_one]
  unfold Job.byteAt; norm_num

/-- **What a copy into the array leaves there**: the host's byte, or 0 where its box is past the buffer's end. -/
theorem fill_byte {b : Buf} (hin : b ∈ inputs) {o' q v : Nat} {y : Box} (U : W.Use a u j x it (.fill b o' q y) true) (h128 : o' % 128 = 0) (hq : put b o' v < q) (hl : X.H.In a (sm ⟨S, u.1⟩ u.2.1 (put b o' v))) :
    X.H.Puts a (sm ⟨S, u.1⟩ u.2.1 (put b o' v)) (((b.at (Job.rows ⟨S, u.1⟩) (y.coords u.2.1.val x.2.d) v).map (Job.byteAt ⟨S, u.1⟩ b)).getD 0) := by
  have wa := U.writes.1 rfl
  obtain ⟨i0, b', h, h0, hD⟩ := U.unit rfl (.inr wa) hl (np_sm X rfl)
  obtain ⟨r, hr, v0, v', rfl⟩ := U.record
  obtain ⟨name, hinj, h2⟩ := X.named
  obtain ⟨t, n, k, m, r', b0, e1, e2, e3, e4, e5⟩ := Prog.unit_name h2 h
  obtain ⟨n', m', e6, e7, -⟩ := Prog.own_name h2 h0
  cases e6
  rw [e4] at e7; cases e7
  obtain rfl := Option.some.inj (hr.symm.trans e2)
  obtain ⟨us, e8, e9⟩ := Option.bind_eq_some_iff.1 e3
  rcases k with _ | k <;> [skip; simp [tileRec] at e8]
  simp only [tileRec, List.getElem?_cons_zero, Option.some.injEq] at e8
  subst e8
  have e9 := List.mem_of_getElem? e9
  have e10 := congrArg Access.op e5
  have e11 := congrArg Access.fp e5
  dsimp only at e10 e11
  -- which place of a list holds the byte
  have pos : ∀ {P : Nat → Bool} {i : Nat}, ((((List.range b.box).filter P).map fun u' => sm ⟨S, u.1⟩ u.2.1 (put b o' u')).map (sid S).byte)[i]? = some (sm ⟨S, u.1⟩ u.2.1 (put b o' v)) → ((List.range b.box).filter P)[i]? = some v := by
    intro P i hi
    rw [List.map_map, List.getElem?_map] at hi
    obtain ⟨v1, h3, h4⟩ := Option.map_eq_some_iff.1 hi
    rw [h3]
    have h4 : sm ⟨S, u.1⟩ u.2.1 (put b o' v1) = sm ⟨S, u.1⟩ u.2.1 (put b o' v) := (byte_sm (k := ⟨S, u.1⟩) _ _).symm.trans h4
    simp [sm] at h4
    rw [put_inj h128 h4]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at e9
  have hD : (∃ s, b'.op = .copy s) ∨ b'.op = .write .weak 0 := by
    rcases hD with ⟨-, v1, h3⟩ | h3 | h3 | ⟨-, h3⟩
    · simp [Exec.Writes, Exec.acc?, h, h3, Op.writes] at wa
    · exact .inl h3
    · exact .inr h3
    · rw [Exec.In, Exec.fp_unit h, h3] at hl
      obtain ⟨d, h5, h4⟩ := List.mem_map.1 hl
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 h5
      rw [byte_sm (k := ⟨S, u.1⟩)] at h4
      simp [sm] at h4; omega
  rcases e9 with (rfl | rfl | rfl) | h5
  · rcases hD with ⟨s, hs⟩ | hs <;> rw [hs] at e10 <;> cases e10
  · obtain ⟨s, hs⟩ : ∃ s, b'.op = .copy s := hD.resolve_right fun hs => by rw [hs] at e10; cases e10
    rw [hs] at e10
    have hn : name s = .unit u (W.base u j + it.o) 0 0 := by injection e10
    have h3 := h2 s
    rw [hn] at h3
    simp only [Prog.evAt, hr, Option.bind_some, tileRec, List.getElem?_cons_zero, List.cons_append, List.nil_append, Option.map_some, Option.some.injEq] at h3
    obtain ⟨i1, b2, k1, k2, k3⟩ : ∃ i1 b2, X.H.ev s = .unit i1 b2 ∧ b2.fp = ((List.range b.box).filterMap (b.at (Job.rows ⟨S, u.1⟩) (y.coords u.2.1.val x.2.d))).map (gl ⟨S, u.1⟩ b) ∧ b2.op.mapR name = (.read .weak (.feed .src) v0 : Op Nat .unit).mapR (Name.unit u (W.base u j + it.o) 0) := by
      cases hev : X.H.ev s with
      | unit i1 b2 =>
        rw [hev] at h3
        simp only [Event.mapE] at h3
        injection h3 with _ h3
        injection h3 with h3 h4
        exact ⟨i1, b2, rfl, h3.symm, h4.symm⟩
      | _ => rw [hev] at h3; cases h3
    have rs : X.H.Reads s := by
      simp only [Exec.Reads, Exec.acc?, k1]
      obtain ⟨fp, op⟩ := b2
      dsimp only at k3
      cases op <;> first | rfl | (cases k3; done)
    have src : ∀ {i' : Nat} {l : Loc}, (X.H.fp s)[i']? = some l → ∃ g, ((List.range b.box).filterMap (b.at (Job.rows ⟨S, u.1⟩) (y.coords u.2.1.val x.2.d)))[i']? = some g ∧ l = hp ⟨S, u.1⟩ b g := by
      intro i' l h5
      rw [Exec.fp_unit k1, k2, List.map_map, List.getElem?_map] at h5
      obtain ⟨g, h6, rfl⟩ := Option.map_eq_some_iff.1 h5
      exact ⟨g, h6, byte_gl (k := ⟨S, u.1⟩) _ _ (X.setup u.1).mem⟩
    obtain ⟨n, hn⟩ := (X.ha.wf.rv_wf s rs).number fun w l hrf => by
      obtain ⟨i', h5⟩ := List.mem_iff_getElem?.1 (X.ha.wf.rf_wf _ _ _ hrf).2.2.2
      obtain ⟨g, -, rfl⟩ := src h5
      obtain ⟨n, h⟩ := input_num W hin hrf
      rw [h]; rfl
    intro i hi
    rw [Exec.fp_unit h, e11] at hi
    have h7 := pos hi
    have h8 := filter_at _ _ _ _ h7
    have h9 : (b.at (Job.rows ⟨S, u.1⟩) (y.coords u.2.1.val x.2.d) v).isSome := (List.mem_filter.1 (List.mem_of_getElem? h7)).2
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h9
    rw [hg] at h8 ⊢
    have h10 : (X.H.fp s)[i]? = some (hp ⟨S, u.1⟩ b g) := by
      rw [Exec.fp_unit k1, k2, List.map_map, List.getElem?_map, h8]
      exact congrArg some (byte_gl (k := ⟨S, u.1⟩) _ _ (X.setup u.1).mem)
    obtain ⟨w, hrf⟩ := X.ha.wf.rf_total s _ rs (List.mem_of_getElem? h10)
    have G := (input_byte W hin hrf).gets X.ha hrf ⟨n, hn⟩ (hp_bits X) i h10
    rw [show X.H.wv a = X.H.rv s by simp [Exec.wv, Exec.acc?, h, hs]]
    exact G
  · rcases hD with ⟨s, hs⟩ | hs <;> rw [hs] at e10 <;> cases e10
  · split at h5
    · cases h5
    rw [List.mem_singleton] at h5; subst h5
    have hs : b'.op = .write .weak 0 := hD.resolve_left fun ⟨s, hs⟩ => by rw [hs] at e10; cases e10
    intro i hi
    rw [Exec.fp_unit h, e11] at hi
    have h9 := (List.mem_filter.1 (List.mem_of_getElem? (pos hi))).2
    rw [show b.at (Job.rows ⟨S, u.1⟩) (y.coords u.2.1.val x.2.d) v = none by simpa using h9]
    simp [Exec.wv, Exec.acc?, h, hs, Val.part, bits]
end Ways
end Lachesis.MegaMhc
