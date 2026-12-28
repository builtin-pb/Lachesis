import Kernels.MegaMhc.Copied

/-! # What is read of global memory is a number

A copy into global memory writes what it read of shared memory, so where every read of shared memory finds numbers (`FedAt`), it writes one, and every read of global memory finds numbers too. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

section
variable {S : Launches} {X : Run S} {W : Ways X} {w : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item}

/-- A copy to global memory writes a number, where shared memory is fed. -/
theorem Ways.Use.number {b0 : Buf} {o0 : Nat} {y : Box} (U : W.Use w u j x it (.save b0 o0 y) true) (hs : ∀ c o, X.H.FedAt (sm ⟨S, u.1⟩ c o)) {i0 : X.E} {b' : Access (sid S).Loc X.E .unit} {s : X.E}
    (h1 : X.H.ev w = .unit i0 b') (h2 : b'.op = .copy s) (h3 : X.H.ev i0 = .own u (u, W.base u j + it.o) 0 (.issue .bulkGroup)) : ∃ n, X.H.wv w = .num n := by
  obtain ⟨r, hr, ls, ld, v, rfl⟩ := U.record
  obtain ⟨name, hinj, hn⟩ := X.named
  obtain ⟨u', i', n, j', r', b1, h4, h5, h6, h7, h8⟩ := Prog.unit_name hn h1
  have h9 := hn i0
  rw [h3, h7] at h9
  simp only [Prog.evAt, Option.map_eq_some_iff] at h9
  obtain ⟨z, h9, h10⟩ := h9
  simp only [Event.mapE] at h10
  injection h10 with a1 a2 a3 a4
  subst a1; cases a2
  obtain rfl := Option.some.inj (hr.symm.trans h5)
  rcases n with _ | n <;> [skip; simp [storeRec] at h6]
  rcases j' with _ | _ | j' <;> [skip; skip; simp [storeRec] at h6]
  · simp only [storeRec, List.getElem?_cons_zero, Option.bind_some, Option.some.injEq] at h6
    have h11 := congrArg Access.op h8
    rw [← h6, h2] at h11
    cases h11
  simp only [storeRec, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some, Option.some.injEq] at h6
  have h11 := congrArg Access.op h8
  rw [← h6, h2] at h11
  simp only [Op.mapR] at h11
  injection h11 with h11
  have h12 := hn s
  rw [h11] at h12
  have hr' : (X.all u')[W.base u' j + it.o]? = some ⟨[[.issue .bulkGroup]], [[⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy 0⟩]]⟩ := hr
  simp only [Prog.evAt, hr', Option.bind_some, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h12
  obtain ⟨i1, a, es, ha, hfp⟩ : ∃ i1 a, X.H.ev s = .unit i1 a ∧ a.op = .read .weak (.feed .src) v ∧ a.fp = ls := by
    cases hev : X.H.ev s with
    | unit i1 a =>
      rw [hev] at h12
      simp only [Event.mapE] at h12
      injection h12 with h13 h14
      have h15 := congrArg Access.op h14
      refine ⟨i1, a, rfl, ?_, (congrArg Access.fp h14).symm⟩
      obtain ⟨fp, op⟩ := a
      cases op <;> simp_all [Op.mapR]
    | _ => rw [hev] at h12; simp [Event.mapE] at h12
  have hi1 : i1 = i0 := by
    rw [es] at h12
    simp only [Event.mapE] at h12
    injection h12 with h13 h14
    exact hinj (h13.symm.trans h7.symm)
  subst hi1
  have rs : X.H.Reads s := by simp [Exec.Reads, Exec.acc?, es, ha, Op.reads]
  have os : X.H.obj s = false := by simp [Exec.obj, Exec.acc?, es, ha, Op.obj]
  have is := rs.not_init
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have A := ((W.leg u' U.tag (m := it.o) (by omega) (W.paid u' _ hi.le (Run.here h3))).item it U.item le_rfl hi).at_ (W.coded u') ((W.tape u').next hr) U.bare
  have hv : X.H.wv w = X.H.rv s := by
    obtain ⟨fp, op⟩ := b'
    dsimp only at h2; subst h2
    simp [Exec.wv, Exec.acc?, h1]
  rw [hv]
  refine (X.ha.wf.rv_wf s rs).number fun f l hf => ?_
  obtain ⟨wf, -, lf, ls'⟩ := X.ha.wf.rf_wf f l s hf
  obtain ⟨l', hb, rfl⟩ : ∃ l' ∈ ls, (sid S).byte l' = l := by
    have : l ∈ X.H.fp s := ls'
    rw [Exec.fp_unit es, hfp] at this
    exact List.mem_map.1 this
  have hp := U.place
  obtain ⟨k, -, g, -, ⟨-, rfl⟩ | ⟨h, -⟩⟩ := place_hits (X.setup u'.1) (W.nums U.tag U.who) A (wr := false) (l := l') (.inr ⟨_, List.mem_singleton_self _, _, List.mem_cons_self, hb, rfl⟩) (p := .save b0 o0 y) (by unfold Item.place at hp; simpa [U.bare] using hp)
  · rw [show (sid S).byte (MegaMhc.sm ⟨S, u'.1⟩ u'.2.1.val _) = _ from byte_sm (k := ⟨S, u'.1⟩) _ _] at ls' lf hf
    rcases hs _ _ rs is os ls' wf lf with ⟨n, hn⟩ | hc | ⟨q, hq, hql, hwq, hne, hc⟩
    · rw [hn]; rfl
    · exact absurd hc (X.ha.not_cause_rf hf)
    · exact (X.ha.no_read_overwritten hf hq hql (by rintro rfl; exact X.ha.wf.co_irrefl _ hwq) hne hc hwq).elim
  · cases h

/-- **Global memory is fed where shared memory is.** -/
theorem Ways.fed_of_shared (W : Ways X) (hs : ∀ (κ : Fin S.launches.length) c o, X.H.FedAt (sm ⟨S, κ⟩ c o)) (y : Option Nat) (i o : Nat) : X.H.FedAt ((y, .heap i o) : Loc) :=
  W.global_fed (fun e κ o we ie le ⟨i1, a, s, h1, h2⟩ => by
    obtain ⟨u, j, x, it, p, wr, h3, U, H⟩ := W.heap ie (.inr we) le
    obtain rfl := U.writes.2 we
    cases p with
    | gl st n a' =>
      obtain ⟨g, hg, rfl, hgb, rfl⟩ := H.line_of
      obtain ⟨_, _, _, _, -, h4⟩ := U.word hg (hgb ▸ nofun)
      rw [h1] at h4; cases h4
    | save b0 o0 y =>
      obtain ⟨⟨i0, b', s, h4, h5, h6⟩, -⟩ := U.taken (.inr we) le
      exact U.number (hs u.1) h4 h5 h6
    | _ => rcases H with ⟨-, hp, -, -, -⟩ | ⟨-, -, hp, hw, -, -, -⟩ | ⟨-, hp, hw, -, -⟩ | ⟨-, hp, -, -, -⟩ <;> first | (cases hp; done) | (cases hw; done)) y i o
end
end Lachesis.MegaMhc
