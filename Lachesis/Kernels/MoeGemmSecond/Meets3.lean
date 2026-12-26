import Kernels.MoeGemmSecond.Meets2

/-! # The rules for Tensor Memory's loads and its allocation -/

namespace Lachesis.MoeGemmSecond
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

section
variable {n pc m cl : Nat} {b b' : Regs} {F F' : List Entry}

theorem pack_false (xs : List Nat) : tcPack false xs = xs := by cases xs <;> rfl

theorem Go.tcld (h : Setup k d) {ph q mm p r0 r1 r2 r3 A A' row col : Nat} {a : Src Reg} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .tcLd .s16x256b false [r0, r1, r2, r3] a 0 0)) (hm : mm = m) (e : p = pc)
    (ha : opd (win t) b a = some A) (hA : A = row * 2 ^ 16 + col) (hr : row < 128 ∧ row / 32 = t.2.val % 128 / 32 ∧ row % 32 ≤ 16 ∧ row % 16 = 0) (hcol : col + 8 ≤ 512) (e' : A' = A)
    (cont : ∀ v0 v1 v2 v3, Go k d t n (pc + 1) (m + 1) cl ((r3, v3) :: (r2, v2) :: (r1, v1) :: (r0, v0) :: b) F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .tcld p A'⟩ :: F) := by
  subst e e' hA
  have hcells := tcCells_eq (d := d) hr hcol
  have e0 : tmemAt (row * 2 ^ 16 + col) 0 0 = row * 2 ^ 16 + col := by unfold tmemAt; omega
  have hlen : (ldCells t.1 (ln t) (row * 2 ^ 16 + col)).length = 4 := by simp [ldCells]
  have key (s : State) (hs : At s p m cl b) (told : Told) (pick : Pick) :
      Instr.step (env k d t) s told pick (.tcLd .s16x256b false [r0, r1, r2, r3] a 0 0) = (meetStep (env k d t) s (.tcLd .s16x256b false [r0, r1, r2, r3] a 0 0) (row * 2 ^ 16 + col) false told pick []
        (some (([r0, r1, r2, r3].zip ((List.range 4).map fun j => (told.unit 0 j).loaded 4 (pick.num j))).foldl (fun t (d, n) => t.set d n) s)) (ArgOk (row * 2 ^ 16 + col) told.ins)).bind fun (r, z) =>
          some (⟨[.issue .tcLd] :: r.own, [((ldCells t.1 (ln t) (row * 2 ^ 16 + col)).zip ((List.range 4).map (told.unit 0))).map fun (l, v) => ⟨[l], .read .weak (.feed .tmem) v⟩]⟩, z) := by
    simp only [Instr.step, hs.kn.opd (h.text t) ha, Option.bind_eq_bind, Option.bind_some, List.length_cons, List.length_nil]
    rw [show (0 + 1 + 1 + 1 + 1) = 4 from rfl, hcells, Option.bind_some, hlen, e0, pack_false]
    rfl
  refine .act h hp hc hm (fun s hs => ?_) fun s r z hs ⟨told, pick, hr⟩ => ?_
  · obtain ⟨r, z, hr⟩ := meet_can (t := t) h (i := .tcLd .s16x256b false [r0, r1, r2, r3] a 0 0) (x := row * 2 ^ 16 + col) (ord := false) (told := .all) (pick := .all) (rest := []) hs (mk := .imm full) rfl rfl
    have := key s hs .all .all
    rw [hr, Option.bind_some] at this
    exact ⟨_, _, _, _, this⟩
  · rw [key s hs, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨r', z'⟩, hr', hr⟩ := hr
    cases hr
    have hvl : ((List.range 4).map (told.unit 0)).length = 4 := rfl
    rcases meet_split h hs (mk := .imm full) rfl rfl hr' with ⟨rfl, hbad⟩ | ⟨rest', rfl, hz⟩
    · have hb : ¬Fine t.1 (.tcld p (row * 2 ^ 16 + col)) told.ins := fun hf => ?_
      · refine ⟨.tcldBad rfl hb hvl, fun _ => rfl, fun ho => (hb fun q o hq => ?_).elim⟩
        obtain ⟨o', ho', h1, h2⟩ := ho [.meet (.meet t.1 (wp t) full m) ⟨p, row * 2 ^ 16 + col⟩ told.ins] (by simp) _ _ (.head _) q
        cases hq.symm.trans ho'; exact ⟨h1, h2⟩
      rw [Bool.and_eq_false_iff] at hbad
      rcases hbad with hbad | hbad
      · rw [MeetOk, all_of (fun q o hq => ?_)] at hbad
        · cases hbad
        · have hs' := (hf q o hq).1
          rw [hs.pc]; simpa using (Option.some.inj hs').symm
      · rw [ArgOk, all_of (fun q o hq => ?_)] at hbad
        · cases hbad
        · simpa using (hf q o hq).2 _ rfl
    · obtain ⟨rfl, rfl⟩ := hz _ rfl
      rw [List.append_nil]
      exact ⟨.tcld rfl hvl, fun hb => (hb.2 _ (.tail _ (.head _)) _ (.tail _ (.head _))).elim, fun _ => ⟨.tcld hvl, p + 1, cl, _, At.meet ((((hs.set r0 _).set r1 _).set r2 _).set r3 _), cont _ _ _ _⟩⟩

/-- A store of four words. -/
theorem Go.stv (h : Setup k d) {ph q mm o r0 r1 r2 r3 v0 v1 v2 v3 : Nat} {f : Nat → Nat} {a : Src Reg} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .st .weak (.sp .shared) 4 a [.reg r0, .reg r1, .reg r2, .reg r3])) (hm : mm = m) (ha : opd (win t) b a = some (adr t.1 o))
    (h0 : b.lookup r0 = some v0) (h1 : b.lookup r1 = some v1) (h2 : b.lookup r2 = some v2) (h3 : b.lookup r3 = some v3)
    (ho : o + 16 ≤ smBytes ∧ o % 16 = 0) (e : f (ln t) = o) (cont : Go k d t n (pc + 1) m cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .stv f⟩ :: F) := by
  subst e
  have hx (s : State) (hs : At s pc m cl b) : [Src.reg r0, .reg r1, .reg r2, .reg r3].mapM (s.val (env k d t)) = some [v0, v1, v2, v3] :=
    hs.kn.opds (h.text t) (by simp only [vals, opd, h0, h1, h2, h3])
  have he : (env k d t).elems (.sp .shared) 4 4 (adr t.1 (f (ln t))) = some ((List.range 4).map fun i => by_ t.1 (f (ln t) + 4 * i) 4) := by
    have h16 := h.own t (show f (ln t) < smBytes by omega) (al := 16) ho.2 (by decide)
    change ((guard (((env k d t).locate (.sp .shared) 16 (adr t.1 (f (ln t)))).isSome = true) : Option Unit).bind fun _ => (List.range 4).mapM fun i => (List.range 4).mapM fun j => (env k d t).locate (.sp .shared) 1 (adr t.1 (f (ln t)) + i * 4 + j)) = _
    rw [h16, show (guard ((some (sm t.1 (f (ln t)))).isSome = true) : Option Unit) = some () from rfl, Option.bind_some]
    refine mapM_all fun i hi => ?_
    rw [by_]
    refine mapM_all fun j hj => ?_
    rw [List.mem_range] at hi hj
    rw [adr_add, adr_add, Nat.mul_comm i 4]
    exact h.own t (by omega) (Nat.mod_one _) (Nat.mod_one _)
  refine .one h hp hc hm rfl (fun s hs => ?_) fun s r z hs hr => ?_
  · obtain ⟨r, z, hv⟩ := progress_st (hs.fetch (h.text t) hp hc) (hs.kn.opd (h.text t) ha) (by rw [show [Src.reg r0, .reg r1, .reg r2, .reg r3].length = 4 from rfl, he]; rfl) (hx s hs)
    obtain ⟨c, p, hr⟩ := took (hs.fetch (h.text t) hp hc) rfl hv
    exact ⟨c, p, r, z, hr⟩
  · obtain ⟨ls, ns, hf, hns, rfl, rfl⟩ := valid_stv (hs.fetch (h.text t) hp hc) (valid_of (hs.fetch (h.text t) hp hc) hr.choose_spec.choose_spec)
    rw [TState.num_of_val (hs.kn.opd (h.text t) ha), show [Src.reg r0, .reg r1, .reg r2, .reg r3].length = 4 from rfl, he] at hf
    cases hf
    cases (hx s hs).symm.trans hns
    refine ⟨?_, _, hs.next, cont⟩
    have := Did.stv (k := k) (d := d) (c := t.1) (w := wp t) (l := ln t) (m := m) (o := f) (vs := [v0 % 2 ^ (8 * 4), v1 % 2 ^ (8 * 4), v2 % 2 ^ (8 * 4), v3 % 2 ^ (8 * 4)]) rfl
    exact this

end
end Lachesis.MoeGemmSecond
