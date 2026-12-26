import Kernels.MoeGemmSecond.Hear

/-! # Every event is an action's -/

namespace Lachesis.MoeGemmSecond
open Front
open Flow (State)

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
  (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j k' : Nat} {x x' : Entry} {r r' : Rec} {e e' : E}
include W

/-- **What an access of a thread's own is**: its action's, a read of a byte that stays, or an arrival at a meeting whose wait is not over. -/
theorem evo {b : Access Loc Empty .thread} (hev : H.ev e = .own t (t, i) k' (.acc b)) : (∃ (x : Entry) (r : Rec) (j : Nat), Seen k d runs P ts t i x r ∧ (r.own[k']?).bind (·[j]?) = some (Ev.acc b) ∧ Acc t.1 (wp t) (ln t) x.m x.act k' b) ∨
    ((∃ v, b.op = .read .weak .ret v) ∧ b.fp ≠ [] ∧ ∀ l ∈ b.fp, Fixed k l) ∨ ∃ x, Came k d runs P ts F' t i x ∧ x.act.site.isSome ∧ ∃ v, b = ⟨[.meet t.1 (wp t) full x.m], .rmw (if x.act.ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none v⟩ := by
  obtain ⟨r, j, hr, hj, h⟩ := W.own hev
  rcases h with h | rfl | ⟨rfl, x, F, h1, h2, h3, h4⟩
  · rcases W.on_path h with ⟨-, hq⟩ | ⟨x, hs⟩
    · right; left
      obtain ⟨-, h | ⟨y, h, hq⟩⟩ := hq
      · simp [h] at hj
      · rw [h] at hj; rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hj
        subst hj
        obtain ⟨fp, op⟩ := b
        unfold QuietEv at hq; split at hq
        · rename_i heq; cases heq; exact ⟨⟨_, rfl⟩, hq⟩
        · rename_i heq; cases heq
        · exact hq.elim
    · exact .inl ⟨x, r, j, hs, hj, hs.is.acc hj⟩
  · simp [Warp.fail_at] at hj
  · rcases h4 with h4 | ⟨_, _, h4⟩ | ⟨v, h4⟩ <;> cases h4
    exact .inr (.inr ⟨x, .inr ⟨rfl, F, h1⟩, h3, v, rfl⟩)

/-- Event `e` is number `j` of unit `u` of record `i`, entry `x`'s, issued by `i0`: access `b` of the plan, `b'` with its source named. -/
structure Work (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (t : Thread k) (i : Nat) (x : Entry) (r : Rec) (e i0 : E) (u j : Nat) (c : AsyncOp) (b : Access Loc Nat .unit) (b' : Access Loc E .unit) : Prop where
  ev : H.ev e = .unit i0 b'
  issue : H.ev i0 = .own t (t, i) 0 (.issue c)
  seen : Seen k d runs P ts t i x r
  own : (r.own[0]?).bind (·[u]?) = some (.issue c)
  at_ : (r.unit[u]?).bind (·[j]?) = some b
  acc : UAcc k d t.1 (ln t) x.act u j b
  fp : b'.fp = b.fp
  read : ∀ s q v, b.op = .read s q v → b'.op = .read s q v
  write : ∀ s n, b.op = .write s n → b'.op = .write s n
  rmw : ∀ s q w v, b.op = .rmw s q w v → b'.op = .rmw s q w v
  copy : ∀ q, b.op = .copy q → ∃ e', b'.op = .copy e' ∧ ∃ b1 b1', (r.unit[u]?).bind (·[q]?) = some b1 ∧ H.ev e' = .unit i0 b1' ∧ b1'.fp = b1.fp ∧ ∀ s o v, b1.op = .read s o v → b1'.op = .read s o v

/-- **What an asynchronous access is**: a planned action's, or a read of cells by a load whose meeting is not over. -/
theorem evu {i0 : E} {b' : Access Loc E .unit} (hev : H.ev e = .unit i0 b') : (∃ t i x r u j c b, Work k d runs P ts H t i x r e i0 u j c b b') ∨ ∃ (t : Thread k) (r q : Nat) (v : Val), b'.fp = [.cell t.1 r q] ∧ b'.op = .read .weak (.feed .tmem) v ∧ ∃ rc, (runs t)[(P t).length]? = some rc := by
  obtain ⟨t, n, u, j, c, r, b, h1, h2, h3, h4, ⟨name, h5, h6, h6', inj, hn⟩, h7⟩ := W.unit hev
  obtain ⟨fp', op'⟩ := b'
  obtain ⟨fp, op⟩ := b
  obtain ⟨hfp, hop⟩ : fp' = fp ∧ op'.mapR name = op.mapR (.unit t n u) := by simpa using h5
  subst hfp
  rcases h7 with h7 | ⟨⟨hn9, x, F, h8, hx, hs, -⟩, rfl⟩
  · rcases W.on_path h7 with ⟨-, hq⟩ | ⟨x, hs⟩
    · rw [hq.1] at h4; simp at h4
    · refine .inl ⟨t, n, x, r, u, j, c, ⟨fp', op⟩, hev, h1, hs, h3, h4, hs.is.uacc h4, rfl, ?_, ?_, ?_, ?_⟩
      · rintro s q v rfl; cases op' <;> simp [Op.mapR] at hop ⊢; exact hop
      · rintro s n rfl; cases op' <;> simp [Op.mapR] at hop ⊢; exact hop
      · rintro s q w v rfl; cases op' <;> simp [Op.mapR] at hop ⊢; exact hop
      · rintro q rfl
        cases op' <;> simp [Op.mapR] at hop
        rename_i e'
        have h9 := hn e'
        rw [hop] at h9
        simp only [Prog.evAt, h2, Option.bind_some] at h9
        cases hq : (r.unit[u]?).bind (·[q]?) with
        | none => rw [hq] at h9; cases h9
        | some b1 =>
          rw [hq] at h9
          simp only [Option.map_some, Option.some.injEq] at h9
          cases hg : H.ev e' with
          | init => rw [hg] at h9; cases h9
          | own => rw [hg] at h9; cases h9
          | unit i1 b1' =>
            rw [hg] at h9
            simp only [Event.mapE, Event.unit.injEq] at h9
            obtain rfl : i1 = i0 := inj (by rw [h6']; exact h9.1.symm)
            refine ⟨e', rfl, b1, b1', rfl, hg, (congrArg Access.fp h9.2).symm, fun s o v h => ?_⟩
            have h10 := congrArg Access.op h9.2
            simp only [h] at h10
            cases h11 : b1'.op <;> rw [h11] at h10 <;> simp [Op.mapR] at h10 ⊢
            exact ⟨h10.1.symm, h10.2.1.symm, h10.2.2.symm⟩
  · right
    cases hx with
    | plain h => rw [h] at hs; cases hs
    | bad => simp at h4
    | met => simp at h4
    | tcldBad e hb hv | tcld e hv =>
      rcases u with _ | u
      · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at h4
        obtain ⟨⟨q, v⟩, hz, he⟩ := h4
        cases he
        have hq := (List.of_mem_zip (List.mem_of_getElem? hz)).1
        unfold ldCells at hq
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq
        refine ⟨t, _, _, v, rfl, ?_, _, hn9 ▸ h2⟩
        cases op' <;> simp [Op.mapR] at hop ⊢; exact hop
      · simp at h4
end Play
end Lachesis.MoeGemmSecond
