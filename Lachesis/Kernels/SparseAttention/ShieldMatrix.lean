import Kernels.SparseAttention.ShieldAccess

/-! # Matrix operations and CTA barriers

Only Tensor Memory is written by the matrix operations, even if a
descriptor is wrong. The CTA barriers in the body never reuse the
CTA barrier of the prologue. -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}

/-- The thread's environment with shared and Tensor Memory alone. -/
def nearEnv (ev : Env Reg Loc) : Env Reg Loc := { ev with locate := fun w al n => match w with | .sp .tmem | .sp .shared => ev.locate w al n | _ => none, bar := fun _ => .alloc 0 1 }

theorem mma_clear (h : Setup k d) {kd : MmaKind} {rd ra rb ri en : Src Reg} {o : Nat} {aT : Option Nat} {ms : List (Src Reg)} {sc : Option ((Src Reg × Nat) × (Src Reg × Nat))} {told : Told} {pick : Pick}
    (hs : Instr.step (env k d t) s told pick (.mma kd rd o ra aT rb ri ms sc en) = some (r, z)) : Clear r := by
  -- no access is at a barrier
  have hF : Warp.Fp (Warp.Placed (nearEnv (env k d t)) (.mma kd rd o ra aT rb ri ms sc en)) (nearEnv (env k d t)) s (Instr.maskAt (nearEnv (env k d t)) s (.mma kd rd o ra aT rb ri ms sc en)) r := by
    refine Warp.instr_fp (told := told) (pick := pick) (s' := z) (show (nearEnv (env k d t)).pair = none from no_pair h) ?_
    rw [← hs]
    have e1 : (nearEnv (env k d t)).sides = some [.own] := by unfold Env.sides; rw [show (nearEnv (env k d t)).pair = none from no_pair h]
    simp only [Instr.step, e1, sides_eq h, Option.bind_eq_bind, Option.bind_some]
    rfl
  have bar : ∀ u ∈ r.unit, ∀ a ∈ u, ∀ l ∈ a.fp, ∀ c b, l ≠ .bar c b := fun u hu a ha l hl c b => by
    rcases hF.1 u hu a ha l hl with ⟨w, al, n, hl, -⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | hl | hl
    · simp only [nearEnv] at hl
      split at hl
      · exact (tmem_else hl).2 _ _
      · obtain ⟨c, p, rfl⟩ := shared_byte h (.inl rfl) hl; rw [sm_eq]; nofun
      · cases hl
    · nofun
    · change Loc.cround _ _ ≠ _; nofun
    · rw [show (nearEnv (env k d t)).alloc = (env k d t).alloc from rfl, alloc_eq h] at hl; cases hl; nofun
    · change some (Loc.wg _ _) = _ at hl; cases hl; nofun
  simp only [Instr.step, sides_eq h, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨x, -, ss, rfl, _, -, f, -, us, hus, rfl, -⟩ := hs
  refine ⟨fun st hst a ha => ?_, fun u hu a ha l hl => ⟨bar u hu a ha l hl, fun hw => ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hst; simp at ha
  · obtain ⟨j, -, hu⟩ := mapM_mem hus u hu
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hu
    obtain ⟨rs, -, c, hc, ds, hds, rfl⟩ := hu
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨⟨⟨fp, op⟩, j'⟩, -, rfl⟩ := List.mem_map.1 ha; cases hw
    · split at ha
      · cases ha
      · obtain rfl := List.mem_singleton.1 ha
        have hc := List.mem_singleton.1 (List.mem_of_getElem? hc)
        subst hc
        unfold Env.mmaCells at hds
        obtain ⟨_, -, hl⟩ := mapM_mem hds l hl
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
        obtain ⟨l', hl, e⟩ := hl
        cases e
        exact (tmem_else hl).mildU (wr := true) |>.2 rfl


theorem tcp_clear (h : Setup k d) {sh : CpShape} {d' sd : Src Reg} {o : Nat}
    {told : Told} {pick : Pick}
    (hs : Instr.step (env k d t) s told pick (.tcCp sh d' o sd) = some (r,z)) :
    Clear r := by
  simp only [Instr.step, sides_eq h, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨_, -, _, -, _, -, _, -, ss, rfl, us, hus, rfl, -⟩ := hs
  refine ⟨fun st hst b hb => ?_, fun u hu b hb l hl => ?_⟩
  · obtain rfl := List.mem_singleton.1 hst; simp at hb
  obtain ⟨⟨⟨c, _⟩, _⟩, hx, he⟩ := mapM_mem hus u hu
  have hc := List.fst_mem_of_mem_zipIdx hx
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map, Prod.mk.injEq] at hc
  obtain ⟨_, -, rfl, rfl⟩ := hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
  obtain ⟨ls, hls, sp, hsp, cs, hcs, rfl⟩ := he
  simp at hb; rcases hb with rfl | rfl
  · simp only [Option.map_eq_some_iff] at hls
    obtain ⟨lss, hlss, rfl⟩ := hls
    obtain ⟨row, hrow, hlr⟩ := List.mem_flatten.1 hl
    obtain ⟨⟨_, _⟩, -, hr⟩ := mapM_mem hlss row hrow
    simp only [Option.bind_eq_some_iff] at hr
    obtain ⟨⟨w, a⟩, hw, hr⟩ := hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    obtain ⟨_,_,hl⟩ := bytes_at hr _ hlr
    obtain ⟨_,_,rfl⟩ := shared_byte h (.inl rfl) hl
    exact ⟨fun _ _ => by rw [sm_eq]; nofun, by intro h; cases h⟩
  · obtain ⟨l', hl', he⟩ := mapM_mem hcs _ hl
    cases he
    obtain ⟨_, -, hj⟩ := mapM_mem hsp _ hl'
    exact (tmem_else hj).mildU

theorem meet_unit {ev : Env Reg Loc} {i : Instr Reg} {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {s' : Option State} (h : meetStep ev s i x ord told pick rest s' ok = some (r, z)) : r.unit = [] := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, -, _, -, _, -, rfl, -⟩ := h
  cases MeetOk s told.ins && ok <;> cases s' <;> rfl

theorem bar_id {b : Src Reg} {i : Nat} (hi : i < 16) (hb : s.val (env k d t) b = some i) : s.barId (env k d t) b = some ⟨i, hi⟩ := by
  have : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
  simp only [TState.barId, hb, Option.bind_eq_bind, Option.bind_some, this, hi, ↓reduceDIte]


theorem bar_clear {b n : Src Reg} {i : Nat} (h1 : i < 16) (h2 : i ≠ 0)
    (vb : s.val (env k d t) b = some i) {told : Told} {pick : Pick}
    (hs : Instr.step (env k d t) s told pick (.bar b n .sync) = some (r,z)) : Clear r := by
  have at_ {wr : Bool} : Mild (.bar t.1 ⟨i,h1⟩) wr := by
    constructor
    · intro _ _ e; rw [sm_eq] at e; cases e
    · intro _ e; exact h2 (congrArg Fin.val (Loc.bar.inj e).2)
  let P : Ev Loc → Prop := fun e => ∀ a, e = .acc a → ∀ l ∈ a.fp, Mild l a.op.writes
  have tail {w : Bool} {m : Nat × Option AluOp} {y c wt : Nat} {u v : Val} : ∀ e ∈ (barEvs ((env k d t).bar ⟨i, h1⟩) m y c wt w u v).flatten, P e := fun e he a ha l hl => by
    subst ha
    obtain ⟨st, hst, he⟩ := List.mem_flatten.1 he
    unfold barEvs at hst
    rcases List.mem_append.1 hst with hst | hst
    · obtain rfl := List.mem_singleton.1 hst; cases List.mem_singleton.1 he
      obtain rfl := List.mem_singleton.1 hl; exact at_
    · split at hst
      · obtain rfl := List.mem_singleton.1 hst; cases List.mem_singleton.1 he
        obtain rfl := List.mem_singleton.1 hl; exact at_
      · cases hst
  have sync {j : Instr Reg} {x : Nat} {o : Bool} : ∀ e ∈ (syncEvs (env k d t) s (j.maskAt (env k d t) s) x o told).flatten, P e := fun e he a ha l hl => by
    subst ha
    simp only [syncEvs, meetEv, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Ev.acc.injEq, false_or] at he
    rcases he with rfl | rfl <;> (rw [List.mem_singleton.1 hl]; exact (meet_else (k := k) (d := d) (t := t) _ _).mild)
  have fin {j : Instr Reg} {x : Nat} {o ok : Bool} {rest : List (List (Ev Loc))} {s' : Option State} (hs : meetStep (env k d t) s j x o told pick rest s' ok = some (r, z)) (hr : ∀ e ∈ rest.flatten, P e) : Clear r :=
    ⟨fun st hst a ha l hl => meetStep_own hs sync hr (fun _ e => by cases e) _ (List.mem_flatten.2 ⟨st, hst, ha⟩) a rfl l hl, by rw [meet_unit hs]; simp⟩
  simp only [Instr.step, bar_id h1 vb, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
  obtain ⟨_, rfl, _, -, _, -, hs⟩ := hs

  simp only [Option.pure_def, Option.some.injEq, exists_eq_left'] at hs
  exact fin hs tail

end Lachesis.SparseAttention.Shield
