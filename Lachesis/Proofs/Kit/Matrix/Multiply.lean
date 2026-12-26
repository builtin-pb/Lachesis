import Proofs.Kit.Step

/-!
# Existence and access positions of a single-CTA multiply

Every measured path gives legal output words on every choice of inputs, with or without accumulation. A multiply writing at least one cell issues exactly one unit, with its reads indexed as in `Env.mmaReads` and one write at the next position.
-/

namespace Lachesis

variable {R L : Type} [DecidableEq R] {env : Env R L} {s s' : TState R} {r : StepOut L}
  {k : MmaKind} {d a b i en : Src R} {o : Nat} {aT : Option Nat} {ms : List (Src R)} {sc : Option ((Src R × Nat) × (Src R × Nat))}
  {x : Mma} {rd : List (List L × AsyncOperand)} {ds : List L}

theorem mma_progress (hp : env.pair = none) (hx : env.mmaOf s k d o a aT b i ms sc en = some x)
    (hok : x.ok = true) (har : (x.arith env.arch).isSome)
    (hrd : env.mmaReads x = some rd) (hds : env.mmaCells x = some ds)
    (told : Told) (pick : Pick) : ∃ r, Instr.step env s told pick (.mma k d o a aT b i ms sc en) = some (r,s.adv) := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp har
  exact ⟨_, mmaStep_some hp hx hok hf hrd hds told pick⟩

/-- The observable positions of the reads and write of a multiply with a nonempty destination. -/
def Mma.Record (x : Mma) (rd : List (List L × AsyncOperand)) (ds : List L) (r : StepOut L) : Prop :=
  r.own = [[.issue (.mma x.d (x.m,x.n))]] ∧
  ∃ u : List (Access L Nat .unit), r.unit = [u] ∧ u.length = rd.length+1 ∧
    (∀ (j : Nat) (fp : List L) (op : AsyncOperand), rd[j]? = some (fp,op) → ∃ v : Val, u[j]? = some ⟨fp,.read .weak (.feed op) v⟩) ∧
    ∃ w : Nat, u[rd.length]? = some ⟨ds,.write .weak w⟩

theorem mma_record {told : Told} {pick : Pick} (hp : env.pair = none)
    (hx : env.mmaOf s k d o a aT b i ms sc en = some x)
    (hrd : env.mmaReads x = some rd) (hds : env.mmaCells x = some ds) (hne : ds ≠ [])
    (hs : Instr.step env s told pick (.mma k d o a aT b i ms sc en) = some (r,s')) :
    s' = s.adv ∧ x.Record rd ds r := by
  obtain ⟨-, f, -, _, hr, _, hd, rfl, rfl⟩ := mmaStep_cases hp hx hs
  rw [hrd] at hr
  rw [hds] at hd
  cases hr; cases hd
  have hs : ds.isEmpty = false := by cases ds <;> simp_all only [ne_eq, not_true_eq_false, List.isEmpty_cons]
  rw [hs, ite_eq_right (by decide : ¬ false = true)]
  refine ⟨rfl, rfl, _, rfl, by simp, fun j fp op hj => ?_, ?w, ?_⟩
  · have hj' : j < rd.length := (List.getElem?_eq_some_iff.mp hj).choose
    rw [List.getElem?_append_left (by simpa using hj'), List.getElem?_map, List.getElem?_zipIdx, hj]
    exact ⟨_, rfl⟩
  rotate_left
  · rw [List.getElem?_append_right (by simp)]
    simp only [List.length_map, List.length_zipIdx, Nat.sub_self, List.getElem?_cons_zero]
    rfl

theorem Mma.Record.at_unit {u : List (Access L Nat .unit)} {j : Nat} {z : Access L Nat .unit}
    (h : x.Record rd ds r) {q : Nat} (hu : r.unit[q]? = some u) (hz : u[j]? = some z) :
    q = 0 ∧ ((∃ fp op v, rd[j]? = some (fp,op) ∧ z = ⟨fp, .read .weak (.feed op) v⟩) ∨
      (j = rd.length ∧ ∃ w, z = ⟨ds,.write .weak w⟩)) := by
  obtain ⟨_, u', hr, hlen, hread, w, hw⟩ := h
  rw [hr] at hu
  cases q with
  | succ q => simp at hu
  | zero =>
    have he : u' = u := Option.some.inj hu
    subst u'
    refine ⟨rfl, ?_⟩
    by_cases hj : j < rd.length
    · obtain ⟨fp,op⟩ := rd[j]
      have hfp := List.getElem?_eq_getElem hj
      obtain ⟨v, e⟩ := hread _ _ _ hfp
      exact .inl ⟨_,_,v,hfp, Option.some.inj (hz.symm.trans e)⟩
    · have : j < u.length := (List.getElem?_eq_some_iff.mp hz).choose
      have hj' : j = rd.length := by omega
      subst j
      exact .inr ⟨rfl, w, Option.some.inj (hz.symm.trans hw)⟩

end Lachesis
