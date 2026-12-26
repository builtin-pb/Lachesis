import Kernels.MegaMoeEightGpus.Ctl

/-! # What a line records, kind by kind -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec

variable {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec}

namespace Nx
variable (N : Nx e ρ s r s')
include N

theorem step_of {i : Instr Nat} (hl : line s.pc = (none, i)) (hv : Valid e s r s') : Took e s i r s' := Flow.took (by rw [N.fetch, hl]) rfl hv

theorem rec_wait {o : Rd} {sc : Scope} {x p0 : Nat} {a q : Src Nat} {ph : Phase} {body : LoopBody Nat} {pos : Bool} {hint : Option (Src Nat)} (hl : line s.pc = (none, .waitLoop o sc x a ph q body p0 pos hint)) (hv : Valid e s r s') :
    ∃ v l vq u0 u1, s.val e a = some v ∧ e.mbar (.sp .shared) v = some l ∧ s.val e q = some vq ∧ r = ⟨[[.acc ⟨l, .read (.strong .relaxed sc) (.test (.parity (ph.odd vq))) u0⟩], [.acc ⟨l, .read (.strong o sc) (.wait (.parity (ph.odd vq))) u1⟩]], []⟩ := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨v, h1, l, h2, _, -, _, -, _, -, vq, h3, rfl, -⟩ := h
  exact ⟨v, l, vq, _, _, h1, h2, h3, rfl⟩

theorem rec_arrive {sem : Strength (Rd × Wr)} {sp : Win} {x : Nat} {a n tx : Src Nat} (hl : line s.pc = (none, .arrive sem sp x a n tx)) (hv : Valid e s r s') :
    ∃ v l vn c vt u, s.val e a = some v ∧ e.mbar sp v = some l ∧ s.val e n = some vn ∧ mbCount (vn % 2 ^ 32) = some c ∧ s.val e tx = some vt ∧ r = ⟨[[.acc ⟨l, .rmw sem (.mb c.1 ((vt % 2 ^ 32 : Nat) : Int)) (some .ret) u⟩]], []⟩ := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨v, h1, l, h2, vn, h3, c, h4, vt, h5, rfl, -⟩ := h
  exact ⟨v, l, vn, c, vt, _, h1, h2, h3, h4, h5, rfl⟩

theorem rec_async {n : Nat} {a mb : Src Nat} {xs : List (Src Nat)} (hl : line s.pc = (none, .stAsync n a xs mb)) (hv : Valid e s r s') :
    ∃ v q ls ys lm u, s.val e a = some v ∧ s.val e mb = some q ∧ e.elems .cluster n xs.length v = some ls ∧ xs.mapM (s.val e) = some ys ∧ e.mbar .cluster q = some lm ∧
      r = ⟨[[.issue .elem]], [(ls.zip ys).map (fun (l, y) => ⟨l, .write .weak (y % 2 ^ (8 * n))⟩) ++ [Access.signal lm (.mb 0 (-((n * xs.length : Nat) : Int))) u]]⟩ := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨v, h1, q, h2, _, -, ls, h3, ys, h4, lm, h5, rfl, -⟩ := h
  exact ⟨v, q, ls, ys, lm, _, h1, h2, h3, h4, h5, rfl⟩

theorem rec_init {a n : Src Nat} (hl : line s.pc = (none, .mbInit a n)) (hv : Valid e s r s') :
    ∃ v l vn c, s.val e a = some v ∧ e.mbar (.sp .shared) v = some l ∧ s.val e n = some vn ∧ mbCount (vn % 2 ^ 32) = some c ∧ r = ⟨[[.acc ⟨l, .fresh c⟩]], []⟩ := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨v, h1, l, h2, vn, h3, c, h4, rfl, -⟩ := h
  exact ⟨v, l, vn, c, h1, h2, h3, h4, rfl⟩

theorem rec_ld {sem : Strength Rd} {sp : Win} {n : Nat} {ds : List Nat} {a : Src Nat} (hl : line s.pc = (none, .ld sem sp n ds a)) (hv : Valid e s r s') :
    ∃ v ls, ∃ (u : Nat → Val) (pk : Nat → Nat), s.val e a = some v ∧ e.elems sp n ds.length v = some ls ∧ r = ⟨[ls.zipIdx.map fun (l, j) => .acc ⟨l, .read sem .ret (u j)⟩], []⟩ ∧ s' = (ds.zipIdx.foldl (fun t (d, j) => t.set d ((u j).loaded n (pk j))) s).adv := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨v, h1, l, h2, rfl, h3⟩ := h
  exact ⟨v, l, told.own, pick.num, h1, h2, rfl, h3.symm⟩

theorem rec_bar {b n : Src Nat} (hl : line s.pc = (none, .bar b n .sync)) (hv : Valid e s r s') (hf : r.fails = false) :
    ∃ id vn c told, s.barId e b = some id ∧ s.val e n = some vn ∧ e.barCount (vn % 2 ^ 32) true = some c ∧
      r = ⟨syncEvs e s full id.val false told ++ [[.acc ⟨[e.bar id], .rmw (.strong (.relaxed, .release) .cta) (.bar (vn % 2 ^ 32, none) 0 c (weight e)) none (told.own 2)⟩], [.acc ⟨[e.bar id], .read (.strong .acquire .cta) (.wait (.past (told.own 2).phase)) (told.own 3)⟩]], []⟩ := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  have hsy : ((BarForm.sync : BarForm Nat) != BarForm.arrive) = true := by decide
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.bind_some, hsy] at h
  obtain ⟨id, h1, vn, h2, c, h3, h⟩ := h
  refine ⟨id, vn, c, told, h1, h2, h3, ?_⟩
  obtain ⟨-, h1, -⟩ := meetStep_read h
  rw [N.whole hl rfl] at h1
  dsimp only at h1
  cases hk : (MeetOk s told.ins && ArgOk id.val told.ins) with
  | true => simp only [hk, ↓reduceIte, Option.isSome_some] at h1; rw [← h1]; rfl
  | false => simp only [hk, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at h1; rw [← h1, StepOut.fail_fails] at hf; cases hf
end Nx
end Lachesis.MegaMoeEightGpus
