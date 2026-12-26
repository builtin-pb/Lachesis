import Kernels.MegaMoeEightGpus.UseF
import Kernels.MegaMoeEightGpus.Once
import Kernels.MegaMoeEightGpus.Hits

/-! # The output is stored once, and read by nobody -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem out_once : (outLs.all fun p => onceOk 5835 [p] [(p + 1, 6483), (5835, 5836), (6486, 6487)]) = true := by decide +kernel
/-- The line that makes element `q` of store `n`. -/
def wordL (n q : Nat) : Nat := outLs.getD n 0 - (if n = 0 then 6 else 5) + q
/-- A store of the last part: four registers, each two numbers narrowed. -/
theorem out_lines : ((List.range 14).all fun n => match line (outLs.getD n 0) with
  | (none, .st .weak (.sp .global) 4 a [x0, x1, x2, x3]) => decide (gtaps (line (outLs.getD n 0)).2 = [(a, 16)]) && [x0, x1, x2, x3].zipIdx.all fun (x, q) => match rd (bankAt (outLs.getD n 0)) x with | some t => sameT (strip t) (.var (ans (wordL n q) 0)) | none => false
  | _ => false) = true := by decide +kernel

/-- Four bytes of the output, as the launch names them. -/
def outQ (k : Job) (o : Nat) : List Loc := (List.range 4).map fun b => k.own (.heap 8 (o + b))
theorem out_loc (h : Setup k C) {B : Alloc} (hB : k.ℓ.allocs[8]? = some B) {al o : Nat} (h1 : o + al ≤ B.size) (h2 : (B.base + o) % al = 0) (h3 : 0 < al) : k.ℓ.allocLoc al (B.base + o) = some (.heap 8 o) := by
  obtain ⟨-, -, -, -, -, -, -, -, hdis, -⟩ := h.admits
  rw [allocLoc_eq k.ℓ hB (by omega) (by omega) h2 h3 fun b A hA hne => hdis b 8 A B hA hB hne]; congr 2; omega
theorem out_elems (W : World k C) {t : Thread k} {o : Nat} (h16 : o % 16 = 0) (ho : o + 16 ≤ 14336 * k.rows) : (env k t).elems (.sp .global) 4 4 (Arr.output.addr k.g + o) = some ((List.range 4).map fun q => outQ k (o + 4 * q)) := by
  obtain ⟨B, hB, ha, hs, -⟩ := out_alloc W
  have h1 := (out_room W).2.2.1
  rw [ha] at h1 ⊢
  simp only [Env.elems, W.set.global, out_loc W.set hB (al := 4 * 4) (o := o) (by omega) (by omega) (by decide), Option.map_some, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_all fun q hq => mapM_all fun b hb => ?_
  rw [List.mem_range] at hq hb
  rw [show B.base + o + q * 4 + b = B.base + (o + 4 * q + b) by omega, out_loc W.set hB (by omega) (Nat.mod_one _) Nat.one_pos]; rfl

namespace World
/-- Where in the output store `n` of a lane's half row begins. -/
def outO (W : World k C) (t : Thread k) (i n : Nat) : Nat := 7168 * W.ρ t i 164000 + 16 * ln t + 512 * n
theorem outO_ok {t : Thread k} {i n : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hn : outLs[n]? = some (W.pc t i)) : outO W t i n % 16 = 0 ∧ outO W t i n + 16 ≤ 14336 * k.rows := by
  obtain ⟨-, -, h3, -⟩ := half_is hi.le hp ((by decide : ∀ p ∈ outLs, 5835 < p ∧ p < 6483) _ (List.mem_of_getElem? hn))
  have h4 := ln_lt t
  have h5 : n < 14 := (List.getElem?_eq_some_iff.1 hn).1
  unfold outO; omega

/-- **What a store of the last part records**: the four numbers that the lines before it made, in order. -/
theorem store_rec {t : Thread k} {i n : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hn : outLs[n]? = some (W.pc t i)) (hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    (W.runs t)[i] = ⟨[(List.range 4).map fun q => .acc ⟨outQ k (outO W t i n + 4 * q), .write .weak (W.ρ t i (ans (wordL n q) 0) % 2 ^ 32)⟩], []⟩ := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hn8 : n < 14 := (List.getElem?_eq_some_iff.1 hn).1
  have h := List.all_eq_true.1 out_lines n (List.mem_range.2 hn8)
  rw [show outLs.getD n 0 = W.pc t i by rw [List.getD_eq_getElem?_getD, hn]; rfl] at h
  split at h
  swap; · cases h
  rename_i a x0 x1 x2 x3 heq
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hg, h⟩ := h
  have hx : ∀ x q, (x, q) ∈ [x0, x1, x2, x3].zipIdx → (W.st t i).val (env k t) x = some (W.ρ t i (ans (wordL n q) 0)) := fun x q hx => by
    have := List.all_eq_true.1 h _ hx
    dsimp only at this
    split at this
    · rename_i tm htm
      have hval := rd_ok N.win N.lt32 N.on.2 (a := x) htm
      rwa [← strip_eval, sameT_eq this] at hval
    · cases this
  obtain ⟨hadr, -⟩ := out_val hi hp hn (x := (a, 16)) (by rw [hg]; exact .head _)
  obtain ⟨told, pick, hst⟩ := N.step_of (show line (W.st t i).pc = _ from heq) hv
  obtain ⟨o1, o2⟩ := outO_ok hi hp hn
  have e0 := hx x0 0 (by simp [List.zipIdx]); have e1 := hx x1 1 (by simp [List.zipIdx]); have e2 := hx x2 2 (by simp [List.zipIdx]); have e3 := hx x3 3 (by simp [List.zipIdx])
  have he : (env k t).elems (.sp .global) 4 4 (Arr.output.addr k.g + 7168 * W.ρ t i 164000 + 16 * ln t + 512 * n) = some ((List.range 4).map fun q => outQ k (outO W t i n + 4 * q)) := by
    rw [show Arr.output.addr k.g + 7168 * W.ρ t i 164000 + 16 * ln t + 512 * n = Arr.output.addr k.g + outO W t i n by unfold outO; omega]; exact out_elems W o1 o2
  simp only [Instr.step, hadr, Option.bind_eq_bind, Option.bind_some, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, he, List.mapM_cons, List.mapM_nil, e0, e1, e2, e3, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
  rw [← hst.1]
  simp [List.range_succ]

/-- At one place in a record is one event. -/
theorem own_same {e e' : W.E} {t : Thread k} {i j q : Nat} {x : Ev Loc} (h : W.H.ev e = .own t (t, i) j x) (h' : W.H.ev e' = .own t (t, i) j x) (hq : ∀ m, ownAt W.X.all t i j m = some x → m = q) : e = e' := by
  obtain ⟨name, h1, h2⟩ := W.named
  obtain ⟨n, m, e1, e2, e3⟩ := Prog.own_name h2 h
  obtain ⟨n', m', e1', e2', e3'⟩ := Prog.own_name h2 h'
  cases e1; cases e1'
  exact h1 (by rw [e2, e2', hq _ e3, hq _ e3'])

/-- **Event `e` is element `q` of store `n`** of a lane's half row, at record `i`. -/
structure Stores (W : World k C) (e : W.E) (t : Thread k) (i n q : Nat) : Prop where
  lt : i < (W.runs t).length
  past : W.Past t i
  line : outLs[n]? = some (W.pc t i)
  el : q < 4
  valid : Valid (env k t) (W.st t i) ((W.runs t)[i]'lt) (W.st t (i + 1))
  ev : W.H.ev e = .own t (t, i) 0 (.acc ⟨outQ k (outO W t i n + 4 * q), .write .weak (W.ρ t i (ans (wordL n q) 0) % 2 ^ 32)⟩)

theorem outQ_inj {o o' : Nat} (h : outQ k o = outQ k o') : o = o' := by
  have := congrArg (·[0]?) h
  simpa [outQ] using this
theorem mem_eight (h : Setup k C) : k.g.memory 8 = MegaMoeEightGpus.own (kernel k.j k.r) 0 := by rw [h.host.memories 8 (by decide)]; rfl

/-- **Who touches the output.** -/
theorem out_use (F : Tails W) (T : ∀ (t : Thread k) i, i < (W.runs t).length → W.Past t i → Told' W t i) {e : W.E} (hm : W.Mine e) (hmo : W.H.IsMemOp e) {x : Nat} (hl : W.H.In e (tenOf k .output x)) : ∃ t i n q, Stores W e t i n q ∧ ∃ b < 4, x = outO W t i n + 4 * q + b := by
  obtain ⟨t, i, j, a, L, hc⟩ := out_only F T hm hmo hl
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hc
  obtain ⟨rc, hr, hv, -⟩ := L.has
  have hi := L.lt
  obtain rfl : (W.runs t)[i] = rc := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hr)
  have hrec := store_rec hi L.past hn hv
  obtain ⟨i', q, rc', h1, h2, h3⟩ := own_pos L.ev
  cases h1
  rw [hr] at h2; cases h2
  rw [hrec] at h3
  obtain rfl : j = 0 := by
    rcases j with _ | j
    · rfl
    · simp at h3
  simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map] at h3
  obtain ⟨q', h4, h5⟩ := Option.map_eq_some_iff.1 h3
  obtain ⟨hq, rfl⟩ : q < 4 ∧ q = q' := by
    obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.1 h4
    rw [List.getElem_range] at g2; exact ⟨by simpa using g1, g2⟩
  have hev := L.ev
  rw [← h5] at hev
  refine ⟨t, i, n, q, ⟨hi, L.past, hn, hq, hv, hev⟩, ?_⟩
  have hf := fp_own hev
  unfold Exec.In at hl
  rw [hf] at hl
  obtain ⟨l, h6, h7⟩ := List.mem_map.1 hl
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h6
  rw [k.byte_heap] at h7
  exact ⟨b, List.mem_range.1 hb, by injection h7 with _ h7; injection h7 with _ h7; exact h7.symm⟩

theorem out_nums {r l n q b r' l' n' q' b' : Nat} (h : 7168 * r + 16 * l + 512 * n + 4 * q + b = 7168 * r' + 16 * l' + 512 * n' + 4 * q' + b') (h1 : l < 32) (h2 : n < 14) (h3 : q < 4) (h4 : b < 4) (h1' : l' < 32) (h2' : n' < 14) (h3' : q' < 4) (h4' : b' < 4) : r = r' ∧ l = l' ∧ n = n' ∧ q = q' ∧ b = b' := by omega

private theorem thr_same {t u : Thread k} (h1 : t.1.val = u.1.val) (h2 : wp t = wp u) (h3 : ln t = ln u) : t = u := by
  have : t.2.val = u.2.val := by unfold wp at h2; unfold ln at h3; omega
  exact Prod.ext (Fin.ext h1) (Fin.ext this)
/-- **Two stores at one place of the output are one.** -/
theorem out_same {t t' : Thread k} {i i' n q n' q' b b' : Nat} (h1 : i < (W.runs t).length) (h2 : W.Past t i) (h3 : outLs[n]? = some (W.pc t i)) (h1' : i' < (W.runs t').length) (h2' : W.Past t' i') (h3' : outLs[n']? = some (W.pc t' i')) (hq : q < 4) (hq' : q' < 4) (hb : b < 4) (hb' : b' < 4)
    (h : outO W t i n + 4 * q + b = outO W t' i' n' + 4 * q' + b') : t = t' ∧ i = i' ∧ n = n' ∧ q = q' ∧ b = b' := by
  obtain ⟨e1, e2, rfl, rfl, rfl⟩ := out_nums h (ln_lt t) (List.getElem?_eq_some_iff.1 h3).1 hq hb (ln_lt t') (List.getElem?_eq_some_iff.1 h3').1 hq' hb'
  have hpc : W.pc t i = W.pc t' i' := Option.some.inj (h3.symm.trans h3')
  have hr := (by decide : ∀ p ∈ outLs, 5835 < p ∧ p < 6483) _ (List.mem_of_getElem? h3)
  obtain ⟨g1, g2, -⟩ := half_is h1.le h2 hr
  obtain ⟨g1', g2', -⟩ := half_is h1'.le h2' (by omega)
  have c1 := W.set.cta t; have c2 := W.set.cta t'; have c3 := W.wp_lt t; have c4 := W.wp_lt t'
  obtain rfl : t = t' := thr_same (by omega) (by omega) e2
  obtain rfl : i = i' := (W.way t).once_eq (List.all_eq_true.1 out_once _ (List.mem_of_getElem? h3)) h1 h1' (List.mem_singleton_self _) (List.mem_singleton.2 hpc.symm) (by omega)
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A store's element has one place in its record. -/
theorem store_place {e : W.E} {t : Thread k} {i n q : Nat} (S : Stores W e t i n q) {m : Nat} (hm : ownAt W.X.all t i 0 m = some (.acc ⟨outQ k (outO W t i n + 4 * q), .write .weak (W.ρ t i (ans (wordL n q) 0) % 2 ^ 32)⟩)) : m = q := by
  have h5 := (own_of (List.getElem?_eq_getElem S.lt)).1 hm
  rw [store_rec S.lt S.past S.line S.valid] at h5
  simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map] at h5
  obtain ⟨m', h6, h7⟩ := Option.map_eq_some_iff.1 h5
  obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.1 h6
  rw [List.getElem_range] at g2
  subst g2
  simp only [Ev.acc.injEq, Access.mk.injEq] at h7
  have := outQ_inj h7.1; omega

/-- **The output's bytes**: each is stored once, and by nobody read. -/
theorem neat_output (F : Tails W) (T : ∀ (t : Thread k) i, i < (W.runs t).length → W.Past t i → Told' W t i) (x : Nat) : Neat W (tenOf k .output x) := by
  refine ⟨fun {e} hm hmo hl => ?_, fun {a b} hm hm' hne hw hmo hl hl' _ => (hne ?_).elim⟩
  · obtain ⟨t, i, n, q, S, -⟩ := out_use F T hm hmo hl
    have h := S.ev
    refine ⟨by simp [Exec.obj, Exec.acc?, h, Op.mapR, Op.obj], fun op ho _ => ?_, fun _ _ => ⟨_, by simp [Exec.wv, Exec.acc?, h, Op.mapR]; rfl⟩⟩
    simp only [Exec.acc?, h, Option.mem_def, Option.some.injEq] at ho
    subst ho; rfl
  · obtain ⟨t, i, n, q, S, b1, h7, h8⟩ := out_use F T hm (.inr hw) hl
    obtain ⟨t', i', n', q', S', b1', h7', h8'⟩ := out_use F T hm' hmo hl'
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := out_same S.lt S.past S.line S'.lt S'.past S'.line S.el S'.el h7 h7' (h8.symm.trans h8')
    exact own_same S.ev S'.ev (q := q) fun m hm => store_place S hm
end World
end Lachesis.MegaMoeEightGpus
