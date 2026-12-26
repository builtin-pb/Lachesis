import Kernels.MegaMoe.Hpsp
import Kernels.MegaMoe.RowsV
import Kernels.MegaMoe.Scan2
import Kernels.MegaMoe.Own7

/-! # Who writes the head of the device's buffer

Below the pool of rows, at 192,314,112, only the listed lines write, at their own operands: copies out of shared memory go to the pool and behind it, whatever a thread was told. All that is written there is a number. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

def poolG : List (Nat × Iv) := [(105125, ⟨0, 0, 21119, 1, 0⟩), (110241, ⟨0, 0, 21119, 1, 0⟩)]
theorem pool_edges : predT 395 = [394, 851] ∧ predT 678 = [656, 677] ∧ (105125, some (Term.lit 0)) ∈ edge 394 395 ∧ (105125, some (Term.var 110241)) ∈ edge 851 395 ∧ (110241, some (Term.var 105125)) ∈ edge 656 678 ∧
    ((edge 677 678).any fun x => Nat.beq x.1 110241 && match x.2 with | some (.binary (.min 32 false) t (.lit 21119)) => t.avoids (ans 677 0) (ans 677 8) | _ => false) = true := by decide +kernel
/-- The copies out of shared memory: rows to the pool, or tiles through the one map of the numbers between the layers. -/
def outOk (p : Nat) : Bool := match line p with
  | (g, .cpBulk (.sp .global) sw dst src sz mb _ _) => decide (sw = .sp .shared) && mb.isNone && (match sz with
    | .bytes n => rowL.any fun x => Nat.beq x.1 p && Nat.ble x.2.2.1 1 && copyLine p x.2.1 && (rngAt poolG x.2.1 [] x.2.2.2).any (·.le ⟨1, 192314112, 371309824, 16, 0⟩) && Nat.ble 118 x.2.1
    | .tile [_] => (rd (bankAt p) dst).any fun t => sameT (strip t) (.lit 4398048870400)
    | _ => false)
  | (_, .cpBulk .cluster _ _ _ _ _ _ _) => true
  | (_, .cpBulk ..) => false
  | _ => true
theorem outs_ok' : ((List.range len).all outOk) = true := by decide +kernel

namespace World
/-- A place of the pool is one, whatever a lane was told. -/
theorem pool_low {t : Thread k} : ∀ i ≤ (W.runs t).length, W.ρ t i 105125 ≤ 21119 ∧ W.ρ t i 110241 ≤ 21119 := by
  intro i
  induction i with
  | zero => intro _; rw [zero_at W t (by decide), zero_at W t (by decide)]; decide
  | succ j ih =>
    intro hj
    have hj : j < (W.runs t).length := hj
    obtain ⟨i1, i2⟩ := ih hj.le
    obtain ⟨p1, p2, a1, a2, a3, a4⟩ := pool_edges
    constructor
    · by_cases hq : W.pc t (j + 1) = 395
      · have hpr := came_from W hj hq (by decide) (by decide +kernel)
        rw [p1] at hpr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with h | h
        · rw [show W.ρ t (j + 1) 105125 = 0 from edge_far W hj h hq rfl a1 rfl]; decide
        · rw [show W.ρ t (j + 1) 105125 = W.ρ t j 110241 from edge_far W hj h hq rfl a2 (by decide)]; exact i2
      · rw [by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)]; exact i1
    · by_cases hq : W.pc t (j + 1) = 678
      · have hpr := came_from W hj hq (by decide) (by decide +kernel)
        rw [p2] at hpr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with h | h
        · rw [show W.ρ t (j + 1) 110241 = W.ρ t j 105125 from edge_far W hj h hq rfl a3 (by decide)]; exact i1
        · obtain ⟨⟨v, u⟩, h1, h2⟩ := List.any_eq_true.1 a4
          rw [Bool.and_eq_true, Nat.beq_eq] at h2
          obtain ⟨rfl, h2⟩ := h2
          split at h2
          · rename_i tm heq
            simp only at heq
            subst heq
            rw [edge_far W hj h hq rfl h1 (by simp only [Term.avoids, h2, Bool.true_and])]
            simp only [Term.eval, op_min]
            exact (Nat.min_le_right ..).trans (by decide)
          · cases h2
      · rw [by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)]; exact i2

/-- **No copy writes below the pool.** -/
theorem special_high {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hk : special (line (W.pc t i)).2 = true) {fp : List Loc} (hh : Holds rc fp true) {o : Nat} {l : Loc} (hl : l ∈ fp) (ho : k.allocLoc 1 (bufA k + o) = some l) : 192314112 ≤ o := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  obtain ⟨_, A, _, _, _, rfl⟩ := allocLoc_byte ho
  obtain ⟨g, i', hln⟩ : ∃ g i', line (W.pc t i) = (g, i') := ⟨_, _, rfl⟩
  rw [hln] at hk
  obtain ⟨rfl, H⟩ := hp_special W.set N hv hln hk hh hl
  have hB := buf_room W
  cases i' with
  | cpBulk dw sw dst src sz mb cm gg =>
    obtain ⟨vd, vs, h1, h2, H⟩ := H
    have ht := List.all_eq_true.1 outs_ok' _ (List.mem_range.2 N.lt)
    change outOk (W.pc t i) = true at ht
    unfold outOk at ht
    rw [hln] at ht
    by_cases hdw : dw = .sp .global
    swap
    · by_cases hc : dw = .cluster
      · subst hc
        rcases H with ⟨_, _, _, _, p, _, h4⟩ | ⟨_, v, j, _, _, _, h4⟩ <;> exact absurd h4 (pair_heap W.set)
      · exfalso
        split at ht
        · rename_i heq; cases heq; exact hdw rfl
        · rename_i heq; cases heq; exact hc rfl
        · cases ht
        · rename_i a b c
          first | exact a _ _ _ _ _ _ _ _ _ rfl | exact b _ _ _ _ _ _ _ _ _ rfl | exact c _ _ _ _ _ _ _ _ _ rfl
    subst hdw
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at ht
    obtain ⟨⟨rfl, rfl⟩, ht⟩ := ht
    rcases H with ⟨M, ps, h3, h4, p, h5, h6⟩ | ⟨q, _, _, h, _⟩
    swap
    · cases h
    rw [locGl W.set] at h6
    have hadr := KLaunch.allocLoc_inj h6 ho
    rw [ite_eq_right (by decide)] at h4
    split at ht
    · -- rows
      rename_i n
      obtain ⟨⟨p0, s, q, X⟩, g1, g2⟩ := List.any_eq_true.1 ht
      simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at g2
      obtain ⟨⟨⟨⟨rfl, -⟩, g3⟩, g4⟩, g5⟩ := g2
      obtain ⟨y, y1, y2, y3, y4⟩ := row_heard2 (P := fun y => 192314112 ≤ y ∧ y ≤ 371309824) g1 (fun u j hj hpj hpc => by
        have hpl := pool_low (W := W) (t := u) j hj.le
        have K := known (T := poolG) hj hpj (by rw [hpc]; exact g5) (fun _ _ => rfl) (fit hj.le hpj (by rw [hpc]; exact le_trans (by decide) g5)).1.small fun x hx => by
          simp only [poolG, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> [exact num_ok W hpl.1; exact num_ok W hpl.2]
        rw [hpc] at K
        obtain ⟨rg, g6, g7⟩ := (Option.any_eq_true _ _).1 g4
        obtain ⟨y, y1, y2, y3, -⟩ := le_ok (K.at_ (starts_ok W u) (by simp) g6) g7
        exact ⟨y, by rw [y1, starts_one], y2, y3⟩) hi hp rfl
      unfold copyLine at g3
      rw [hln] at g3
      simp only [Bool.and_eq_true] at g3
      obtain ⟨ta, f1, f2⟩ := (Option.any_eq_true _ _).1 g3.1
      obtain rfl := sameT_eq f2
      have f3 := rd_ok N.win N.lt32 N.on.2 f1
      rw [ite_eq_right (by decide), h1] at f3
      have e : (Term.disp (.binary (.pack 32) (.var (ans s 0)) (.var (ans (s + 1) 0))) 64 0).eval (W.ρ t i) = bufA k + y := by
        rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
        simp only [Term.eval, op_pack, y1, y2]
        rw [halves _ (by omega), Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      rw [e] at f3
      unfold Env.copies at h3
      replace h3 := bind_iff.1 h3
      obtain ⟨kv, -, h3⟩ := h3
      replace h3 := bind_iff.1 h3
      obtain ⟨_, -, h3⟩ := h3
      cases h3
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 h5
      have := Option.some.inj f3
      simp only at hadr
      omega
    · -- tiles
      rename_i cs
      obtain ⟨ta, f1, f2⟩ := (Option.any_eq_true _ _).1 ht
      have f3 := rd_ok N.win N.lt32 N.on.2 f1
      rw [h1, ← strip_eval, sameT_eq f2] at f3
      obtain rfl : vd = 2 ^ 42 + 2359296 := Option.some.inj f3
      obtain ⟨m, hm, -, -, hmm⟩ := mid_map (k := k) (C := C)
      have htm := Setup.tmap (t := t) W.set hm
      rcases h4 with rfl | ⟨h4, -⟩
      swap
      · rw [htm] at h4; cases h4
      rw [htm, Env.copies_tile] at h3
      replace h3 := bind_iff.1 h3
      obtain ⟨cs', -, h3⟩ := h3
      simp only [Option.bind_eq_bind, Option.bind_some] at h3
      replace h3 := bind_iff.1 h3
      obtain ⟨_, -, h3⟩ := h3
      rw [ite_eq_right (by decide)] at h3
      replace h3 := bind_iff.1 h3
      obtain ⟨_, -, h3⟩ := h3
      replace h3 := bind_iff.1 h3
      obtain ⟨bs, h7, h3⟩ := h3
      cases h3
      obtain ⟨⟨g0, a0⟩, h8, h9⟩ := List.mem_filterMap.1 h5
      obtain ⟨g1, rfl, rfl⟩ := Option.map_eq_some_iff.1 h9
      have h10 := (tile_ext h7 _ h8 _ rfl).1
      rw [hmm] at h10
      change bufA k + 246465792 ≤ g1 at h10
      simp only at hadr
      omega
    · cases ht
  | commit a m =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, v', -, h⟩ := H
    exact absurd h (pair_heap W.set)
  | stmatrix n tr a xs =>
    obtain ⟨_, _, _, _, _, _, -, -, -, -, -, _, -, h⟩ := H
    exact absurd h (shared_heap W.set)
  | alloc a n =>
    obtain ⟨_, _, -, -, h⟩ := H
    exact absurd h (shared_heap W.set)
  | _ => exact H.elim

/-- A line that `special` does not name starts no copy but of its words to shared memory. -/
theorem unit_plain {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hk : special (line (W.pc t i)).2 = false) {un : List (Access Loc Nat .unit)} (hu : un ∈ rc.unit) {b0 : Access Loc Nat .unit} (hb : b0 ∈ un) {a x : Nat} (hl : Loc.heap a x ∈ b0.fp) : False := by
  have N := W.nx hr
  obtain ⟨g, i', hln⟩ : ∃ g i', line (W.pc t i) = (g, i') := ⟨_, _, rfl⟩
  have hln' : line (W.st t i).pc = (g, i') := hln
  rw [hln] at hk
  have none_ : rc.unit = [] → False := fun h => by rw [h] at hu; cases hu
  have hv' := hv
  unfold Valid at hv'
  rw [N.fetch, hln'] at hv'
  obtain ⟨told, pick, hv'⟩ := hv'
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv'
  obtain ⟨gb, -, hv'⟩ := hv'
  cases gb with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv'; exact none_ (by rw [← hv'.1])
  | true =>
  simp only [↓reduceIte] at hv'
  have meet0 : ∀ {i' : Instr Nat} {x' ord told pick rest so ok}, meetStep (env k d t) (W.st t i) i' x' ord told pick rest so ok = some (rc, W.st t (i + 1)) → rc.unit = [] := fun h1 => by
    obtain ⟨_, -, h1, -⟩ := meet_any h1
    split at h1 <;> split at h1 <;> rw [← h1] <;> rfl
  cases i' with
  | cpBulk | commit | alloc | stmatrix | mma | tcCp | dealloc | tcLd | prefetchMap => cases hk
  | stAsync n a xs mb =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv'
    obtain ⟨v, hv1, q, hq, _, -, ls, h1, ys, -, lm, h2, rfl, -⟩ := hv'
    simp only [List.mem_singleton] at hu; subst hu
    rcases List.mem_append.1 hb with h4 | h4
    · obtain ⟨⟨l, y⟩, h5, rfl⟩ := List.mem_map.1 h4
      obtain ⟨j, -, h7⟩ := mem_elems h1 (List.of_mem_zip h5).1 hl
      exact pair_heap W.set h7
    · rw [List.mem_singleton.1 h4] at hl
      obtain ⟨j, -, h7⟩ := mem_bytes h2 hl
      exact pair_heap W.set h7
  | trap => cases hv'
  | barWarp => exact none_ (meet0 (barWarp_step hv'))
  | tcWait => exact none_ (meet0 hv')
  | bar b n f =>
    cases f with
    | arrive | red => cases hk
    | sync =>
    simp only [Instr.step, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at hv'
    obtain ⟨id, -, _, -, _, -, hv'⟩ := hv'
    exact none_ (meet0 hv')
  | shfl | vote | redux | elect | setmaxnreg | cluArrive | cluWait =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv'
    casesm* _ ∧ _, ∃ _, _ <;> exact none_ (meet0 (by assumption))
  | _ =>
    first
    | cases hk; done
    | (simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv'
       casesm* _ ∧ _, ∃ _, _ <;> exact none_ (by rw [← ‹(_ : Rec) = rc›]))

/-- **Who writes below the pool**: a thread's own store or update, at an operand of its line; what it writes is a number, or its update of what it read. -/
theorem head_write {e : W.E} {l : Loc} (hl : W.H.In e l) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) {o : Nat} (ho : k.allocLoc 1 (bufA k + o) = some l) (hlow : o < 192314112) :
    ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread) (rc : Rec), W.H.ev e = .own t (t, i) j (.acc b) ∧ (W.runs t)[i]? = some rc ∧ Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ (∃ st ∈ rc.own, Ev.acc b ∈ st) ∧ Plain b.op ∧ gwr (line (W.pc t i)).2 = true ∧
      ∃ y ∈ gtaps (line (W.pc t i)).2, ∃ v j', (W.st t i).val (env k d t) y.1 = some v ∧ j' < y.2 ∧ v % y.2 = 0 ∧ v + j' = bufA k + o := by
  obtain ⟨n0, A, hA, h1, h2, hl0⟩ := allocLoc_byte ho
  cases hev : W.H.ev e with
  | init l' v => exact absurd ⟨_, _, hev⟩ hi
  | own t r j x =>
    obtain ⟨i, n, rc, rfl, hr, hx⟩ := own_pos hev
    cases x with
    | acc b =>
      have hv := valid_of_ev hev (by simp) hr
      obtain ⟨st, h3, h4⟩ := Option.bind_eq_some_iff.1 hx
      have h3 := List.mem_of_getElem? h3
      have h4 := List.mem_of_getElem? h4
      have hbl : l ∈ b.fp := by simp only [Exec.In, Exec.fp, hev] at hl; exact hl
      have hbw : b.op.writes = true := by
        cases b with | mk fp op => simp only [Exec.Writes, Exec.acc?, hev] at hw; cases op <;> simp [Op.writes, Op.mapR] at hw ⊢
      obtain ⟨g, i', hln⟩ : ∃ g i', line (W.pc t i) = (g, i') := ⟨_, _, rfl⟩
      cases hk : special (line (W.pc t i)).2 with
      | true =>
        have := special_high hr (past_of hev) hv hk (.inl ⟨st, h3, b, h4, rfl, by simp [hbw]⟩) hbl ho
        omega
      | false =>
        subst hl0
        rw [hln] at hk
        obtain ⟨y, g1, g2, g3, v, j', g4, g5, g6, g7⟩ := gtap_ok W.set (W.nx hr) hv hln hk h3 h4 hbl
        refine ⟨t, i, j, b, rc, rfl, hr, hv, past_of hev, ⟨st, h3, h4⟩, g3, ?_, y, ?_, v, j', g4, g5, g6, KLaunch.allocLoc_inj g7 ho⟩
        · rw [hln]; exact g2 hbw
        · rw [hln]; exact g1
    | _ => simp [Exec.Writes, Exec.acc?, hev] at hw
  | unit i0 b =>
    exfalso
    obtain ⟨t, n, u, j, rc, b0, x, hr, h3, h4, h5, h6, h7, h8, h9, -⟩ := unit_pos hev
    obtain ⟨un, h10, h11⟩ := Option.bind_eq_some_iff.1 h3
    have N := W.nx hr
    have hv : Valid (env k d t) (W.st t n) rc (W.st t (n + 1)) := by
      rcases N.next with hv | hf
      · exact hv
      · rw [(N.fails rfl hf).1] at h10; simp at h10
    have hbl : l ∈ b0.fp := by simp only [Exec.In, Exec.fp, hev] at hl; rw [← h6]; exact hl
    have hbw : b0.op.writes = true := by
      rw [← h9]
      simp only [Exec.Writes, Exec.acc?, hev] at hw
      cases b with | mk fp op => cases op <;> simp [Op.writes] at hw ⊢
    have h10 := List.mem_of_getElem? h10
    have h11 := List.mem_of_getElem? h11
    cases hk : special (line (W.pc t n)).2 with
    | true =>
      have := special_high hr (past_of h4) hv hk (.inr ⟨un, h10, b0, h11, rfl, by simp [hbw]⟩) hbl ho
      omega
    | false =>
      subst hl0
      exact unit_plain hr hv hk h10 h11 hbl
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.head_write
