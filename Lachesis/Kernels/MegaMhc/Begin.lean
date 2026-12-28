import Kernels.MegaMhc.Touch
import Kernels.MegaMhc.Block

/-! # The words of a block are made before the first block barrier, and used after it -/

namespace Lachesis.MegaMhc
open Front Flow Exec Exec.Ring

/-! ## Where the marks are -/
/-- The legs before the first block barrier. -/
def Tag.opens : Tag → Bool
  | .wait | .first .. | .mix _ | .mixR _ | .norm _ | .normR _ => true
  | _ => false
def Mk.inits : Mk → Bool | .init _ => true | _ => false
def Tag.isFirst : Tag → Bool | .first .. => true | _ => false
/-- The warp whose elected thread makes a word ready. -/
def maker (x : Nat) : Nat := bif Nat.blt x 227424 || (Nat.ble 227552 x && Nat.blt x 227584) then 0 else bif Nat.blt x 227456 then 1 else 2

set_option maxRecDepth 100000 in
private theorem inits_all : (Tag.all.all fun t => t.marks.all fun m => (bif m.k.inits then t.isFirst && decide (t = .first (maker m.a) true) && decide (m.k = .init (count m.a)) else !t.opens && (!t.goes || Nat.blt 0 m.o)) &&
    t.marks.all fun m' => !(m.k.inits && m'.k.inits && Nat.beq m.a m'.a) || Nat.beq m.o m'.o) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem makes_all : (words.all fun x => (Tag.first (maker x) true).marks.any fun m => Nat.beq m.a x && m.k.inits) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem go_none : (Tag.all.all fun t => t.marks.all fun m => !t.goes || match m.k with | .com => false | _ => true) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem go_there : (Tag.all.all fun t => !t.goes || t.log.items.any fun it => Nat.beq it.o 0 && meetsAll it.pc) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem opens_none : (Tag.all.all fun t => t.log.items.all fun it => !(t.opens && meetsAll it.pc)) = true := by decide +kernel

theorem Who.early_opens (u : Who) {j : Nat} (h : j < 6) : (u.early j).opens = true := by
  interval_cases j <;> rfl
theorem Who.goes_go (u : Who) : u.goes.goes = true := by
  unfold Who.goes
  repeat' split
  all_goals rfl
theorem Who.first_one (u : Who) {j : Nat} {y : Tag × Spot} (h : u.sched j = some y) (hf : y.1.isFirst = true) : j = 1 := by
  unfold Who.sched at h
  split at h
  · rename_i hj
    cases h
    have hg : u.goes.isFirst = false := by
      have := u.goes_go
      cases hc : u.goes <;> rw [hc] at this <;> first | rfl | cases this
    interval_cases j <;> first | rfl | (cases hf; done) | (rw [show (u.early 6, u.start).1 = u.goes from rfl, hg] at hf; cases hf)
  · exfalso
    split at h
    · cases h
      unfold Who.turn at hf
      simp only at hf
      (repeat' split at hf) <;> cases hf
    · unfold Who.tail Who.gate Who.round at h
      (repeat' split at h) <;> first | (cases h; done) | (cases h; simp only at hf; (repeat' split at hf) <;> cases hf)

/-- Whether a leg passes an after-fence before its place `o`. -/
noncomputable def Tag.fenced (t : Tag) (o : Nat) : Bool := t.log.items.any fun it => Nat.blt it.o o && it.on.isNone && Nat.blt it.o t.log.len && match (lines it.pc).2 with | .fence .tcAfter => true | _ => false
def Tag.isE : Tag → Bool | .mulE .. => true | _ => false
set_option maxRecDepth 100000 in
private theorem fenced_all : (Tag.all.all fun t => t.marks.all fun m => match m.k with | .com => t.isE || t.fenced m.o | _ => true) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem fenced_mul : (Tag.all.all fun t => match t with | .mulK .. => t.fenced t.log.len | _ => true) = true := by decide +kernel
theorem Who.before_e (u : Who) {j : Nat} {y : Tag × Spot} (h : u.sched j = some y) (hf : y.1.isE = true) : 7 < j ∧ ∃ x, u.sched (j - 1) = some x ∧ ∃ el q k, x.1 = .mulK el q k := by
  unfold Who.sched at h
  split at h
  · rename_i hj
    cases h
    have hg : u.goes.isE = false := by
      have := u.goes_go
      cases hc : u.goes <;> rw [hc] at this <;> first | rfl | cases this
    interval_cases j <;> first | (cases hf; done) | (rw [show (u.early 6, u.start).1 = u.goes from rfl, hg] at hf; cases hf)
  · rename_i hj
    split at h
    · rename_i ht
      cases h
      have key : u.w = 2 ∧ (j - 7) % 6 = 5 := by
        unfold Who.turn at hf
        simp only at hf
        (repeat' split at hf) <;> first | (cases hf; done) | exact ⟨by assumption, by assumption⟩
      obtain ⟨k1, k2⟩ := key
      refine ⟨by omega, u.turn (j - 1 - 7), ?_, ?_⟩
      · unfold Who.sched; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · unfold Who.turn; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left k1, ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨_, _, _, rfl⟩
    · unfold Who.tail Who.gate Who.round at h
      (repeat' split at h) <;> first | (cases h; done) | (cases h; simp only at hf; (repeat' split at hf) <;> cases hf)

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X)

/-- The step at which a thread comes to the first block barrier, line 462. -/
noncomputable def gate (u : Threads S) : Nat := W.base u (6 - (W.who u).skip)

theorem skip_le (u : Threads S) : (W.who u).skip ≤ 1 := by unfold Who.skip; split <;> omega

/-- The step there is at a barrier of the whole block. -/
theorem gate_meets {u : Threads S} (hi : W.gate u < (X.all u).length) (hh : X.Here u (W.gate u)) : meetsAll (W.st u (W.gate u)).pc = true := by
  have hs := W.skip_le u
  have h1 : W.tag u (6 - (W.who u).skip) = some ((W.who u).goes, (W.who u).start) := by unfold Guide.tag; rw [show 6 - (W.who u).skip + (W.who u).skip = 6 by omega]; rfl
  have h2 := List.all_eq_true.1 go_there _ (Tag.mem_all _ (W.tag_ok u h1))
  rw [show (W.who u).goes.goes = true from (W.who u).goes_go, Bool.not_true, Bool.false_or] at h2
  obtain ⟨it, h3, h4⟩ := List.any_eq_true.1 h2
  rw [Bool.and_eq_true, Nat.beq_eq] at h4
  have K := (W.leg u h1 (m := 0) hi.le (W.paid u _ hi.le hh)).item it h3 (by omega) (by rw [h4.1]; exact hi)
  rw [h4.1] at K
  exact (congrArg meetsAll K.pc).trans h4.2
/-- A thread's first barrier of the whole block is there. -/
theorem gate_one {u : Threads S} {g k : Nat} {e : X.E} {z : Ev Loc} (h : X.H.ev e = .own u (u, g) k z) (hm : meetsAll (W.st u g).pc = true) (h0 : crossed (W.st u) g = 0) : g = W.gate u := by
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h
  have hl := (List.getElem?_eq_some_iff.1 hr).1
  rcases Nat.lt_trichotomy g (W.gate u) with hlt | h1 | hlt
  · exfalso
    obtain ⟨j, x, h1, it, h2, h3, h4⟩ := W.of_event u h
    have hj : j < 6 - (W.who u).skip := by
      by_contra hj
      have h5 : W.gate u ≤ W.base u j := Route.base_mono _ (by omega)
      omega
    have h6 : x.1.opens = true := by
      have h1 : (W.who u).sched (j + (W.who u).skip) = some x := h1
      unfold Who.sched at h1
      rw [ite_eq_left (by omega)] at h1
      cases h1
      exact (W.who u).early_opens (by omega)
    have h7 := List.all_eq_true.1 (List.all_eq_true.1 opens_none _ (Tag.mem_all _ (W.tag_ok u h1))) it h2
    rw [h6, ← h4.pc, hm] at h7; cases h7
  · exact h1
  · have := crossed_lt (W.gate_meets (by omega) ((Run.here h).mono hlt.le)) hlt
    omega

/-- **The first block barrier orders**: a thread past it has returned from a wait `q` there, before which all of its block have arrived; what they did till then is before `q`. -/
theorem opened {u' : Threads S} {e' : X.E} {i' k' : Nat} {z' : Ev Loc} (h : X.H.ev e' = .own u' (u', i') k' z') (hi : W.gate u' < i') :
    ∃ q k y, X.H.ev q = .own u' (u', W.gate u') k y ∧ X.H.tcgen05 q = false ∧ ∀ u : Threads S, u.1 = u'.1 → u.2.1.val = u'.2.1.val → (W.gate u ≤ (X.all u).length ∧ X.Here u (W.gate u)) ∧
      ∀ {e : X.E} {i k : Nat} {z : Ev Loc}, X.H.ev e = .own u (u, i) k z → i < W.gate u → X.H.tcgen05 e = false → X.H.BasePath e q := by
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h
  have hl := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨g, -, h2, h3, q, v, h4, h5⟩ := W.toGuide.opened h (Nat.zero_lt_of_lt (crossed_lt (W.gate_meets (by omega) ((Run.here h).mono hi.le)) hi))
  obtain rfl := W.gate_one h4 h2 h3
  refine ⟨q, _, _, h4, by simp [Exec.tcgen05, h4, Guide.stays], fun u hκ hc => ?_⟩
  obtain ⟨g', a, w, h6, h7, h8, -, h9⟩ := h5 u hκ hc
  obtain rfl := W.gate_one h8 h6 h7
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h8
  exact ⟨⟨(List.getElem?_eq_some_iff.1 hr).1.le, Run.here h8⟩, fun h1 h2 h3 => h9 h1 h2 h3⟩

/-- A word is made before the barrier, by the elected thread of one warp, once. -/
theorem made {u : Threads S} {i : Nat} {m : Mark} (h : W.Marks u i m) (hk : m.k.inits = true) : i < W.gate u ∧ (W.who u).w = maker m.a ∧ (W.who u).el = true ∧ m.k = .init (count m.a) ∧
    ∀ {i' m'}, W.Marks u i' m' → m'.k.inits = true → m'.a = m.a → i = i' := by
  obtain ⟨j, x, h1, h2, rfl⟩ := h
  have hok := W.tag_ok u h1
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 inits_all _ (Tag.mem_all _ hok)) m h2
  rw [Bool.and_eq_true, hk, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h3
  obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h3
  have hj := (W.who u).first_one h1 h4
  have hs := W.skip_le u
  have he : x.1 = .first (min (W.who u).w 4) (if (W.who u).w < 3 then (W.who u).el else true) := by
    have h1 : (W.who u).sched (j + (W.who u).skip) = some x := h1
    rw [hj] at h1; cases h1; rfl
  have hm : maker m.a ≤ 2 := by unfold maker; simp only [Bool.cond_eq_ite]; repeat' split
                                all_goals omega
  rw [h5] at he
  injection he with e1 e2
  refine ⟨?_, by omega, by rw [ite_eq_left (by omega)] at e2; exact e2.symm, h6, ?_⟩
  · have h8 := (Tag.mark_in hok h2).1
    have h9 := W.base_lt u h1 (j' := 6 - (W.who u).skip) (by omega)
    unfold gate; omega
  · rintro i' m' ⟨j', x', h1', h2', rfl⟩ hk' ha
    have hok' := W.tag_ok u h1'
    have h3' := List.all_eq_true.1 (List.all_eq_true.1 inits_all _ (Tag.mem_all _ hok')) m' h2'
    rw [Bool.and_eq_true, hk', Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true] at h3'
    have hj' := (W.who u).first_one h1' h3'.1.1.1
    obtain rfl : j = j' := by omega
    obtain rfl := Option.some.inj (h1.symm.trans h1')
    have := List.all_eq_true.1 h7 m' h2'
    rw [hk', ha, Nat.beq_refl] at this
    rw [show m.o = m'.o from Nat.eq_of_beq_eq_true (by simpa using this)]
/-- What else a mark stands for comes after the barrier. -/
theorem used {u : Threads S} {i : Nat} {m : Mark} (h : W.Marks u i m) (hk : m.k.inits = false) : W.gate u < i := by
  obtain ⟨j, x, h1, h2, rfl⟩ := h
  have hok := W.tag_ok u h1
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 inits_all _ (Tag.mem_all _ hok)) m h2
  rw [Bool.and_eq_true, hk, Bool.cond_false, Bool.and_eq_true] at h3
  obtain ⟨⟨h4, h5⟩, -⟩ := h3
  have hs := W.skip_le u
  have hj : 6 ≤ j + (W.who u).skip := by
    by_contra hlt
    have h1 : (W.who u).sched (j + (W.who u).skip) = some x := h1
    unfold Who.sched at h1
    rw [ite_eq_left (by omega)] at h1
    cases h1
    have := (W.who u).early_opens (j := j + (W.who u).skip) (by omega)
    simp only [this] at h4; cases h4
  unfold gate
  rcases Nat.lt_or_eq_of_le hj with hj | hj
  · obtain ⟨y, hy⟩ := W.tag_whole u h1 (i := 6 - (W.who u).skip) (by omega)
    have := W.base_lt u hy (j' := j) (by omega)
    have := W.kept_len u hy
    omega
  · have hg : x.1.goes = true := by
      have h1 : (W.who u).sched (j + (W.who u).skip) = some x := h1
      rw [← hj] at h1; cases h1
      exact (W.who u).goes_go
    rw [hg] at h5
    have : 0 < m.o := by simpa [Nat.blt_eq] using h5
    rw [show 6 - (W.who u).skip = j by omega]; omega

/-- **Every commit's arrival is past an after-fence**, itself past the barrier. -/
theorem fenced {u : Threads S} {i : Nat} {m : Mark} (h : W.Marks u i m) (hk : m.k = .com) (hi : i ≤ (X.all u).length) (hh : X.Here u i) : ∃ i' f, W.gate u < i' ∧ i' < i ∧ X.H.ev f = .own u (u, i') 0 (.fence .tcAfter) := by
  have hg := W.used h (by rw [hk]; rfl)
  obtain ⟨j, x, h1, h2, rfl⟩ := h
  have hok := W.tag_ok u h1
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 fenced_all _ (Tag.mem_all _ hok)) m h2
  rw [hk] at h3
  have hs := W.skip_le u
  have key : ∃ j' y o, W.tag u j' = some y ∧ y.1.fenced o = true ∧ 6 < j' + (W.who u).skip ∧ W.base u j' + o ≤ W.base u j + m.o := by
    by_cases he : x.1.isE = true
    · obtain ⟨h4, y, h5, el, q, k, h6⟩ := (W.who u).before_e h1 he
      have h5' : W.tag u (j - 1) = some y := by unfold Guide.tag; rw [show j - 1 + (W.who u).skip = j + (W.who u).skip - 1 by omega]; exact h5
      have h7 := List.all_eq_true.1 fenced_mul _ (Tag.mem_all _ (W.tag_ok u h5'))
      rw [h6] at h7
      refine ⟨j - 1, y, _, h5', by rw [h6]; exact h7, by omega, ?_⟩
      have := W.base_lt u h5' (j' := j) (by omega)
      rw [h6] at this; omega
    · refine ⟨j, x, m.o, h1, by simpa [he] using h3, ?_, le_rfl⟩
      by_contra hlt
      have hle : 6 - (W.who u).skip = j ∨ j < 6 - (W.who u).skip := by omega
      rcases hle with hle | hle
      · have hgo : x.1.goes = true := by
          have h1 : (W.who u).sched (j + (W.who u).skip) = some x := h1
          rw [show j + (W.who u).skip = 6 by omega] at h1; cases h1
          exact (W.who u).goes_go
        have := List.all_eq_true.1 (List.all_eq_true.1 go_none _ (Tag.mem_all _ hok)) m h2
        rw [hgo, hk] at this; cases this
      · have := W.base_lt u h1 (j' := 6 - (W.who u).skip) hle
        have := (Tag.mark_in hok h2).1
        unfold gate at hg; omega
  obtain ⟨j', y, o, h4, h5, h6, h7⟩ := key
  obtain ⟨it, h8, h9⟩ := List.any_eq_true.1 h5
  simp only [Bool.and_eq_true, Nat.blt_eq, Option.isNone_iff_eq_none] at h9
  obtain ⟨⟨⟨h9, h10⟩, h12⟩, h11⟩ := h9
  have hl : (lines it.pc).2 = .fence .tcAfter := by split at h11 <;> first | assumption | cases h11
  have hlt : W.base u j' + it.o < (X.all u).length := by omega
  have K := W.leg u h4 (m := it.o) (by omega) (W.paid u _ (by omega) (hh.mono (by omega)))
  have hr := List.getElem?_eq_getElem hlt
  have A := (K.item it h8 le_rfl hlt).at_ (W.coded u) ((W.tape u).next hr) h10
  rw [hl] at A
  have R := A.fence
  obtain ⟨f, hf⟩ := hh _ (show W.base u j' + it.o < _ by omega) 0 0 (.fence .tcAfter) (by simp [ownAt, hr, R])
  refine ⟨_, f, ?_, by omega, hf⟩
  obtain ⟨y', hy'⟩ := W.tag_whole u h4 (i := 6 - (W.who u).skip) (by omega)
  have := W.base_lt u hy' (j' := j') (by omega)
  have := W.kept_len u hy'
  unfold gate; omega

theorem maker_there {κ : Fin S.launches.length} (b : Fin S.launches[κ].ℓ.nctas) {w : Nat} (hw : w < 24) : ∃ u : Threads S, u.1 = κ ∧ u.2.1.val = b.val ∧ (W.who u).w = w ∧ (W.who u).el = true := by
  have hn : S.launches[κ].ℓ.nthreads = 768 := (X.setup κ).nthreads
  let l := (Job.ℓ ⟨S, κ⟩).leader b w full % 32
  have hl : l < 32 := Nat.mod_lt _ (by decide)
  refine ⟨⟨κ, b, ⟨32 * w + l, by rw [hn]; omega⟩⟩, rfl, rfl, ?_, ?_⟩
  · rw [W.isW]; change (32 * w + l) / 32 = w; omega
  · rw [W.isEl]
    refine decide_eq_true ?_
    change (Job.ℓ ⟨S, κ⟩).leader b ((32 * w + l) / 32) full % 32 = (32 * w + l) % 32
    rw [show (32 * w + l) / 32 = w by omega, show (32 * w + l) % 32 = l by omega]

theorem maker_one {u u' : Threads S} (hκ : u.1 = u'.1) (hc : u.2.1.val = u'.2.1.val) (hw : (W.who u).w = (W.who u').w) (h : (W.who u).el = true) (h' : (W.who u').el = true) : u = u' := by
  obtain ⟨κ, b, t⟩ := u; obtain ⟨κ', b', t'⟩ := u'
  cases hκ
  obtain rfl := Fin.ext hc
  rw [W.isEl] at h h'
  have h := of_decide_eq_true h; have h' := of_decide_eq_true h'
  rw [W.isW, W.isW] at hw
  simp only at hw h h'
  rw [hw] at h
  obtain rfl : t = t' := Fin.ext (by omega)
  rfl

theorem fresh_word (x : Nat) (n : MbCount) (hn : n.1 = count x) : Val.mbar (MbState.fresh n.1) = (Mode.ring (count x) (parts x)).state 0 ∅ := by
  rw [hn]; simp [Mode.state, Mode.came, Mode.debt, Mode.brought, MbState.fresh]

theorem wd_eq {u u' : Threads S} {x x' : Nat} (h1 : u.1 = u'.1) (h2 : u.2.1.val = u'.2.1.val) (h3 : x = x') : wd ⟨S, u.1⟩ u.2.1 x = wd ⟨S, u'.1⟩ u'.2.1 x' := by
  obtain ⟨κ, b, t⟩ := u; obtain ⟨κ', b', t'⟩ := u'
  cases h1; cases h3; simp only at h2 ⊢; rw [h2]

theorem wd_byte {x : Nat} {κ : Fin S.launches.length} {c : Nat} : (wd ⟨S, κ⟩ c x).map (sid S).byte = wd ⟨S, κ⟩ c x := by
  conv_rhs => rw [← List.map_id (wd ⟨S, κ⟩ c x)]
  refine List.map_congr_left fun l hl => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
  exact byte_sm (k := ⟨S, κ⟩) _ _

/-- What a use of a word is, by its mark. -/
theorem Uses.is {u : Threads S} {i : Nat} {m : Mark} {b : X.E} (hk : m.k.inits = false) (hb : Uses X u i m b) : X.H.fp b = wd ⟨S, u.1⟩ u.2.1 m.a ∧ X.H.obj b = true ∧ (X.H.Writes b → m.k.brings = true) ∧ (m.k.brings = true → Does X u i m b) := by
  have fin : X.H.fp b = (wd ⟨S, u.1⟩ u.2.1 m.a).map (sid S).byte → X.H.fp b = wd ⟨S, u.1⟩ u.2.1 m.a := fun h => h.trans wd_byte
  rcases hb with hb | ⟨b', w, hk', hb⟩
  · have hb0 := hb
    obtain ⟨o', x', k'⟩ := m
    cases k' with
    | init => cases hk
    | arr => obtain ⟨_, hb⟩ := hb; exact ⟨fin (fp_own hb), by simp [Exec.obj, Exec.acc?, hb, Op.obj, Upd.obj], fun _ => rfl, fun _ => hb0⟩
    | com => obtain ⟨_, _, -, hb⟩ := hb; exact ⟨fin (fp_unit hb), by simp [Exec.obj, Exec.acc?, hb, Op.obj, Upd.obj, Access.signal], fun _ => rfl, fun _ => hb0⟩
    | cp => obtain ⟨_, _, -, hb⟩ := hb; exact ⟨fin (fp_unit hb), by simp [Exec.obj, Exec.acc?, hb, Op.obj, Upd.obj, Access.signal], fun _ => rfl, fun _ => hb0⟩
    | hop => obtain ⟨_, hb⟩ := hb; exact ⟨fin (fp_own hb), by simp [Exec.obj, Exec.acc?, hb, Op.obj, Cond.obj], fun h => by simp [Exec.Writes, Exec.acc?, hb, Op.writes] at h, fun _ => hb0⟩
  · exact ⟨fin (fp_own hb), by simp [Exec.obj, Exec.acc?, hb, Op.obj, Cond.obj], fun h => by simp [Exec.Writes, Exec.acc?, hb, Op.writes] at h, fun h => by rw [hk'] at h; cases h⟩

/-- What a thread past the first block barrier uses has its beginning. -/
theorem begun_at {u : Threads S} {i : Nat} {m : Mark} (k4 : W.Marks u i m) (k5 : m.k.inits = false) {i0 : X.E} {k0 : Nat} {y0 : Ev Loc} (h0 : X.H.ev i0 = .own u (u, i) k0 y0) : ∃ z, (∀ l, X.H.In z l ↔ l ∈ wd ⟨S, u.1⟩ u.2.1 m.a) ∧ W.ringP.Word X.H ⟨u.1, u.2.1.val, m.a⟩ z := by
  have hx : m.a ∈ words := W.marks_word u k4
  have rg : ∀ q < 8, 226304 ≤ m.a - 1024 + q ∧ m.a - 1024 + q < 226584 := fun q hq => by obtain ⟨o, h1, -, -, h2, h3⟩ := word_at hx; omega
  obtain ⟨_, _, _, _, _, near⟩ := W.opened h0 (W.used k4 k5)
  -- its maker
  have hw : maker m.a < 3 := by
    unfold maker; simp only [Bool.cond_eq_ite]; repeat' split
    all_goals omega
  obtain ⟨v, hv1, hv2, hv3, hv4⟩ := W.maker_there (κ := u.1) u.2.1 (w := maker m.a) (by omega)
  obtain ⟨m0, g1, g2⟩ := List.any_eq_true.1 (List.all_eq_true.1 makes_all _ hx)
  rw [Bool.and_eq_true, Nat.beq_eq] at g2
  obtain ⟨g2, g3⟩ := g2
  have hs := W.skip_le v
  have M0 : W.Marks v (W.base v (1 - (W.who v).skip) + m0.o) m0 := by
    refine ⟨1 - (W.who v).skip, ((W.who v).early 1, (W.who v).start), ?_, ?_, rfl⟩
    · unfold Guide.tag; rw [Nat.sub_add_cancel hs]; rfl
    · change m0 ∈ Tag.marks (.first (min (W.who v).w 4) (if (W.who v).w < 3 then (W.who v).el else true))
      rw [hv3, ite_eq_left hw, hv4, Nat.min_eq_left (by omega)]; exact g1
  generalize W.base v (1 - (W.who v).skip) + m0.o = iz at M0
  obtain ⟨a1, -, -, a4, a5⟩ := W.made M0 g3
  obtain ⟨⟨b1, b2⟩, -⟩ := near v hv1 hv2
  obtain ⟨z, hD⟩ := W.does v M0 (by omega) (b2.mono (by omega))
  obtain ⟨n, hn, hz⟩ : ∃ n : MbCount, n.1 = count m.a ∧ X.H.ev z = .own v (v, iz) 0 (.acc ⟨wd ⟨S, u.1⟩ u.2.1 m.a, .fresh n⟩) := by
    have hD' := hD
    unfold Does at hD'
    rw [a4] at hD'
    obtain ⟨hn, hD'⟩ := hD'
    exact ⟨_, congrArg count g2, by rw [hD', wd_eq hv1 hv2 g2]⟩
  have in_z : ∀ {l}, X.H.In z l ↔ l ∈ wd ⟨S, u.1⟩ u.2.1 m.a := fun {l} => by unfold Exec.In; rw [fp_own hz, ← wd_byte]; exact Iff.rfl
  obtain ⟨oo, ho, -, ho1, ho2, ho3⟩ := word_at hx
  have h0' : sm ⟨S, u.1⟩ u.2.1 oo ∈ wd ⟨S, u.1⟩ u.2.1 m.a := mem_wd.2 ⟨rfl, by omega, by omega⟩
  have wz : X.H.Writes z := by simp [Exec.Writes, Exec.acc?, hz, Op.writes]
  have rz0 : ¬X.H.Reads z := by simp [Exec.Reads, Exec.acc?, hz, Op.reads]
  have pz : X.H.proxy z = .generic := proxy_own hz nofun
  have tz : X.H.tcgen05 z = false := by simp [Exec.tcgen05, hz]
  -- what an event at the word is
  have hits : ∀ {b : X.E}, ¬X.H.IsInit b → (X.H.Writes b ∨ X.H.Reads b ∧ (X.H.obj b = true ∨ X.H.blocks b = true)) → (∃ l, X.H.In b l ∧ X.H.In z l) →
      b = z ∨ ∃ u' i' m', u'.1 = u.1 ∧ u'.2.1.val = u.2.1.val ∧ m'.a = m.a ∧ W.Marks u' i' m' ∧ m'.k.inits = false ∧ Uses X u' i' m' b := by
    rintro b hi hb ⟨l, h1, h2⟩
    obtain ⟨q, h3, rfl⟩ := List.mem_map.1 (in_z.1 h2)
    rw [List.mem_range] at h3
    obtain ⟨u', i', m', c1, c2, c3, c4, c5, c6⟩ := W.touch hi hb (o := m.a - 1024 + q) (rg q h3) h1
    have c7 : m'.a = m.a := word_one (W.marks_word u' c3) hx ⟨c4, c5⟩ ⟨Nat.le_add_right .., Nat.add_lt_add_left h3 _⟩
    cases hk : m'.k.inits with
    | false => exact .inr ⟨u', i', m', c1, c2, c7, c3, hk, c6⟩
    | true =>
      left
      obtain ⟨-, d2, d3, -, d5⟩ := W.made c3 hk
      obtain rfl : u' = v := W.maker_one (c1.trans hv1.symm) (c2.trans hv2.symm) (by rw [d2, hv3, c7]) d3 hv4
      obtain rfl := d5 M0 g3 (g2.trans c7.symm)
      obtain rfl := W.marks_one u' c3 M0
      rcases c6 with c6 | ⟨b', _, c6, -⟩
      · exact W.does_one u' c3 c6 hD
      · rw [c6] at hk; cases hk
  have fp_of : ∀ {u' i' m'} {b : X.E}, u'.1 = u.1 → u'.2.1.val = u.2.1.val → m'.a = m.a → m'.k.inits = false → Uses X u' i' m' b → X.H.SameFp b z ∧ X.H.obj b = true ∧ (X.H.Writes b → m'.k.brings = true) ∧ (m'.k.brings = true → Does X u' i' m' b) := fun c1 c2 c3 hk hb =>
    ⟨fun l => by rw [in_z, Exec.In, (hb.is hk).1, wd_eq c1 c2 c3], (hb.is hk).2⟩
  refine ⟨z, fun _ => in_z, ⟨⟨_, in_z.2 h0'⟩, wz, rz0, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change _ = (Mode.ring (count m.a) (parts m.a)).state 0 ∅
    rw [← fresh_word m.a n hn]
    simp [Exec.wv, hz, Exec.acc?]
  · intro a ha hl _
    by_cases hi : X.H.IsInit a
    · exact .inl ⟨hi, by rintro ⟨_, _, h⟩; rw [hz] at h; cases h⟩
    right
    rcases hits hi (.inl ha) hl with rfl | ⟨u', i', m', c1, c2, c3, c4, c5, c6⟩
    · exact .inl rfl
    · obtain ⟨-, -, d3, d4⟩ := fp_of c1 c2 c3 c5 c6
      exact .inr ⟨_, _, u', i', m', c1, c2, c3, c4, d3 ha, rfl, rfl, d4 (d3 ha)⟩
  · intro b hr ho hf hi
    right
    rcases hits hi (.inr ⟨hr, by simpa using ho⟩) ⟨_, (hf _).2 (in_z.2 h0'), in_z.2 h0'⟩ with rfl | ⟨u', i', m', c1, c2, c3, c4, c5, c6⟩
    · exact (rz0 hr).elim
    have hg := W.used c4 c5
    -- the way to an ordinary event of the step
    have own : ∀ {e0 k' z'}, X.H.ev e0 = .own u' (u', i') k' z' → X.H.tcgen05 e0 = false → X.H.BasePath z e0 := fun {e0 k' z'} h1 h2 => by
      obtain ⟨q, k, y, h3, h4, h5⟩ := W.opened h1 hg
      exact ((h5 v (hv1.trans c1.symm) (hv2.trans c2.symm)).2 hz a1 tz).trans (Run.path h3 h1 (.inl hg) (.inl h4) (.inl h2))
    have obj := (fp_of c1 c2 c3 c5 c6).2.1
    have sig : ∀ {e0 k' z'}, X.H.ev e0 = .own u' (u', i') k' z' → X.H.issueOf b = some e0 → X.H.BasePath z e0 → X.H.Cause z b := fun h1 h2 h3 =>
      .inr (.inr (.inr ⟨⟨_, _, _, _, _, hz⟩, obj, _, h2, BasePath.reach h3⟩))
    rcases c6 with c6 | ⟨b', w, hk', hb⟩
    · have c6' := c6
      obtain ⟨o', x', k'⟩ := m'
      cases k' with
      | init => cases c5
      | arr => obtain ⟨_, hb⟩ := c6; exact X.ha.base_cause (own hb (by simp [Exec.tcgen05, hb])) pz (proxy_own hb (by simp)) (by rw [address_own hz, address_own hb]; exact congrArg _ (wd_eq c1 c2 c3).symm)
      | hop => obtain ⟨_, hb⟩ := c6; exact X.ha.base_cause (own hb (by simp [Exec.tcgen05, hb])) pz (proxy_own hb (by simp)) (by rw [address_own hz, address_own hb]; exact congrArg _ (wd_eq c1 c2 c3).symm)
      | cp => obtain ⟨e0, _, h1, hb⟩ := c6; exact sig h1 (by simp [Exec.issueOf, hb]) (own h1 (by simp [Exec.tcgen05, h1, AsyncOp.tcgen05, AsyncOp.committed]))
      | com =>
        obtain ⟨e0, _, h1, hb⟩ := c6
        obtain ⟨g1, g2⟩ := Does.here c6'
        obtain ⟨j, f, f1, f2, hf⟩ := W.fenced c4 rfl g1.le g2
        obtain ⟨q, k, y, h3, h4, h5⟩ := W.opened hf f1
        obtain ⟨name, -, -, -, hro, -⟩ := id X.he
        have p1 : X.H.BasePath q f := CausalPo.base ⟨Prog.po_own hro h3 hf (.inl f1), by simp [Exec.allocator, h4], .inr (.inr (.inl (by simp [Exec.tcAfterFence, hf])))⟩
        have p2 : X.H.BasePath f e0 := CausalPo.base ⟨Prog.po_own hro hf h1 (.inl f2), by simp [Exec.allocator, Exec.acc?, hf], .inl (by simp [Exec.tcgen05, hf, h1, AsyncOp.tcgen05])⟩
        exact sig h1 (by simp [Exec.issueOf, hb]) ((((h5 v (hv1.trans c1.symm) (hv2.trans c2.symm)).2 hz a1 tz).trans p1).trans p2)
    · have tb : X.H.tcgen05 b = false := by simp [Exec.tcgen05, hb]
      have pb : X.H.proxy b = .generic := proxy_own hb (by simp)
      have p := own hb tb
      exact X.ha.base_cause p pz pb (by rw [address_own hz, address_own hb]; exact congrArg _ (wd_eq c1 c2 c3).symm)
  · rintro a ⟨_, _, u', i', m', c1, c2, c3, c4, c5, -, -, c6⟩
    exact (fp_of c1 c2 c3 (by cases hk : m'.k <;> rw [hk] at c5 <;> first | rfl | cases c5) (.inl c6)).1
  · rintro q ⟨_, u', i', m', b, c1, c2, c3, c4, c5, -, c6⟩
    exact (fp_of c1 c2 c3 (by rw [c5]; rfl) (.inl c6)).1
  · rintro a ⟨_, _, u', i', m', c1, c2, c3, c4, c5, -, -, c6⟩ b hr ho hf hi
    obtain ⟨s1, s2, -⟩ := fp_of c1 c2 c3 (by cases hk : m'.k <;> rw [hk] at c5 <;> first | rfl | cases c5) (.inl c6)
    rcases hits hi (.inr ⟨hr, by simpa using ho⟩) ⟨_, (hf _).2 (in_z.2 h0'), in_z.2 h0'⟩ with rfl | ⟨u'', i'', m'', d1, d2, d3, d4, d5, d6⟩
    · exact (rz0 hr).elim
    · exact .inr ⟨s2, (fp_of d1 d2 d3 d5 d6).2.1, fun l => (s1 l).trans (hf l).symm⟩

/-- **Every word of a block that is used has its beginning**, the elected thread's `mbarrier.init` before the first block barrier. -/
theorem begun : W.Begun := by
  rintro ⟨κ, c, x⟩ h
  obtain ⟨u, i, m, e, rfl, rfl, rfl, k4, k5, k6⟩ : ∃ u i m a, u.1 = κ ∧ u.2.1.val = c ∧ m.a = x ∧ W.Marks u i m ∧ m.k.inits = false ∧ Does X u i m a := by
    obtain ⟨a, ⟨n, p, u, i, m, h1, h2, h3, h4, h5, -, -, h6⟩ | ⟨n, u, i, m, b, h1, h2, h3, h4, h5, -, h6⟩⟩ := h
    · exact ⟨u, i, m, a, h1, h2, h3, h4, by cases hk : m.k <;> rw [hk] at h5 <;> first | rfl | (cases h5; done), h6⟩
    · exact ⟨u, i, m, a, h1, h2, h3, h4, by rw [h5]; rfl, h6⟩
  obtain ⟨i0, k0, y0, h0, -⟩ := k6.root
  exact (W.begun_at k4 k5 h0).imp fun _ => And.right

theorem Uses.root {u : Threads S} {i : Nat} {m : Mark} {b : X.E} (h : Uses X u i m b) : ∃ i0 k z, X.H.ev i0 = .own u (u, i) k z := by
  rcases h with h | ⟨_, _, -, h⟩
  · obtain ⟨i0, k, z, h, -⟩ := h.root; exact ⟨i0, k, z, h⟩
  · exact ⟨b, _, _, h⟩
theorem Uses.reads {u : Threads S} {i : Nat} {m : Mark} {b : X.E} (hk : m.k.inits = false) (h : Uses X u i m b) : X.H.Reads b := by
  rcases h with h | ⟨_, _, -, h⟩
  · obtain ⟨o', x', k'⟩ := m
    cases k' with
    | init => cases hk
    | arr => obtain ⟨_, h⟩ := h; simp [Exec.Reads, Exec.acc?, h, Op.reads]
    | hop => obtain ⟨_, h⟩ := h; simp [Exec.Reads, Exec.acc?, h, Op.reads]
    | com => obtain ⟨_, _, -, h⟩ := h; simp [Exec.Reads, Exec.acc?, h, Op.reads, Access.signal]
    | cp => obtain ⟨_, _, -, h⟩ := h; simp [Exec.Reads, Exec.acc?, h, Op.reads, Access.signal]
  · simp [Exec.Reads, Exec.acc?, h, Op.reads]

include W in
/-- **No race at the words** between two events that write or ask there: the word is made before every other use, and the others are operations of one object. -/
theorem apart {a b : X.E} (ia : ¬X.H.IsInit a) (ib : ¬X.H.IsInit b) {κ : Fin S.launches.length} {c o : Nat} (ho : 226304 ≤ o ∧ o < 226584) (la : X.H.In a (sm ⟨S, κ⟩ c o)) (lb : X.H.In b (sm ⟨S, κ⟩ c o))
    (ha : X.H.Writes a ∨ X.H.Reads a ∧ (X.H.obj a = true ∨ X.H.blocks a = true)) (hb : X.H.Writes b ∨ X.H.Reads b ∧ (X.H.obj b = true ∨ X.H.blocks b = true)) : a = b ∨ X.H.AtomicWith a b ∨ X.H.Cause a b ∨ X.H.Cause b a := by
  obtain ⟨u, i, m, c1, c2, c3, c4, c5, c6⟩ := W.touch ia ha ho la
  obtain ⟨u', i', m', d1, d2, d3, d4, d5, d6⟩ := W.touch ib hb ho lb
  have hκ := c1.trans d1.symm
  have hc := c2.trans d2.symm
  have hx : m.a = m'.a := word_one (W.marks_word u c3) (W.marks_word u' d3) ⟨c4, c5⟩ ⟨d4, d5⟩
  -- the init before another use
  have mid : ∀ {u u' : Threads S} {i i' : Nat} {m m' : Mark} {a b : X.E}, ¬X.H.IsInit a → ¬X.H.IsInit b → u.1 = u'.1 → u.2.1.val = u'.2.1.val → m.a = m'.a → W.Marks u i m → W.Marks u' i' m' → m.k.inits = true → m'.k.inits = false → Uses X u i m a → Uses X u' i' m' b →
      X.H.In a (sm ⟨S, κ⟩ c o) → X.H.In b (sm ⟨S, κ⟩ c o) → X.H.Cause a b := by
    intro u u' i i' m m' a b ia ib hκ hc hx h h' hk hk' ha hb la lb
    obtain ⟨i0, k0, y0, h0⟩ := hb.root
    obtain ⟨z, in_z, Z⟩ := W.begun_at h' hk' h0
    obtain ⟨n, h2, h3⟩ : ∃ n, X.H.ev a = .own u (u, i) 0 (.acc ⟨wd ⟨S, u.1⟩ u.2.1 m.a, .fresh n⟩) ∧ True := by
      rcases ha with ha | ⟨_, _, h1, -⟩
      · obtain ⟨o', x', k'⟩ := m
        cases k' <;> first | (cases hk; done) | (obtain ⟨_, ha⟩ := ha; exact ⟨_, ha, trivial⟩)
      · rw [h1] at hk; cases hk
    have in_b : ∀ l, X.H.In b l ↔ X.H.In z l := fun l => by rw [in_z, Exec.In, (hb.is hk').1]
    have wa : X.H.Writes a := by simp [Exec.Writes, Exec.acc?, h2, Op.writes]
    obtain rfl : a = z := by
      rcases Z.cover a wa ⟨_, la, (in_b _).1 lb⟩ (W.begun.rules.earlier X.ha a) with h1 | h1 | ⟨n, p, u1, i1, m1, -, -, -, h4, h5, -, -, h6⟩
      · exact (ia h1.1).elim
      · exact h1
      · rcases ha with ha | ⟨_, _, h1, -⟩
        · obtain ⟨rfl, rfl⟩ := Does.step_one ha h6
          obtain rfl := W.marks_one u h h4
          cases hh : m.k <;> rw [hh] at h5 hk <;> first | (cases h5; done) | cases hk
        · rw [h1] at hk; cases hk
    exact (Z.first b (hb.reads hk') (.inl (hb.is hk').2.1) in_b ib).resolve_left ia
  cases hk : m.k.inits <;> cases hk' : m'.k.inits
  · obtain ⟨e1, e2, -⟩ := c6.is hk
    obtain ⟨g1, g2, -⟩ := d6.is hk'
    exact .inr (.inl (.inr ⟨e2, g2, fun l => by unfold Exec.In; rw [e1, g1, wd_eq hκ hc hx]⟩))
  · exact .inr (.inr (.inr (mid ib ia hκ.symm hc.symm hx.symm d3 c3 hk' hk d6 c6 lb la)))
  · exact .inr (.inr (.inl (mid ia ib hκ hc hx c3 d3 hk hk' c6 d6 la lb)))
  · left
    obtain ⟨-, e2, e3, -, -⟩ := W.made c3 hk
    obtain ⟨-, g2, g3, -, g5⟩ := W.made d3 hk'
    obtain rfl : u = u' := W.maker_one hκ hc (by rw [e2, g2, hx]) e3 g3
    obtain rfl := g5 c3 hk hx
    obtain rfl := W.marks_one u c3 d3
    rcases c6 with c6 | ⟨_, _, c6, -⟩ <;> rcases d6 with d6 | ⟨_, _, d6, -⟩
    · exact W.does_one u c3 c6 d6
    · rw [d6] at hk; cases hk
    · rw [c6] at hk; cases hk
    · rw [c6] at hk; cases hk
end Ways
end Lachesis.MegaMhc
#print axioms Lachesis.MegaMhc.Ways.begun
#print axioms Lachesis.MegaMhc.Ways.apart
#print axioms Lachesis.MegaMhc.Ways.opened
