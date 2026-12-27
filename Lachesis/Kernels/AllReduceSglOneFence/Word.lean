import Kernels.AllReduceSglOneFence.Bar
import Kernels.MegaMoeEightGpus.Ranks.Board

/-! # What a rank's word holds

Rank `q`'s word for block `c`: every rank adds one at each wait, thread `q` of rank `q` takes eight away. So the word holds the arrivals, less eight for each take, modulo `2 ^ 32` (`holds`). -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow Exec

namespace Hist
open Host (sender post mode base stop isSum Takes Arrives wordOf)
variable {S : Launches} {h : Hist S} {t u : S.Thread} {e e' a' : h.E} {a b k n m q c : Nat} {x y : Ev (Option Nat × Loc)}

/-- An event is one action's. -/
theorem At.is (he : h.At e t a k x) (he' : h.At e u b n y) : t = u ∧ a = b ∧ k = n ∧ x = y := by
  obtain ⟨rfl, p, rfl, rfl⟩ := Event.own.inj (he.ev.symm.trans he'.ev)
  refine ⟨rfl, ?_, rfl, rfl⟩
  have p : h.pos t a = h.pos t b := congrArg Prod.snd p
  obtain ⟨r, m1, -⟩ := he.act; obtain ⟨r', m2, -⟩ := he'.act
  rcases Nat.lt_trichotomy a b with lt | eq | lt
  · exact absurd ((h.prefix_ t).inc _ m1 _ m2 lt) (by change ¬h.pos t a < h.pos t b; omega)
  · exact eq
  · exact absurd ((h.prefix_ t).inc _ m2 _ m1 lt) (by change ¬h.pos t b < h.pos t a; omega)

/-- Slot `t` receives an arrival from its sender, or its thread takes or looks, in wait `k` of its launch. -/
def Arr (h : Hist S) (t : S.Thread) (k : Nat) (e : h.E) : Prop := k < 2 ∧ Arrives t ∧ ∃ v,
  h.At e (sender t k) (post t k) 0 (.acc ⟨wordOf t, .rmw (.strong (.relaxed, mode k) .sys) (.atom (.alu (.add 32)) [1] 4) none v⟩)
def Tk (h : Hist S) (t : S.Thread) (k : Nat) (e : h.E) : Prop := k < 2 ∧ Takes t ∧
  h.At e t (base k + 2) 0 (.acc ⟨wordOf t, .rmw (.strong (.acquire, .relaxed) .sys) (.atom (.alu (.add 32)) [4294967288] 4) (some .ret) ((h.o t (base k + 2)).1.own 0)⟩)
def Lk (h : Hist S) (t : S.Thread) (k : Nat) (e : h.E) : Prop := k < 2 ∧ Takes t ∧ ∃ v,
  h.At e t (base k + 3) 1 (.acc ⟨wordOf t, .read (.strong .acquire .sys) (.wait owed) v⟩)

/-- The thread's word is rank `q`'s for block `c`. -/
def On (t : S.Thread) (q c : Nat) : Prop := t.2.2.val = q ∧ t.2.1.val = c

/-- A change of the word. -/
def Step (h : Hist S) (q c : Nat) (e : h.E) : Prop := ∃ t k, On t q c ∧ (h.Arr t k e ∨ h.Tk t k e)

theorem base_inj {k n : Nat} (hk : k < 2) (hn : n < 2) (i j : Nat) (hi : i < 5) (hj : j < 5) (eq : base k + i = base n + j) : k = n ∧ i = j := by
  unfold Host.base far at eq
  split at eq <;> split at eq <;> omega

theorem Step.ev (hs : h.Step q c e) : ∃ t r o n bk v, (bk = none ∨ bk = some .ret) ∧ h.X.ev e = .own t r 0 (.acc ⟨word t.1 c q, .rmw (.strong o .sys) (.atom (.alu (.add 32)) [n] 4) bk v⟩) := by
  obtain ⟨t, k, ⟨rfl, rfl⟩, ⟨-, A, v, he⟩ | ⟨-, T, he⟩⟩ := hs
  · refine ⟨sender t k, (sender t k, h.pos (sender t k) (post t k)), (.relaxed, mode k), 1, none, v, .inl rfl, ?_⟩
    rw [Host.sender_launch]; exact he.ev
  · exact ⟨t, _, _, 4294967288, _, _, .inr rfl, he.ev⟩

theorem Step.fp (hs : h.Step q c e) : h.X.fp e = cell q c := by
  obtain ⟨t, k, ⟨rfl, rfl⟩, ⟨-, A, v, he⟩ | ⟨-, T, he⟩⟩ := hs
  · exact fp_slot he (Host.sender_launch t k) rfl A
  · exact fp_word he rfl T.arrives

theorem Step.writes (hs : h.Step q c e) : h.X.Writes e := by
  obtain ⟨_, _, _, _, _, _, -, he⟩ := hs.ev
  simp [Exec.Writes, acc?, he, Op.writes]
theorem Step.in_ (hs : h.Step q c e) {l} (hl : l ∈ cell q c) : h.X.In e l := by rw [In, hs.fp]; exact hl

theorem Step.adds (hs : h.Step q c e) : Exec.Adds h.X .sys (cell q c) (h.X.adding e) e := by
  have f := hs.fp
  obtain ⟨t, r, o, n, bk, v, hb, he⟩ := hs.ev
  exact ⟨_, _, _, _, _, _, _, by rw [he, adding, he]; rfl, hb, f⟩

theorem cell_space {l} (hl : l ∈ cell q c) : h.X.space l = .global := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
  rw [h.graph.space]; rfl

/-- The words' operations are strong at `.sys`, so any two are atomic with each other. -/
theorem word_strong {v w : S.Thread} {x y : Op Empty .thread} (he : h.At e t a k (.acc ⟨wordOf v, x⟩)) (he' : h.At e' u b n (.acc ⟨wordOf w, y⟩))
    (lv : t.1 = v.1) (lw : u.1 = w.1) (A : Arrives v) (B : Arrives w) (ot : On v q c) (ou : On w q c)
    (hx : x.scope? = some .sys) (hy : y.scope? = some .sys) : h.X.MorallyStrong e e' :=
  strong_of he.ev he'.ev hx hy (by rw [fp_slot he lv rfl A, fp_slot he' lw rfl B, ot.1, ot.2, ou.1, ou.2])
    (.inl ⟨rfl, rfl, fun eq => by
      subst u
      simp only [address_own he.ev, address_own he'.ev, Ev.fp, wordOf, ot.1, ot.2, ou.1, ou.2, ← congrArg Fin.val lv, ← congrArg Fin.val lw]⟩)

theorem Step.strong (hs : h.Step q c e) (hs' : h.Step q c e') : h.X.MorallyStrong e e' := by
  have f := hs.fp.trans hs'.fp.symm
  obtain ⟨t, r, o, n, bk, v, -, he⟩ := hs.ev
  obtain ⟨t', r', o', n', bk', v', -, he'⟩ := hs'.ev
  exact strong_of he he' rfl rfl f (.inl ⟨rfl, rfl, fun eq => by subst eq; simp [address, he, he', Ev.fp]⟩)

/-- Nothing else writes the word. -/
theorem word_writes {w : h.E} (hq : q < 8) {l} (hl : l ∈ cell q c) (hw : h.X.Writes w) (hin : h.X.In w l) : h.X.IsInit w ∨ h.Step q c w := by
  refine or_iff_not_imp_left.2 fun hi => ?_
  obtain ⟨t, a, k, x, he⟩ := (h.init_or_at w).resolve_left hi
  obtain ⟨i, hi4, rfl⟩ := List.mem_map.1 hl
  have hi4 := List.mem_range.1 hi4
  have ten := h.hc.tensors (t.1 / 24) (h.call_lt t.1) (t.1 % 8) (Nat.mod_lt _ (by decide))
  cases he.uses hin with
  | tile _ _ _ hm => omega
  | copy _ _ _ _ _ d =>
    exfalso
    unfold from_ to_ at d
    have t1 := (ten.1 _ (.head _)).1; have t2 := (ten.1 _ (.tail _ (.head _))).1
    rcases d with ⟨-, hm, -⟩ | ⟨-, hm, -⟩ <;> split at hm <;> omega
  | @word u d hm h1 h2 =>
    have on : On u q c := ⟨by omega, by omega⟩
    obtain ⟨j, hj, A, ⟨v, eq, rfl, rfl, rfl⟩ | ⟨rfl, T, ⟨v, rfl, rfl, rfl⟩ | ⟨rfl, ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩⟩⟩⟩ := d
    · subst t; exact ⟨u, j, on, .inl ⟨hj, A, v, he⟩⟩
    · refine ⟨t, j, on, .inr ⟨hj, T, ?_⟩⟩
      obtain ⟨r, m, st, hs, hx⟩ := he.script
      obtain rfl := unique m (Host.Line.mem _ _ (.take hj T) (by unfold Host.base; split <;> simp [far]))
      simp only [take, add, one, List.getElem?_cons_zero, Option.some.injEq] at hs
      subst hs
      rw [List.mem_singleton.1 hx] at he
      exact he
    all_goals simp [Writes, acc?, he.ev, Op.writes] at hw

open Classical in
theorem steps_finite (h : Hist S) (q c : Nat) : {e | h.Step q c e}.Finite := h.graph.finite_own fun _ hs => let ⟨t, r, _, _, _, _, _, he⟩ := hs.ev; ⟨t, r, _, _, he⟩
/-- All changes of the word; and those up to one of them. -/
noncomputable def steps (h : Hist S) (q c : Nat) : Finset h.E := (h.steps_finite q c).toFinset
theorem mem_steps : e ∈ h.steps q c ↔ h.Step q c e := by simp [steps]

theorem cell_init (hq : q < 8) (hc : c < 32) {w : h.E} {i : Nat} {l} (hi : (cell q c)[i]? = some l) (hw : h.X.IsInit w) (hl : h.X.In w l) : h.X.wv w = .num 0 := by
  obtain ⟨l', v, he⟩ := hw
  obtain rfl : l = l' := by simpa [In, Exec.fp, he] using hl
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hi)
  have hj := List.mem_range.1 hj
  have st := h.hc.still q hq c hc j hj
  simp only [wv, he, h.graph.initial_value he]
  change S.prog.init (none, .heap (8 + q) (128 * c + 4 + j)) = _
  simp only [Launches.prog]
  cases hv : S.init (8 + q) (128 * c + 4 + j) with
  | none => rw [hv] at st; cases st
  | some n =>
    rw [hv] at st
    have : n.val = 0 := by simpa using st
    simp [this]

/-- The word is counted: its changes are read-modify-writes of all four bytes, atomic with each other. -/
theorem counted (hq : q < 8) : h.X.CountedFp (cell q c) (h.steps q c) where
  ne := by simp [cell, bytes]
  writes w l hw hl hin := (word_writes hq hl hw hin).imp_right fun s => .inl (mem_steps.2 s)
  rmw a ha := by
    have s := mem_steps.1 ha
    have f := s.fp
    obtain ⟨t, r, o, n, bk, v, -, he⟩ := s.ev
    exact ⟨by simp [Exec.Reads, acc?, he, Op.reads], by simp [Exec.Writes, acc?, he, Op.writes], f, not_init_own he, h.ok.wv_rmw he fun v => by cases v <;> simp [Upd.eval]⟩
  atomic a ha b hb := ((mem_steps.1 ha).strong (mem_steps.1 hb)).atomic
  uniform := ⟨8, fun l hl => by rw [cell_space hl]; rfl⟩
  fit a ha m hm := by
    have w : ((cell q c).map fun l => (h.X.space l).bits).sum = 32 := by
      rw [width_sum (k := 8) fun l hl => by rw [cell_space hl]; rfl]; simp [cell, bytes]
    rw [w]
    obtain ⟨t, r, o, n, bk, v, -, he⟩ := (mem_steps.1 ha).ev
    simp only [wv, he, acc?, Op.rmw_mapR] at hm
    cases v with
    | num x =>
      simp only [Upd.eval, Option.getD_some, Val.num.injEq] at hm
      subst hm
      exact Nat.mod_lt _ (by decide)
    | _ => simp [Upd.eval] at hm

open Classical in
/-- **What a change of the word finds**: all before it, added up. -/
theorem holds (hq : q < 8) (hc : c < 32) : ∀ a ∈ h.steps q c, h.X.rv a = .num ((∑ b ∈ (h.steps q c).filter (h.X.co · a), h.X.adding b) % 2 ^ 32) := by
  have cn := h.counted (c := c) hq
  refine cn.count h.ok (P := fun s v => v = .num ((∑ b ∈ s, h.X.adding b) % 2 ^ 32)) ?_ ?_
  · intro a ha i
    have s := mem_steps.1 ha
    have rd := (cn.rmw a ha).1
    obtain ⟨x, hx, eq⟩ := rv_of_inits h.ok rd s.fp 0 (fun w l => i l w) (fun j l v w hl hw => by
      have := cell_init hq hc hl ⟨_, _, hw⟩ (by simp [In, Exec.fp, hw])
      simp only [wv, hw] at this
      simpa using this) fun l hl => by rw [cell_space hl]; rfl
    have lt := h.ok.rv_num_lt rd hx
    rw [s.fp, width_sum (k := 8) fun l hl => by rw [cell_space hl]; rfl] at lt
    have len : (cell q c).length = 4 := by simp [cell, bytes]
    rw [len] at lt eq
    have : x = 0 := by omega
    simp [hx, this]
  · intro a ha e
    have hn : a ∉ (h.steps q c).filter (h.X.co · a) := fun hm => h.ok.wf.co_irrefl a (Finset.mem_filter.1 hm).2
    have := (mem_steps.1 ha).adds.leaves e
    rw [this, Finset.sum_insert hn]
    simp [cell, bytes, Nat.add_comm]

open Classical in
/-- The changes of the word up to `s`. -/
noncomputable def upto (h : Hist S) (q c : Nat) (s : h.E) : Finset h.E := (h.steps q c).filter fun a => a = s ∨ h.X.co a s
theorem mem_upto : a' ∈ h.upto q c e ↔ h.Step q c a' ∧ (a' = e ∨ h.X.co a' e) := by simp [upto, mem_steps]

/-- What a change leaves: all up to it, added up. -/
theorem leaves (hq : q < 8) (hc : c < 32) (s : h.Step q c e) : h.X.wv e = .num ((∑ b ∈ h.upto q c e, h.X.adding b) % 2 ^ 32) := by
  classical
  have hn : e ∉ (h.steps q c).filter (h.X.co · e) := fun hm => h.ok.wf.co_irrefl e (Finset.mem_filter.1 hm).2
  have : h.upto q c e = insert e ((h.steps q c).filter (h.X.co · e)) := by
    ext a; simp only [upto, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨m, rfl | co⟩ <;> [exact .inl rfl; exact .inr ⟨m, co⟩]
    · rintro (rfl | ⟨m, co⟩) <;> [exact ⟨mem_steps.2 s, .inl rfl⟩; exact ⟨m, .inr co⟩]
  rw [s.adds.leaves (holds hq hc e (mem_steps.2 s)), this, Finset.sum_insert hn]
  simp [cell, bytes, Nat.add_comm]

end Hist
end Lachesis.AllReduceSglOneFence
