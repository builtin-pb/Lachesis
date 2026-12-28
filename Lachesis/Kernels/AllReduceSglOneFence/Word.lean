import Kernels.AllReduceSglOneFence.Bar
import Kernels.MegaMoeEightGpus.Ranks.Board

/-! # What a rank's words hold

Word 0 of a rank is for all ranks: each adds one when its sum begins and one when it is done, and the rank takes 15 away. Word 1 is the rank's own: each of its 32 blocks adds one when it is done, and the rank takes 32 away. So a word holds what has been added less what has been taken, modulo `2 ^ 32` (`leaves`). -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow Exec

namespace Hist
open Host (pay due Sends Looks)
variable {S : Launches} {h : Hist S} {t u : S.Thread} {e e' a' : h.E} {a b k n m q c θ : Nat} {x y : Ev (Option Nat × Loc)}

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

/-- At label `a`, thread `t` adds `n` to word `c` of rank `q`. -/
def Adds (h : Hist S) (t : S.Thread) (a q c n : Nat) (e : h.E) : Prop := ∃ ord v, Sends t a q c ord n ∧
  h.At e t a 0 (.acc ⟨word t.1 q c, .rmw (.strong (.relaxed, ord) (reach c)) (.atom (.alu (.add 32)) [n] 4) none v⟩)
/-- A change of word `c` of rank `q`. -/
def Step (h : Hist S) (q c : Nat) (e : h.E) : Prop := ∃ t a n, h.Adds t a q c n e
/-- At label `a`, thread `t` goes on: word `c` of its rank is `θ` or more. -/
def Pass (h : Hist S) (t : S.Thread) (a c θ : Nat) (p : h.E) : Prop := Looks t a c θ ∧ ∃ v, h.At p t a 1 (.acc ⟨word t.1 (t.1.val % 8) c, .read (.strong .acquire (reach c)) (.wait (short θ)) v⟩)

theorem _root_.Lachesis.AllReduceSglOneFence.Host.Sends.mem {ord o} (H : Host S) (d : Sends t a q c ord n) : (a, add t.1 q c ord n (o a)) ∈ H.script t o := by
  refine Host.Line.mem _ _ (.add d) ?_
  have f : far = 2 ^ 40 := rfl
  cases d <;> (try unfold pay; split) <;> simp <;> omega
theorem _root_.Lachesis.AllReduceSglOneFence.Host.Looks.mem {o} (H : Host S) (d : Looks t a c θ) : (a, look t.1 (t.1.val % 8) c θ (o a)) ∈ H.script t o := by
  refine Host.Line.mem _ _ (.look d) ?_
  have f : far = 2 ^ 40 := rfl
  cases d <;> (try unfold pay; split) <;> simp <;> omega
theorem _root_.Lachesis.AllReduceSglOneFence.Host.Sends.own {ord} (d : Sends t a q c ord n) (hc : c ≠ 0) : t.1.val % 8 = q := by
  cases d <;> first | rfl | exact absurd rfl hc

theorem Step.ev (hs : h.Step q c e) : ∃ t : S.Thread, ∃ a o n v, (c ≠ 0 → t.1.val % 8 = q) ∧ q < 8 ∧ c < 2 ∧ h.At e t a 0 (.acc ⟨word t.1 q c, .rmw (.strong o (reach c)) (.atom (.alu (.add 32)) [n] 4) none v⟩) :=
  let ⟨t, a, n, _, v, d, he⟩ := hs; ⟨t, a, _, n, v, d.own, d.isSum.2.1, d.isSum.2.2, he⟩
theorem Step.fp (hs : h.Step q c e) : h.X.fp e = cell q c := by
  obtain ⟨_, _, _, _, _, -, hq, -, he⟩ := hs.ev
  exact fp_word he rfl hq
theorem Step.writes (hs : h.Step q c e) : h.X.Writes e := by
  obtain ⟨_, _, _, _, _, -, -, -, he⟩ := hs.ev
  simp [Exec.Writes, acc?, he.ev, Op.writes]
theorem Step.in_ (hs : h.Step q c e) {l} (hl : l ∈ cell q c) : h.X.In e l := by rw [In, hs.fp]; exact hl
theorem Step.adds (hs : h.Step q c e) : Exec.Adds h.X (reach c) (cell q c) (h.X.adding e) e := by
  have f := hs.fp
  obtain ⟨t, a, o, n, v, -, -, -, he⟩ := hs.ev
  exact ⟨_, _, _, _, _, _, _, by rw [adding, he.ev]; rfl, .inl rfl, f⟩

/-- A rank has its words at one place, whatever the launch. -/
theorem word_place (H : Host S) {κ κ' : Fin S.launches.length} (hq : q < 8) (same : κ.val % 8 = κ'.val % 8) : S.host.address (word κ q c) = S.host.address (word κ' q c) := by
  have one : ∀ κ : Fin S.launches.length, S.host.address (word κ q c) = some (H.C.words (κ % 8) q) := fun κ => by
    obtain ⟨⟨A, hA, eq, -⟩, -⟩ := H.alloc (κ := κ) (H.maps_word hq)
    have hA : S.launches[κ.val].ℓ.allocs[8 + q]? = some A := hA
    simp only [HostProgram.address, word, mem, List.range_succ_eq_map, List.map_cons, List.head?_cons, Option.map_some, Launches.host, Option.bind_some, List.getElem?_eq_getElem κ.isLt, hA, Option.elim_some, eq]
  rw [one, one, same]

/-- All that is done to a word is atomic with each other: word 0 is for everyone, and word 1 for its own rank, at one address. -/
theorem strong {x y : Op Empty .thread} (he : h.At e t a k (.acc ⟨word t.1 q c, x⟩)) (he' : h.At e' u b n (.acc ⟨word u.1 q c, y⟩)) (hq : q < 8)
    (ht : c ≠ 0 → t.1.val % 8 = q) (hu : c ≠ 0 → u.1.val % 8 = q) (hx : x.scope? = some (reach c)) (hy : y.scope? = some (reach c)) : h.X.MorallyStrong e e' := by
  refine strong_of he.ev he'.ev hx hy ((fp_word he rfl hq).trans (fp_word he' rfl hq).symm) ?_
  by_cases z : c = 0
  · have r : reach c = .sys := by simp [reach, z]
    exact .inl ⟨r, r, fun eq => by subst eq; rw [address_own he.ev, address_own he'.ev]; rfl⟩
  · have same := (ht z).trans (hu z).symm
    have dev : h.X.deviceOf e = h.X.deviceOf e' := by unfold deviceOf; rw [he.launchAt, he'.launchAt]; exact (h.device t).trans (same.trans (h.device u).symm)
    refine .inr ⟨?_, ?_, ?_⟩
    · simp [ScopeIncludes, scope?, he.ev, acc?, hx, reach, z, dev]
    · simp [ScopeIncludes, scope?, he'.ev, acc?, hy, reach, z, dev]
    · rw [address_own he.ev, address_own he'.ev]; exact word_place h.toHost hq same

theorem Step.strong (hs : h.Step q c e) (hs' : h.Step q c e') : h.X.MorallyStrong e e' := by
  obtain ⟨t, a, o, n, v, ht, hq, -, he⟩ := hs.ev
  obtain ⟨u, b, o', n', v', hu, -, -, he'⟩ := hs'.ev
  exact Hist.strong he he' hq ht hu rfl rfl

theorem cell_space {l} (hl : l ∈ cell q c) : h.X.space l = .global := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
  rw [h.graph.space]; rfl
/-- The first byte of a word. -/
theorem cell_zero : ((none, .heap (8 + q) (128 * c + 4 + 0)) : Option Nat × Loc) ∈ cell q c := List.mem_map.2 ⟨0, by simp, rfl⟩
theorem Step.overlap (hs : h.Step q c e) (hs' : h.Step q c e') : h.X.Overlap e e' := ⟨_, hs.in_ cell_zero, hs'.in_ cell_zero⟩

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
  | @word q' c' d hq' hm h1 h2 =>
    obtain rfl : q' = q := by omega
    obtain rfl : c' = c := by omega
    obtain ⟨ord, v, w, d, rfl, rfl⟩ | ⟨-, _, -, ⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩⟩ := d
    · exact ⟨t, a, _, _, _, d, he⟩
    all_goals simp [Writes, acc?, he.ev, Op.writes] at hw

open Classical in
theorem steps_finite (h : Hist S) (q c : Nat) : {e | h.Step q c e}.Finite := h.graph.finite_own fun _ hs => let ⟨_, _, _, _, _, _, _, _, he⟩ := hs.ev; ⟨_, _, _, _, he.ev⟩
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
    obtain ⟨_, _, _, _, _, -, -, -, he⟩ := s.ev
    have he := he.ev
    exact ⟨by simp [Exec.Reads, acc?, he, Op.reads], by simp [Exec.Writes, acc?, he, Op.writes], f, not_init_own he, h.ok.wv_rmw he fun v => by cases v <;> simp [Upd.eval]⟩
  atomic a ha b hb := ((mem_steps.1 ha).strong (mem_steps.1 hb)).atomic
  uniform := ⟨8, fun l hl => by rw [cell_space hl]; rfl⟩
  fit a ha m hm := by
    have w : ((cell q c).map fun l => (h.X.space l).bits).sum = 32 := by
      rw [width_sum (k := 8) fun l hl => by rw [cell_space hl]; rfl]; simp [cell, bytes]
    rw [w]
    obtain ⟨_, _, _, _, v, -, -, -, he⟩ := (mem_steps.1 ha).ev
    have he := he.ev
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
