import Kernels.GatedDelta.TruthStateAt

/-! # Where the stores and the edits of maps write -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

theorem bytes_global (s : Setup k d) (t : Thread k) {al m n : Nat} {ls : List Loc} (h : (env k d t).bytes (.sp .global) al m n = some ls) :
    ls = gl k n m := by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff, s.global] at h
  obtain ⟨_, -, h⟩ := h
  rw [gl, bytesAt, h]; rfl

theorem elems_global (s : Setup k d) (t : Thread k) {w m n : Nat} {ls : List (List Loc)} (h : (env k d t).elems (.sp .global) w m n = some ls) :
    ∀ fp ∈ ls, ∃ j < m, fp = gl k (n + j * w) w := by
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff, s.global] at h
  obtain ⟨_, -, h⟩ := h
  intro fp hfp
  obtain ⟨j, hj, h⟩ := mapM_mem h fp hfp
  exact ⟨j, List.mem_range.1 hj, by rw [gl, bytesAt, h]; rfl⟩

namespace History
variable {H : History k d} {t : Thread k} {n i : Nat} {r : Rec}

/-- What a line did not fail with is its step's. -/
theorem own_step (hr : (H.runs t)[i]? = some r) {m j : Nat} {b : Access Loc Empty .thread} (hb : (r.own[m]?).bind (·[j]?) = some (Ev.acc b))
    (hg : (line (H.st t i).pc).1 = none) : ∃ u v, Instr.step (env k d t) (H.st t i) u v (line (H.st t i).pc).2 = some (r, H.st t (i + 1)) := by
  have T := H.st_tape t
  have hc := T.fetch H.setup hr
  have hs := srcs_some (fun x => T.some_ H.setup hr (x := x)) (e := env k d t)
  have hn := T.next hr
  generalize line (H.st t i).pc = l at hg hc hs
  obtain ⟨g, a⟩ := l
  subst hg
  rcases hn with hv | hf
  · exact Flow.took hc rfl hv
  · rw [(hf.of_set hc hs).1] at hb
    rcases m with _ | m <;> rcases j with _ | j <;> simp at hb

theorem disp_val {e : Env Nat Loc} {s : State} {x v o : Nat} (hx : s.regs x = some v) (hv : v + o < 2 ^ 64) : s.val e (.disp x 64 (o : Nat)) = some (v + o) := by
  simp only [TState.val, hx]
  exact congrArg some (ofInt_nat (x := v + o) hv)

/-- **A global store** writes from its address on. -/
theorem st_in (hr : (H.runs t)[i]? = some r) {p w x o : Nat} {xs : List (Src Nat)} (hp : (H.st t i).pc = p) (hl : line p = (none, .st .weak (.sp .global) w (.disp x 64 o) xs)) {v : Nat}
    (hx : (H.st t i).regs x = some v) (hv : v + o < 2 ^ 64) {m j : Nat} {b : Access Loc Empty .thread} (hb : (r.own[m]?).bind (·[j]?) = some (Ev.acc b)) :
    ∃ e < xs.length, b.fp = gl k (v + o + e * w) w := by
  obtain ⟨u, z, h⟩ := own_step hr hb (by rw [hp, hl])
  rw [hp, hl] at h
  have ha : (H.st t i).val (env k d t) (.disp x 64 o) = some (v + o) := disp_val hx hv
  simp only [Instr.step, ha, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨ls, hls, ys, -, rfl, -⟩ := h
  obtain ⟨st, h1, h2⟩ := bind_getElem_mem hb
  have h1 := List.mem_of_getElem? h1
  have h2 := List.mem_of_getElem? h2
  rw [List.mem_singleton] at h1; subst h1
  obtain ⟨⟨l, y⟩, hz, e⟩ := List.mem_map.1 h2
  cases e
  exact elems_global H.setup t hls l (List.of_mem_zip hz).1

/-- **An edit of a map** writes the map's bytes. -/
theorem edit_in (hr : (H.runs t)[i]? = some r) {p x o : Nat} {f : MapField} {y : Src Nat} (hp : (H.st t i).pc = p) (hl : line p = (none, .tmapReplace (.sp .global) (.disp x 64 o) f y)) {v : Nat}
    (hx : (H.st t i).regs x = some v) (hv : v + o < 2 ^ 64) {m j : Nat} {b : Access Loc Empty .thread} (hb : (r.own[m]?).bind (·[j]?) = some (Ev.acc b)) :
    b.fp = gl k (v + o) 128 := by
  obtain ⟨u, z, h⟩ := own_step hr hb (by rw [hp, hl])
  rw [hp, hl] at h
  have ha : (H.st t i).val (env k d t) (.disp x 64 o) = some (v + o) := disp_val hx hv
  simp only [Instr.step, ha, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨ls, hls, ys, -, _, -, rfl, -⟩ := h
  obtain ⟨st, h1, h2⟩ := bind_getElem_mem hb
  have h1 := List.mem_of_getElem? h1
  have h2 := List.mem_of_getElem? h2
  rw [List.mem_singleton] at h1; subst h1
  rw [List.mem_singleton] at h2; cases h2
  exact bytes_global H.setup t hls

/-- The block's maps. -/
theorem known_work (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Known t n [(7345, work k t.1 3), (2303, work k t.1 0)] := by
  have s := H.setup
  have T := H.st_tape t
  have G := (((((((((((Known.nil (H := H) (t := t) (n := n)).own hn 1 t.1.val rfl rfl (by decide +kernel)).own hn 2 k.nctas rfl rfl (by decide +kernel)).own hn 3 1 rfl rfl (by decide +kernel)).own hn 5 0 rfl rfl (by decide +kernel)).own hn 6 0 rfl rfl (by decide +kernel)).par hn past 67 0 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 75 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 76 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2131 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2132 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2133 rfl (by decide +kernel) rfl (by decide +kernel)
  have one : ∀ {i}, i ≤ n → (H.st t i).pc < Site.length → inS [(75, 2224)] (H.st t i).pc = true → (H.st t i).regs 103 = some t.1.val :=
    T.hold H.setup (I := [(75, 2224)]) (X := [(74, 75)]) (by decide +kernel) [103] [] (by decide +kernel) hn (fun f => f 103 = some t.1.val)
      (fun h h1 => (h 103 (by simp)).trans h1) (fun h => by simp [inS] at h)
      (fun {i r} hi hr hx => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hx
        have hc := T.fetch H.setup hr
        rw [hx.1] at hc
        have hs := G.get hi.le hx.1 1 rfl (by decide +kernel)
        exact alu_step (o := .mov) (xs := [.reg 1]) (ns := [t.1.val]) (by rw [hx.1]; exact hc) rfl rfl (by simp [TState.val, hs]) (T.next hr))
  have G1 := G.add hn 2301 t.1.val rfl (.inl (by decide +kernel)) fun {i r} hi hr hd => by
    rw [show defsOf 2301 = [2134] by decide +kernel, List.mem_singleton] at hd
    have hc := T.fetch H.setup hr
    have hlt := T.lt H.setup hr
    rw [hd] at hc
    have h1 := one hi.le hlt (by rw [hd]; rfl)
    have h2 := G.get hi.le hd 2300 rfl (by decide +kernel)
    have h3 := G.get hi.le hd 104 rfl (by decide +kernel)
    refine (alu_step (o := .madLo 32) (xs := [.reg 2300, .reg 104, .reg 103]) (ns := [0, k.nctas, t.1.val]) (by rw [hd]; exact hc) rfl rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, h1, h2, h3]; rfl) (T.next hr)).trans (congrArg some ?_)
    have := s.cta t
    rw [a_mad, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have G2 := ((G1.alu hn 2135 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2136 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 6464 rfl (by decide +kernel) rfl (by decide +kernel)
  have b0 := (s.work_bounds t.1.isLt (j := 0) (by decide)).2.1
  have b3 := (s.work_bounds t.1.isLt (j := 3) (by decide)).2.1
  have b := s.below .work
  have e : AluOp.apply (.mulWide 32 true) [t.1.val, 512] = t.1.val * 512 := by
    have : ∀ x : Fin 148, AluOp.apply (.mulWide 32 true) [x.val, 512] = x.val * 512 := by decide +kernel
    exact this ⟨t.1.val, s.cta t⟩
  have e0 : AluOp.apply (.add 64) [Arr.work.addr k, AluOp.apply (.mulWide 32 true) [t.1.val, 512]] = work k t.1 0 := by
    rw [e, a_add]; unfold work at *; omega
  refine G2.pick 7345 rfl ?_ (G2.pick 2303 rfl e0 .nil)
  refine (congrArg (fun z => AluOp.apply (.add 64) [z, 384]) e0).trans ?_
  rw [a_add]; unfold work at *; omega

end History
end Lachesis.GatedDelta
