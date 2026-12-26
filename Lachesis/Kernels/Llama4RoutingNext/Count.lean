import Kernels.Llama4RoutingNext.Meet
import Proofs.Kit.Input

/-! # The count of active tokens that every thread loads

No thread writes the count's word, whatever count it loaded, so what each loads is the caller's number.
-/

namespace Lachesis.Llama4RoutingNext
open Front

/-! ## What a tree writes -/

section
variable (P : Fp → Prop)

def Item.Off : Item → Prop
  | .act (.st fp _) _ | .act (.atom fp _) _ => P fp
  | .act .. => True
  | .free R _ => ∀ f n, R f n → P f

/-- All that a tree writes is `P`. -/
def Tree.Off : Tree → Prop
  | .done => True
  | .act _ a k => (Item.act a []).Off P ∧ ∀ ans, (k ans).Off
  | .free _ R D k => (Item.free R D).Off P ∧ k.Off

variable {P}

theorem Tree.Off.run {A : Nat → List Nat} : ∀ {T : Tree} {p m : Nat}, T.Off P → ∀ x ∈ T.run A p m, x.item.Off P
  | .done, _, _, _, x, hx => by simp [Tree.run] at hx
  | .act σ a k, p, m, h, x, hx => by
    simp only [Tree.run, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := h.1; cases a <;> exact this
    · exact (h.2 _).run x hx
  | .free σ R D k, p, m, h, x, hx => by
    simp only [Tree.run, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact Tree.Off.run (T := k) h.2 x hx

theorem Tree.Off.ite {p : Prop} [Decidable p] {T T' : Tree} (h : p → T.Off P) (h' : T'.Off P) : (if p then T else T').Off P := by
  split
  · exact h (by assumption)
  · exact h'
end

variable {k : KLaunch} {d : KDecoded}

/-- No byte of the count's word. -/
def Free (k : KLaunch) (fp : Fp) : Prop := ∀ l ∈ fp, l ∉ word k .live 0

section
variable (h : Setup k d) (h0 : Arr.live.addr k ≠ 0)
include h h0

omit h h0 in
theorem sh_free {v : Var} {c i : Nat} : Free k (sh v c i) := by
  intro l hl hl'
  unfold sh at hl
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hl
  obtain ⟨j, -, e⟩ := mem_gl hl'
  obtain ⟨_, _, -, -, -, e⟩ := allocLoc_byte e
  cases e

theorem word_free {x : Arr} {i : Nat} {fp : Fp} (hw : Word k x i fp) (hx : x ≠ .live) (hi : i < x.len k) : Free k fp := by
  obtain ⟨hz, rfl⟩ := hw
  intro l hl hl'
  obtain ⟨j, hj, e⟩ := mem_gl hl
  obtain ⟨j', hj', e'⟩ := mem_gl hl'
  have e := KLaunch.allocLoc_inj e e'
  have := h.host.apart x .live hx hz h0
  have ll : Arr.live.len k = 1 := rfl
  unfold Apart at this; omega

variable {ac c t : Nat} (hac : ac ≤ tokens k)
include hac

theorem token_free {i : Nat} (hi : i < ac) (p : Option Nat) : (Item.free (TokenRegion k i p) noWords).Off (Free k) := by
  rintro f n (⟨hw, -⟩ | ⟨p', -, hp, hw | hw, -⟩)
  · exact word_free h h0 hw (by simp) (show i < tokens k by omega)
  · exact word_free h h0 hw (by simp) hp
  · exact word_free h h0 hw (by simp) hp

theorem ticks_free {it b : Nat} {K} (hK : ∀ x, (K x).Off (Free k)) : (ticks k ac c t it b K).Off (Free k) := by
  have one {j : Nat} {K} (hK : ∀ x, (K x).Off (Free k)) : (tick k ac c t it b j K).Off (Free k) := by
    unfold tick
    exact .ite (fun _ => ⟨trivial, fun _ => .ite (fun _ => ⟨sh_free, fun _ => hK _⟩) (hK _)⟩) (hK _)
  unfold ticks
  iterate 8 refine one fun _ => ?_
  exact hK _

theorem looks_free {it b : Nat} {x} {K : Tree} (hK : K.Off (Free k)) : (looks k ac c t it b x K).Off (Free k) := by
  have one {j : Nat} {x} {K : Tree} (hK : K.Off (Free k)) : (look k ac c t it b j x K).Off (Free k) := by
    unfold look
    split
    · rename_i hj
      exact .ite (fun _ => ⟨trivial, fun _ => ⟨token_free h h0 hac hj _, hK⟩⟩) ⟨token_free h h0 hac hj _, hK⟩
    · exact hK
  unfold looks
  iterate 8 refine one ?_
  exact hK

theorem loop_free : ∀ {n it : Nat}, (loop k ac c t n it).Off (Free k)
  | 0, _ => trivial
  | n + 1, it => by
    have hc : Arr.counts.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
    have hb {b : Nat} : (body k ac c t it b (loop k ac c t n (it + 1))).Off (Free k) := by
      have h2 {x} : (Tree.act (base it + 24) (.bar 2140) fun _ => looks k ac c t it b x (loop k ac c t n (it + 1))).Off (Free k) := ⟨trivial, fun _ => looks_free h h0 hac loop_free⟩
      have h1 : (Tree.act (base it + 2) (.bar 1344) fun _ => ticks k ac c t it b fun x => .act (base it + 19) (.bar 2124) fun _ => tally k c t it <| .act (base it + 24) (.bar 2140) fun _ => looks k ac c t it b x (loop k ac c t n (it + 1))).Off (Free k) := by
        refine ⟨trivial, fun _ => ticks_free h h0 hac fun x => ⟨trivial, fun _ => ?_⟩⟩
        unfold tally
        exact .ite (fun ht => ⟨trivial, fun _ => ⟨word_free h h0 (x := .counts) (i := experts k + t) ⟨hc, rfl⟩ (by simp) (show _ < 2 * experts k by omega), fun _ => ⟨trivial, fun _ => ⟨sh_free, fun _ => h2⟩⟩⟩⟩) h2
      unfold body clear
      exact .ite (fun _ => ⟨sh_free, fun _ => h1⟩) h1
    unfold loop
    refine .ite (fun _ => ?_) trivial
    unfold iter
    exact .ite (fun _ => hb) ⟨trivial, fun _ => hb⟩

theorem rest_free {w x tot off : Nat} : (rest k ac c t w x tot off).Off (Free k) := by
  have hl : (if t < experts k then .free 14 (TileRegion k c t x off) noWords (loop k ac c t (blocks ac) 0) else loop k ac c t (blocks ac) 0 : Tree).Off (Free k) := by
    refine .ite (fun _ => ⟨?_, loop_free h h0 hac⟩) (loop_free h h0 hac)
    rintro f n ⟨i, z, hz, ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨p, -, hp, hw, -⟩⟩
    · exact word_free h h0 hw (by simp) hz.most
    · exact word_free h h0 hw (by simp) hz.most
    · exact word_free h h0 hw (by simp) (hp.trans_le (Nat.mul_le_mul_right _ hz.most))
  refine ⟨trivial, fun _ => ?_⟩
  unfold totals
  refine .ite (fun _ => ⟨trivial, fun _ => .ite (fun _ => ⟨?_, hl⟩) hl⟩) hl
  rintro f n (⟨hw, -⟩ | ⟨hw, -⟩)
  · exact word_free h h0 hw (by simp) Nat.one_pos
  · exact word_free h h0 hw (by simp) Nat.one_pos

/-- **No thread writes the count**, whatever it took for it. -/
theorem thread_free : (thread k ac c t).Off (Free k) := by
  have hs {w x : Nat} : (sums k ac c t w x).Off (Free k) := by
    have hm {s0 s5 : Nat} : (middle k ac c t w x s0 s5).Off (Free k) :=
      ⟨trivial, fun _ => ⟨trivial, fun _ => .ite (fun _ => ⟨sh_free, fun _ => rest_free h h0 hac⟩) (rest_free h h0 hac)⟩⟩
    exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => .ite (fun _ => ⟨sh_free, fun _ => hm⟩) hm⟩⟩⟩⟩⟩
  exact ⟨trivial, fun _ => .ite (fun _ => ⟨trivial, fun _ => hs⟩) hs⟩
end

/-- What a record writes. -/
theorem Says.writes {P : Fp → Prop} {e : Env Reg Loc} {F : List Entry} {ph : Nat} {r : Rec} {last : Prop} {tg : Tag} {k' j : Nat} {fp : Fp} {o : Op Empty .thread} (hF : ∀ x ∈ F, x.item.Off P) (h : Says k e F ph r last tg)
    (hj : (r.own[k']?).bind (·[j]?) = some (.acc ⟨fp, o⟩)) (ho : o.writes = true) : P fp ∨ (∃ m, fp = [e.meet full m]) ∨ fp = [e.bar 0] := by
  have one {xs : List (Ev Loc)} (hr : r.own = [xs]) : .acc ⟨fp, o⟩ ∈ xs := by
    rw [hr] at hj
    rcases k' with _ | k'
    · exact List.mem_of_getElem? hj
    · simp at hj
  have meet {m site arg told} (hr : r = meetRec e m site arg told ∨ r = (meetRec e m site arg told).fail) : P fp ∨ (∃ m, fp = [e.meet full m]) ∨ fp = [e.bar 0] := by
    rcases hr with rfl | rfl <;> rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec, StepOut.fail] at hj <;> exact .inr (.inl ⟨_, hj.1.symm⟩)
  cases tg with
  | quiet =>
    obtain ⟨-, h | ⟨xs, h, hq⟩⟩ := h
    · simp [h] at hj
    · have := hq _ (one h)
      unfold QuietEv at this
      split at this
      · rename_i heq; cases heq; cases ho
      · rename_i heq; cases heq; cases ho
      · rename_i heq; cases heq
      · rename_i heq; cases heq
      · exact this.elim
  | free σ =>
    obtain ⟨x, hx, R, D, -, hR, -, -, xs, h, hst⟩ := h
    obtain ⟨fp', n, e', hf⟩ := hst _ (one h)
    cases e'
    have := hF x hx; rw [hR] at this
    exact .inl (this _ _ hf)
  | failed σ =>
    obtain ⟨x, hx, a, as, -, hR, -, hd, -⟩ := h
    cases hd with
    | off =>
      rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp at hj
    | lone => exact meet (.inr rfl)
  | did σ =>
    obtain ⟨x, hx, a, as, -, hR, -, hd⟩ := h
    have hx := hF x hx; rw [hR] at hx
    cases hd with
    | ld =>
      obtain ⟨z, -, e'⟩ := List.mem_map.1 (one rfl)
      cases e'; cases ho
    | st => cases List.mem_singleton.1 (one rfl); exact .inl hx
    | atom => cases List.mem_singleton.1 (one rfl); exact .inl hx
    | shfl => exact meet (.inl rfl)
    | elect => exact meet (.inl rfl)
    | bar =>
      rcases k' with _ | _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [barRec] at hj
      all_goals first | exact .inr (.inl ⟨_, hj.1.symm⟩) | exact .inr (.inr hj.1.symm)

variable {t : Thread k} {runs : Thread k → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop}


theorem range_four : List.range 4 = [0, 1, 2, 3] := rfl
theorem digits_four (a b c d : Nat) : a * 256 ^ 0 + (b * 256 ^ 1 + (c * 256 ^ 2 + (d * 256 ^ 3 + 0))) = a + 256 * (b + 256 * (c + 256 * d)) := by
  simp only [pow_succ, pow_zero]; omega
theorem digits_sum (g : Nat → Nat) : ((List.range 4).map fun j => g j * 256 ^ j).sum = g 0 + 256 * (g 1 + 256 * (g 2 + 256 * g 3)) := by
  rw [range_four, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil]
  exact digits_four _ _ _ _
theorem digits (a b c d : Nat) (h0 : a < 256) (h1 : b < 256) (h2 : c < 256) (h3 : d < 256) :
    (a + 256 * (b + 256 * (c + 256 * d))) / 256 ^ 0 % 256 = a ∧ (a + 256 * (b + 256 * (c + 256 * d))) / 256 ^ 1 % 256 = b ∧ (a + 256 * (b + 256 * (c + 256 * d))) / 256 ^ 2 % 256 = c ∧ (a + 256 * (b + 256 * (c + 256 * d))) / 256 ^ 3 % 256 = d ∧
      a + 256 * (b + 256 * (c + 256 * d)) < 2 ^ 32 := by
  have e (x y : Nat) (hx : x < 256) : (x + 256 * y) / 256 = y ∧ (x + 256 * y) % 256 = x := by omega
  obtain ⟨a1, a2⟩ := e a (b + 256 * (c + 256 * d)) h0
  obtain ⟨b1, b2⟩ := e b (c + 256 * d) h1
  obtain ⟨c1, c2⟩ := e c d h2
  refine ⟨by rw [Nat.pow_zero, Nat.div_one, a2], by rw [Nat.pow_one, a1, b2], by rw [Nat.pow_succ, Nat.pow_one, ← Nat.div_div_eq_div_mul, a1, b1, c2], ?_, by omega⟩
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, a1, b1, c1, Nat.mod_eq_of_lt h3]

/-- Four written bytes hold their word. -/
theorem word_holds (h : Setup k d) {q : Nat} (hw : k.Written q 4) : k.Holds q 4 (k.word q) ∧ k.word q < 2 ^ 32 := by
  obtain ⟨A, hA, h1, h2, hs⟩ := hw
  obtain ⟨B, hB⟩ : ∃ B, k.allocs.find? (fun A => A.base ≤ q ∧ q + 4 ≤ A.base + A.size) = some B :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨A, hA, by simp [h1, h2]⟩)
  have hBr := List.find?_some hB
  simp only [decide_eq_true_eq] at hBr
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hA
  obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hB)
  obtain rfl : b = a := by
    by_contra hne
    rcases h.admits.apart b a B A hb ha hne with h | h <;> omega
  rw [hb] at ha; cases ha
  choose! f hf using fun j hj => Option.isSome_iff_exists.1 (hs j hj)
  have e : k.word q = (f 0).val + 256 * ((f 1).val + 256 * ((f 2).val + 256 * (f 3).val)) := by
    unfold KLaunch.word
    rw [hB, Option.map_some, Option.getD_some]
    exact (congrArg List.sum (List.map_congr_left fun j hj => by rw [hf j (List.mem_range.1 hj), Option.map_some, Option.getD_some])).trans (digits_sum fun j => (f j).val)
  obtain ⟨d0, d1, d2, d3, d4⟩ := digits _ _ _ _ (f 0).isLt (f 1).isLt (f 2).isLt (f 3).isLt
  rw [← e] at d0 d1 d2 d3 d4
  refine ⟨⟨_, hA, h1, h2, fun j hj => ?_⟩, d4⟩
  rw [hf j hj, Option.map_some]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [d0]
  · rw [d1]
  · rw [d2]
  · rw [d3]

/-- The bytes of a range of a buffer, one by one. -/
theorem gl_spec (h : Setup k d) {q n a w : Nat} (hb : k.Buffer q n) (hq : q ≤ a) (hn : a + w ≤ q + n) : ∃ f : Nat → Loc, gl k a w = (List.range w).map f ∧ ∀ j < w, k.allocLoc 1 (a + j) = some (f j) := by
  obtain ⟨A, hA, hlo, hhi⟩ := hb
  obtain ⟨i, hidx⟩ := List.mem_iff_getElem?.1 hA
  have hdis := h.admits.apart
  have e : ∀ j < w, k.allocLoc 1 (a + j) = some (.heap i (a + j - A.base)) := fun j hj =>
    allocLoc_eq k hidx (by omega) (by omega) (Nat.mod_one _) Nat.one_pos fun b B hB hne => hdis b i B A hB hidx hne
  exact ⟨_, by rw [gl, mapM_some fun j hj => e j (List.mem_range.1 hj), Option.getD_some], e⟩

theorem word_spec (h : Setup k d) {x : Arr} (hx : x.addr k ≠ 0) {i : Nat} (hi : i < x.len k) : ∃ f : Nat → Loc, word k x i = (List.range 4).map f ∧ ∀ j < 4, k.allocLoc 1 (x.addr k + 4 * i + j) = some (f j) :=
  gl_spec h (h.host.arrays x hx).2 (by omega) (by omega)


theorem active_le (k : KLaunch) : active k ≤ tokens k := by unfold active; dsimp only; split_ifs <;> omega

/-- **What a thread loads for the count is the caller's number.** -/
theorem Ctx.told_count (a : Ctx k d runs runs G D) {i : Nat} {fp : Fp} {v : Val} {cw : Nat} (hl : Live G D t (i + 1)) (hr : (runs t)[i]? = some ⟨[[.acc ⟨fp, .nc v⟩]], []⟩) (hfp : fp = word k .live 0) (h0 : Arr.live.addr k ≠ 0)
    (hv : Loaded 4 v cw) : cw = k.word (Arr.live.addr k) := by
  classical
  choose z hz using a.run
  choose N A ts F' n s hN L _ using fun u => a.lane1 u (hz u)
  obtain ⟨F, H, hup, ha, ⟨r, hev⟩, hlive⟩ : ∃ (F : Type) (H : Exec (ids (Thread k) Nat Nat Loc) F), (k.prog d).ExecutesUpTo runs H ∧ H.Admitted ∧ (∃ r, H.ev r = .own t (t, i) 0 (.acc ⟨fp, .nc v⟩)) ∧
      ∀ w (u : Thread k) (j k' : Nat) y, H.ev w = .own u (u, j) k' y → Live G D u j := by
    obtain ⟨e, he⟩ := a.he.own_event (t := t) (i := i) (k := 0) (j := 0) (x := .acc ⟨fp, .nc v⟩) (by simp [ownAt, hr])
    rcases a.done with ⟨ha, hD⟩ | hh
    · exact ⟨_, G, a.he.upTo, ha, ⟨e, he⟩, fun _ _ _ _ _ _ e _ _ _ _ _ _ => hD e⟩
    obtain ⟨H, hp, ha, -⟩ := hh.2.2.2.2
    refine ⟨_, H, a.he.performs (a.he.before hh) hp, ha, ⟨⟨e, Live.isDone a.he hh hl he (.inl (Nat.lt_succ_self i))⟩, hp.own he⟩, fun w u j k' y hw e j' k'' x' he' hj _ => ?_⟩
    exact a.he.before hh e w.1 w.2 (Prog.po_own (by obtain ⟨_, _, _, _, hro, _⟩ := id a.he; exact hro) he' (hp.own_iff.1 hw) (.inl hj))
  obtain ⟨hw, hlt⟩ := word_holds a.set (a.set.host.live h0)
  obtain ⟨f, hf, hf'⟩ := word_spec a.set h0 (i := 0) (show 0 < Arr.live.len k from Nat.one_pos)
  have len : fp.length = 4 := by rw [hfp, hf]; simp
  have honly : ∀ w l, H.rf w l r → H.IsInit w := by
    intro w l hrf
    by_contra hi
    obtain ⟨hww, -, hwl, hrl⟩ := ha.wf.rf_wf w l r hrf
    obtain ⟨_, _, _, hn, -⟩ := id hup
    rcases Prog.name_cases hn (no_units a.set a.run) w with ⟨_, _, he⟩ | ⟨u, j, k', j', y, hname, hx, he⟩
    · exact hi ⟨_, _, he⟩
    obtain ⟨r', hri, hj⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨tg, htg⟩ := (L u).tag (reached a L (hlive _ _ _ _ _ he) (List.getElem?_eq_some_iff.1 hri).1)
    obtain ⟨r1, hr1, -, hs⟩ := (L u).tells htg
    obtain rfl := Option.some.inj (hri.symm.trans hr1)
    cases y with
    | acc x =>
      obtain ⟨fp', o⟩ := x
      have hwl : l ∈ fp' := by simpa [Exec.In, Exec.fp, he, Ev.fp] using hwl
      have hrl : l ∈ word k .live 0 := by rw [← hfp]; simpa [Exec.In, Exec.fp, hev, Ev.fp] using hrl
      obtain ⟨_, -, e⟩ := mem_gl hrl
      obtain ⟨_, _, -, -, -, rfl⟩ := allocLoc_byte e
      rcases hs.writes (P := Free k) (fun x hx => (thread_free a.set h0 (hN u)).run x hx) hj (by simpa [Exec.Writes, Exec.acc?, he] using hww) with h | ⟨m, rfl⟩ | rfl
      · exact h _ hwl hrl
      · rw [Warp.env_meet] at hwl; simp at hwl
      · rw [Warp.env_bar] at hwl; simp at hwl
    | _ => simp [Exec.Writes, Exec.acc?, he] at hww
  obtain ⟨y, rfl, hy⟩ := nc_holds hup ha a.set.admits hev (q := Arr.live.addr k) (a := k.word (Arr.live.addr k)) (fun j l hl => by
      rw [hfp, hf, List.getElem?_map, Option.map_eq_some_iff] at hl
      obtain ⟨j', hj, rfl⟩ := hl
      obtain ⟨hj', e⟩ := List.getElem?_eq_some_iff.1 hj
      simp at hj' e; subst e
      exact hf' j hj') (by rw [len]; exact hw) honly
  rw [len] at hy
  have : cw = y % 2 ^ (8 * 4) := hv
  rw [this]; omega

/-- **Every thread follows the tree of the count that the caller gave.** -/
theorem Ctx.lane (a : Ctx k d runs runs G D) (t : Thread k) {z : TState Reg} (hz : Run (env k d t) (env k d t).start (runs t) z) :
    ∃ A ts F' n s, Lane k d runs G D t (active k) A ts F' n s ∧ (n = (runs t).length → s = z) := by
  have e : active k = countOf k (k.word (Arr.live.addr k)) := by
    unfold active countOf
    split
    · rfl
    · rename_i h0
      rw [Nat.mod_eq_of_lt (word_holds a.set (a.set.host.live h0)).2]
  obtain ⟨n, s, hn, h | ⟨cw, ⟨A, ts, F', h⟩, j, fp, v, h1, h2, h3⟩⟩ := a.lane0 t hz
  · obtain ⟨A, ts, F', h⟩ := h (k.word (Arr.live.addr k)); exact ⟨A, ts, F', n, s, e ▸ h, hn⟩
  · obtain ⟨tg, htg⟩ := h.tag (show j < n by omega)
    obtain ⟨r, hr, -, hs⟩ := h.tells htg
    obtain rfl := Option.some.inj (h1.symm.trans hr)
    have hq : Arr.live.addr k ≠ 0 ∧ fp = word k .live 0 := by
      cases tg with
      | quiet =>
        obtain ⟨-, h | ⟨xs, h, hq⟩⟩ := hs
        · cases h
        · cases h; exact hq _ (.head _)
      | free σ =>
        obtain ⟨_, _, _, _, _, _, _, -, xs, h, hst⟩ := hs
        cases h; obtain ⟨_, _, e, -⟩ := hst _ (.head _); cases e
      | failed σ => obtain ⟨_, _, _, _, _, _, _, hd, -⟩ := hs; cases hd
      | did σ =>
        obtain ⟨_, _, _, _, _, _, _, hd⟩ := hs
        generalize hr' : (⟨[[.acc ⟨fp, .nc v⟩]], []⟩ : Rec) = r at hd
        cases hd with
        | ld =>
          simp only [StepOut.mk.injEq, List.cons.injEq, and_true] at hr'
          have hm : (Ev.acc ⟨fp, .nc v⟩ : Ev Loc) ∈ [(Ev.acc ⟨fp, .nc v⟩ : Ev Loc)] := .head _
          rw [hr'] at hm
          obtain ⟨_, -, e⟩ := List.mem_map.1 hm; cases e
        | _ => simp [meetRec, barRec] at hr'
    obtain rfl := a.told_count (h.live _ h2) h1 hq.2 hq.1 h3
    exact ⟨A, ts, F', n, s, e ▸ h, hn⟩

end Lachesis.Llama4RoutingNext
