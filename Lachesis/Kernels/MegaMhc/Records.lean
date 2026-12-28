import Kernels.MegaMhc.Uses
import Kernels.MegaMhc.Beacons

/-! # What event an access is

`Place.Rec` is the record of a step whose item has the place, for the lines that hand work to a unit; `Ways.Use.unit` and `Ways.Use.own` are the event of an access, as causality asks: a unit's access and its issue, or a plain load or store of the thread. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

/-- The access names a cell. -/
def Cellular (k : Job) (st : List (Ev Loc)) (n : Nat) (b : Access Loc Empty .thread) : Prop := st[n]? = some (.acc b) ∧ ∃ c q j, MegaMhc.cl k c q j ∈ b.fp
/-- All that the record does at a cell is a grant (`al`) or a free, by lane 0, one at a stage. -/
def Serves (k : Job) (t : Thread k) (al : Bool) (r : StepOut Loc) : Prop := r.unit = [] ∧ ∀ st ∈ r.own, ∀ n b, Cellular k st n b →
  t.2.val % 32 = 0 ∧ (∃ u use v, b.op = .rmw .weak u use v ∧ if al then ∃ x y, u = .alloc x y else ∃ x y z, u = .dealloc x y z) ∧ (∀ l ∈ b.fp, ∃ q j, l = MegaMhc.cl k t.1 q j) ∧ ∀ n' b', Cellular k st n' b' → n = n'

/-- **The record of a step at a place**, where a unit does the work. A copy into the array puts each byte of its box there: the buffer's, or zero where the box has none. -/
def Place.Rec (t : Thread k) (w d B : Nat) (r : StepOut Loc) : Place → Prop
  | .fill b o q a => ∃ v w, r = tileRec (((List.range b.box).filterMap (b.at k.rows (a.coords t.1.val d))).map (MegaMhc.gl k b)) (((List.range b.box).filter fun u => (b.at k.rows (a.coords t.1.val d) u).isSome).map fun u => MegaMhc.sm k t.1 (put b o u)) (mb k t.1 q)
      (((List.range b.box).filter fun u => (b.at k.rows (a.coords t.1.val d) u).isNone).map fun u => MegaMhc.sm k t.1 (put b o u)) b.box v w
  | .save .. => ∃ ls ld v, r = storeRec ls ld v
  | .mma q r' o x acc => ∃ (u : Nat → Val) (V : Nat), r = ⟨[[.issue (.mma (B + 128 + 24 * q) (64, 24) false)]],
        [[⟨rowsOf k t.1 0 (B + 8 * r') 8, .read .weak (.feed .tmem) (u 0)⟩, ⟨(List.range 768).map fun v => MegaMhc.sm k t.1 (put .fn o (x + 128 * (v / 32) + v % 32)), .read .weak (.feed .src) (u 1)⟩] ++
          (if acc then [⟨rowsOf k t.1 0 (B + 128 + 24 * q) 24, .read .weak (.feed .acc) (u 2)⟩] else []) ++ [⟨rowsOf k t.1 0 (B + 128 + 24 * q) 24, .write .weak V⟩]]⟩
  | .tcSt m => ∃ (ys : List Nat) (r0 : StepOut Loc), ys.length = 16 ∧ (∀ wr l, r0.Hits wr l → Plain k l) ∧ r = ⟨[.issue .tcSt] :: r0.own, [ys.zipIdx.map fun (y, j) => ⟨[cellOf k t (32 * (w % 4)) (B + 32 * m) j], .write .weak (y % 2 ^ 32)⟩]⟩
  | .tcLd q more => ∃ (n : Nat) (u : Nat → Val) (r0 : StepOut Loc), n = (if more then 4 else 8) ∧ (∀ wr l, r0.Hits wr l → Plain k l) ∧ r = ⟨[.issue .tcLd] :: r0.own, [(List.range n).map fun j => ⟨[cellOf k t (32 * (w % 4)) (B + 128 + 24 * q + if more then 16 else 0) j], .read .weak (.feed .tmem) (u j)⟩]⟩
  | .alloc => Serves k t true r
  | .dealloc => Serves k t false r
  | _ => True

section
variable {k : Job} {t : Thread k} (h : Setup k) {ρ : Valuation} {w L d B : Nat}

theorem not_cellular {n : Nat} {b : Access Loc Empty .thread} {st : List (Ev Loc)} (h : ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, ∀ c q j, l.2 ≠ .cell c q j) : ¬Cellular k st n b :=
  fun ⟨h1, _, _, _, h2⟩ => h b (List.mem_of_getElem? h1) _ h2 _ _ _ rfl
theorem met_serves {al : Bool} {s : State} {x : Nat} {ord : Bool} {ins : Offers} {u v : Val} {rest : List (List (Ev Loc))}
    (h : ∀ st ∈ rest, ∀ n b, Cellular k st n b → t.2.val % 32 = 0 ∧ (∃ u use v, b.op = .rmw .weak u use v ∧ if al then ∃ x y, u = .alloc x y else ∃ x y z, u = .dealloc x y z) ∧ (∀ l ∈ b.fp, ∃ q j, l = MegaMhc.cl k t.1 q j) ∧ ∀ n' b', Cellular k st n' b' → n = n') : Serves k t al ⟨met k t s x ord ins u v ++ rest, []⟩ := by
  refine ⟨rfl, fun st hst n b hc => ?_⟩
  rcases List.mem_append.1 hst with h1 | h1
  · refine (not_cellular (fun b hb => ?_) hc).elim
    simp only [met, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl <;> simp at hb <;> subst hb <;> simp [Job.own]
  · exact h st h1 n b hc
theorem missed_serves {al : Bool} {s : State} {x : Nat} {ins : Offers} : Serves k t al (missed k t s x ins) :=
  ⟨rfl, fun st hst n b hc => (not_cellular (fun b hb => by simp only [missed, List.mem_cons, List.not_mem_nil, or_false] at hst; rcases hst with rfl | rfl <;> simp at hb) hc).elim⟩
theorem cellular_one {b0 b : Access Loc Empty .thread} {n : Nat} (h : Cellular k [.acc b0] n b) : n = 0 ∧ b = b0 := by
  obtain ⟨h, -⟩ := h
  rcases n with _ | n <;> simp at h
  exact ⟨rfl, h.symm⟩

include h
theorem alloc_serves {a a1 : Src Nat} {s s' : State} {r : StepOut Loc} {o : Nat} (A : At (env k t) s (.alloc a a1) [1024 + o, 256] r s') (ho : o + 4 ≤ smBytes) (ha : o % 4 = 0) : Serves k t true r := by
  obtain ⟨-, ins, ⟨-, u, v, rest, rfl, rest', v', rfl, hg⟩ | ⟨-, rfl⟩⟩ := At.alloc h A ho ha
  · refine met_serves fun st hst n b hc => ?_
    rcases List.mem_append.1 hst with h1 | h1
    · split at hg
      · next h0 =>
        obtain ⟨b0, l, u0, v0, w0, hsp, -, -, rfl⟩ := hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl
        · obtain ⟨rfl, rfl⟩ := cellular_one hc; obtain ⟨-, _, _, _, h2⟩ := hc; simp [MegaMhc.cl, Job.own] at h2
        · obtain ⟨rfl, rfl⟩ := cellular_one hc; exact ⟨h0, ⟨_, _, _, rfl, ⟨_, _, rfl⟩⟩, h.span_cells hsp, fun _ _ h => (cellular_one h).1.symm⟩
        · refine (not_cellular (fun b hb => ?_) hc).elim
          simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb
          intro l hl; simp only [smw, List.mem_map] at hl; obtain ⟨_, -, rfl⟩ := hl; simp [MegaMhc.sm, Job.own]
        · refine (not_cellular (fun b hb => ?_) hc).elim
          simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb; simp [Job.own]
      · subst hg; cases h1
    · obtain rfl := List.mem_singleton.1 h1
      refine (not_cellular (fun b hb => ?_) hc).elim
      simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb; simp [Job.own]
  · exact missed_serves
theorem dealloc_serves {a a1 : Src Nat} {s s' : State} {r : StepOut Loc} {q : Nat} (A : At (env k t) s (.dealloc a a1) [q, 256] r s') (hb : q + 256 ≤ 512) : Serves k t false r := by
  obtain ⟨-, ins, ⟨-, u, v, rest, rfl, hg⟩ | ⟨-, rfl⟩⟩ := At.dealloc h A hb
  · refine met_serves fun st hst n b hc => ?_
    split at hg
    · next h0 =>
      obtain ⟨u0, v0, rfl⟩ := hg
      obtain rfl := List.mem_singleton.1 hst
      have key : ∀ {n b}, Cellular k [Ev.acc ⟨[k.own (.alloc t.1 1)], .rmw .weak (.dealloc 0 q 8) none u0⟩, .acc ⟨cols k t.1 q 256, .rmw .weak (.dealloc 0 q 8) none v0⟩] n b → n = 1 ∧ b = ⟨cols k t.1 q 256, .rmw .weak (.dealloc 0 q 8) none v0⟩ := by
        rintro (_ | _ | n) b ⟨h1, c, q, j, h2⟩ <;> simp at h1
        · subst h1; simp [MegaMhc.cl, Job.own] at h2
        · exact ⟨rfl, h1.symm⟩
      obtain ⟨rfl, rfl⟩ := key hc
      exact ⟨h0, ⟨_, _, _, rfl, ⟨_, _, _, rfl⟩⟩, fun l hl => by obtain ⟨q', -, hl⟩ := List.mem_flatMap.1 hl; obtain ⟨j', -, rfl⟩ := List.mem_map.1 hl; exact ⟨_, _, rfl⟩, fun _ _ h => (key h).1.symm⟩
    · subst hg; cases hst
  · exact missed_serves
theorem place_rec (n : Nums k t ρ w L d B) {s s' : State} {i : Instr Nat} {as : List Term} {r : StepOut Loc} (A : At (env k t) s i (as.map (Term.eval ρ)) r s') {p : Place} (hp : place i as = some p) : p.Rec t w d B r := by
  unfold place at hp
  split at hp
  · cases hp; trivial
  split at hp
  · cases hp; trivial
  · obtain ⟨⟨o, r0⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp; dsimp only at h2; split at h2 <;> cases h2; trivial
  · obtain ⟨⟨o, r0⟩, -, h2⟩ := Option.bind_eq_some_iff.1 hp; dsimp only at h2; split at h2 <;> cases h2; trivial
  · split at hp <;> cases hp; trivial
  · cases hp; trivial
  · cases hp
  · next hs =>
    split at hp
    · next x1 x2 x3 D a cs _ =>
      obtain ⟨⟨i', b⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hp
      obtain ⟨rfl, hb⟩ := tileOf_eq h1
      dsimp only at h2
      split at h2
      · next hc =>
        obtain ⟨x, hx, h3⟩ := Option.map_eq_some_iff.1 h2
        cases h3
        have hcs : x.terms ++ [Term.lit (lead (cs.getLastD (.lit 0)))] = cs := by simpa using List.find?_some hx
        have hx := List.mem_of_find?_eq_some hx
        rw [show lead (cs.getLastD (.lit 0)) = 1024 + (lead (cs.getLastD (.lit 0)) - 1024) by omega] at hcs
        rw [List.map_cons, List.map_cons, show (Term.lit D).eval ρ = 1024 + (D - 1024) by change D = _; omega] at A
        obtain ⟨g1, g2, g3⟩ := coords_ok (T := k.rows) (List.mem_of_getElem? hb) hx (h.cta t) n.split.2.1
        rw [← hcs, List.map_append, Box.eval n.block n.split.1 n.split.2.2.1 n.split.2.2.2 (h.cta t) n.split.2.1 hx] at A
        obtain ⟨v, z, e⟩ := At.load h hb A hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 g1 g2 g3
        exact ⟨v, z, e⟩
      · cases h2
    · next x1 x2 a D cs _ =>
      obtain ⟨⟨i', b⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hp
      obtain ⟨rfl, hb⟩ := tileOf_eq h1
      dsimp only at h2
      split at h2
      · next hc =>
        obtain ⟨x, hx, h3⟩ := Option.map_eq_some_iff.1 h2
        cases h3
        have hcs : x.terms = cs := by simpa using List.find?_some hx
        have hx := List.mem_of_find?_eq_some hx
        rw [List.map_cons, List.map_cons, show (Term.lit D).eval ρ = 1024 + (D - 1024) by change D = _; omega] at A
        obtain ⟨g1, g2, g3⟩ := coords_ok (T := k.rows) (List.mem_of_getElem? hb) hx (h.cta t) n.split.2.1
        rw [← hcs, Box.eval n.block n.split.1 n.split.2.2.1 n.split.2.2.2 (h.cta t) n.split.2.1 hx] at A
        obtain ⟨v, e⟩ := At.store h hb A hc.2.1 hc.2.2 g1 g2 g3
        exact ⟨_, _, v, e⟩
      · cases h2
    · dsimp only at hp
      split at hp
      · next hc =>
        rename_i D a y en _
        obtain ⟨q, hq, h2⟩ := Option.bind_eq_some_iff.1 hp
        obtain ⟨r, hr, h3⟩ := Option.map_eq_some_iff.1 h2
        cases h3
        have e1 : colD q = D := by simpa using List.find?_some hq
        have e2 : colA r = a := by simpa using List.find?_some hr
        replace hq := List.mem_range.1 (List.mem_of_find?_eq_some hq)
        replace hr := List.mem_range.1 (List.mem_of_find?_eq_some hr)
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
        obtain ⟨hy, hx, hx', ho⟩ := hc
        clear hp h2
        replace hy : y = 4611756662049472512 + _ / 16 := Term.lit.inj (Option.some.inj hy)
        generalize h4 : (16 * (y - 4611756662049472512) - 1024 - 163840) = z at *
        subst e1 e2
        simp only [List.map_cons, List.map_nil, show ∀ n, (Term.lit n).eval ρ = n from fun _ => rfl] at A
        rw [hy, colD_eval n hq, colA_eval n hr] at A
        have hB := n.base.2
        obtain ⟨u, V, e, -⟩ := At.mma h A (.inl rfl) (by omega) (by omega) (by omega) hx (by simp only [smBytes]; omega)
        refine ⟨u, V, e.trans ?_⟩
        by_cases he : en = 0 <;> simp [he]
      · cases hp
    · split at hp
      · next hx =>
        obtain ⟨m, hm, h1⟩ := Option.map_eq_some_iff.1 hp
        cases h1
        have hc := List.find?_some hm
        have hm := List.mem_range.1 (List.mem_of_find?_eq_some hm)
        rw [← of_decide_eq_true hc, List.map_cons, colS_eval n hm] at A
        have hB := n.base.2; have := n.lane.2; have := n.tid
        have hl := vals_length (vals_cons.1 A.args).2
        obtain ⟨r0, e, M⟩ := At.tcSt h A (by rw [hx]; exact ⟨⟨by omega, by omega⟩, by omega⟩)
        exact ⟨_, r0, hl.trans hx, fun _ _ H => (M.hits H).elim id fun ⟨_, _, h, _, h', _⟩ => (by rw [h] at h'; cases h'), e⟩
      · cases hp
    · split at hp
      · next hx =>
        obtain ⟨m, hm, h1⟩ := Option.map_eq_some_iff.1 hp
        cases h1
        have hc := List.find?_some hm
        have hm := List.mem_range.1 (List.mem_of_find?_eq_some hm)
        rw [← of_decide_eq_true hc, List.map_singleton, colL_eval n hm] at A
        have hB := n.base.2; have := n.lane.2; have := n.tid
        obtain ⟨u, _, r0, e, M⟩ := At.tcLd h A hx.2 (by rcases hx.1 with h | h <;> simp only [h] <;> exact ⟨⟨by omega, by omega⟩, by simp <;> omega⟩)
        refine ⟨_, u, r0, ?_, fun _ _ H => (M.hits H).elim id fun ⟨_, _, h, _, h', _⟩ => (by rw [h.1] at h'; cases h'), e⟩
        rcases hx.1 with h | h <;> simp [h]
      · cases hp
    · cases hp; exact alloc_serves h (o := 226584) A (by decide) (by decide)
    · cases hp
      have hB := n.base.2
      exact dealloc_serves h A (by change ρ 4 + 256 ≤ 512; rw [n.base.1]; exact hB)
    · cases hp
end

/-- The operation that the step at a place hands to a unit. -/
def Place.issue (B : Nat) : Place → Option AsyncOp
  | .fill .. => some .bulkMb
  | .save .. => some .bulkGroup
  | .mma q .. => some (.mma (B + 128 + 24 * q) (64, 24) false)
  | .tcSt _ => some .tcSt
  | .tcLd .. => some .tcLd
  | _ => none
/-- What an access `b` of that unit does. -/
def Place.Did (t : Thread k) (B : Nat) {R : Type} (b : Access Loc R .unit) : Place → Prop
  | .fill b' _ q _ => ((∀ l ∈ b.fp, ∃ o, l = MegaMhc.gl k b' o) ∧ ∃ v, b.op = .read .weak (.feed .src) v) ∨ (∃ s, b.op = .copy s) ∨ b.op = .write .weak 0 ∨ b.op.obj = true ∧ b.fp = mb k t.1 q
  | .save .. => (∃ v, b.op = .read .weak (.feed .src) v) ∨ ∃ s, b.op = .copy s
  | .mma q r _ _ acc => (b.fp = rowsOf k t.1 0 (B + 8 * r) 8 ∧ ∃ v, b.op = .read .weak (.feed .tmem) v) ∨ ((∀ l ∈ b.fp, ∃ o, l = MegaMhc.sm k t.1 o) ∧ ∃ v, b.op = .read .weak (.feed .src) v) ∨
      (acc = true ∧ b.fp = rowsOf k t.1 0 (B + 128 + 24 * q) 24 ∧ ∃ v, b.op = .read .weak (.feed .acc) v) ∨ b.fp = rowsOf k t.1 0 (B + 128 + 24 * q) 24 ∧ ∃ V, b.op = .write .weak V
  | .tcSt _ => ∃ V, b.op = .write .weak V
  | .tcLd .. => ∃ v, b.op = .read .weak (.feed .tmem) v
  | _ => True

set_option maxRecDepth 100000 in
theorem did_of {t : Thread k} {w d B : Nat} {r : StepOut Loc} {p : Place} (R : p.Rec t w d B r) {n j : Nat} {b0 : Access Loc Nat .unit} (hb : (r.unit[n]?).bind (·[j]?) = some b0) : p.Did t B b0 := by
  obtain ⟨us, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
  have h1 := List.mem_of_getElem? h1
  have h2 := List.mem_of_getElem? h2
  cases p with
  | fill =>
    obtain ⟨v, w, rfl⟩ := R
    simp only [tileRec, List.mem_singleton] at h1; subst h1
    rcases List.mem_append.1 h2 with h2 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl
      exacts [.inl ⟨fun l hl => let ⟨o, _, h⟩ := List.mem_map.1 hl; ⟨o, h.symm⟩, _, rfl⟩, .inr (.inl ⟨_, rfl⟩), .inr (.inr (.inr ⟨rfl, rfl⟩))]
    · split at h2
      · cases h2
      · rw [List.mem_singleton] at h2; subst h2; exact .inr (.inr (.inl rfl))
  | save =>
    obtain ⟨ls, ld, v, rfl⟩ := R
    simp only [storeRec, List.mem_singleton] at h1; subst h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
  | mma q r' o x acc =>
    obtain ⟨u, V, rfl⟩ := R
    simp only [List.mem_singleton] at h1; subst h1
    simp only [Place.Did]
    generalize List.range 768 = L at h2
    generalize rowsOf k t.1 0 (B + 8 * r') 8 = rA at *
    generalize rowsOf k t.1 0 (B + 128 + 24 * q) 24 = rD at *
    rcases List.mem_append.1 h2 with h2 | h2
    · rcases List.mem_append.1 h2 with h2 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact .inl ⟨rfl, _, rfl⟩
        · have h8 : ∀ l ∈ L.map fun v => MegaMhc.sm k t.1 (put .fn o (x + 128 * (v / 32) + v % 32)), ∃ o, l = MegaMhc.sm k t.1 o := fun l hl => by
            obtain ⟨v, -, e⟩ := List.mem_map.1 hl; exact ⟨_, e.symm⟩
          generalize (L.map fun v => MegaMhc.sm k t.1 (put .fn o (x + 128 * (v / 32) + v % 32))) = M at h8 ⊢
          exact .inr (.inl ⟨h8, _, rfl⟩)
      · split at h2
        · next h => rw [List.mem_singleton] at h2; subst h2; exact .inr (.inr (.inl ⟨h, rfl, _, rfl⟩))
        · cases h2
    · rw [List.mem_singleton] at h2; subst h2; exact .inr (.inr (.inr ⟨rfl, _, rfl⟩))
  | tcSt =>
    obtain ⟨ys, r0, -, -, rfl⟩ := R
    simp only [List.mem_singleton] at h1; subst h1
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h2; exact ⟨_, rfl⟩
  | tcLd =>
    obtain ⟨n, u, r0, -, -, rfl⟩ := R
    simp only [List.mem_singleton] at h1; subst h1
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h2; exact ⟨_, rfl⟩
  | _ => trivial

variable {S : Launches} {X : Run S} {W : Ways X}

/-- The record of an access' step. -/
theorem Ways.Use.record {e : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr : Bool} (U : W.Use e u j x it p wr) : ∃ r, (X.all u)[W.base u j + it.o]? = some r ∧ p.Rec (k := ⟨S, u.1⟩) u.2 (W.who u).w x.2.d (W.who u).base r := by
  obtain ⟨i0, k0, z0, h0⟩ : ∃ i0 k0 z0, X.H.ev i0 = .own u (u, W.base u j + it.o) k0 z0 := by
    rcases U.step with ⟨k, z, h⟩ | ⟨i, _, z, -, h⟩
    exacts [⟨_, _, _, h⟩, ⟨_, _, _, h⟩]
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h0
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have ho : it.on = none := by
    have hp := U.place
    unfold Item.place at hp; cases h : it.on with
    | none => rfl
    | some => simp [h] at hp
  have K := W.leg u U.tag (m := it.o) (by omega) (W.paid u _ hi.le (Run.here h0))
  have A := (K.item it U.item le_rfl hi).at_ (W.coded u) ((W.tape u).next hr) ho
  have hp := U.place
  refine ⟨r, hr, ?_⟩
  have n := W.nums U.tag U.who
  rw [W.isW u]
  exact place_rec (X.setup u.1) n A (by unfold Item.place at hp; simpa [ho] using hp)

/-- An access of a unit: its issue, and what it does. -/
theorem Ways.Use.given {e i0 : X.E} {b : Access Loc X.E .unit} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr : Bool} (U : W.Use e u j x it p wr) {c : AsyncOp} (hc : p.issue (W.who u).base = some c) (h : X.H.ev e = .unit i0 b) :
    X.H.ev i0 = .own u (u, W.base u j + it.o) 0 (.issue c) ∧ p.Did (k := ⟨S, u.1⟩) u.2 (W.who u).base b := by
  obtain ⟨r, hr, R⟩ := U.record
  obtain ⟨z, h0⟩ : ∃ z, X.H.ev i0 = .own u (u, W.base u j + it.o) 0 z := by
    rcases U.step with ⟨k, z, h'⟩ | ⟨i, _, z, h', h0⟩
    · rw [h] at h'; cases h'
    · rw [h] at h'; cases h'; exact ⟨z, h0⟩
  obtain ⟨u', i, n, j', r', b0, z', name, h1, h2, h3, h4, h5, -⟩ := Run.unit_pos h
  rw [h0] at h3
  injection h3 with h3 h6 _ h7
  subst h3 h7
  cases h6
  obtain rfl := Option.some.inj (hr.symm.trans h1)
  have D := did_of R h2
  refine ⟨?_, ?_⟩
  · have : z = .issue c := by
      obtain ⟨st, h7, h8⟩ := Option.bind_eq_some_iff.1 h4
      cases p <;> simp only [Place.issue, reduceCtorEq, Option.some.injEq] at hc <;> subst hc
      · obtain ⟨_, _, rfl⟩ := R; simp [tileRec] at h7; subst h7; exact List.mem_singleton.1 (List.mem_of_getElem? h8)
      · obtain ⟨_, _, _, rfl⟩ := R; simp [storeRec] at h7; subst h7; exact List.mem_singleton.1 (List.mem_of_getElem? h8)
      · obtain ⟨_, _, rfl⟩ := R; simp at h7; subst h7; exact List.mem_singleton.1 (List.mem_of_getElem? h8)
      · obtain ⟨_, _, -, -, rfl⟩ := R; simp at h7; subst h7; exact List.mem_singleton.1 (List.mem_of_getElem? h8)
      · obtain ⟨_, _, _, -, -, rfl⟩ := R; simp at h7; subst h7; exact List.mem_singleton.1 (List.mem_of_getElem? h8)
    rw [← this]; exact h0
  · obtain ⟨fp, op⟩ := b
    obtain ⟨fp0, op0⟩ := b0
    injection h5 with h5 h6
    dsimp only at h5 h6; subst h5
    clear h h2
    cases p <;> simp only [Place.issue, reduceCtorEq] at hc <;> simp only [Place.Did] at D ⊢ <;> cases op <;> cases op0 <;> simp_all [Op.mapR, Op.obj]

/-- **The access of a unit**, and its issue. -/
theorem Ways.Use.unit {e : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr : Bool} (U : W.Use e u j x it p wr) {c : AsyncOp} (hc : p.issue (W.who u).base = some c) (hm : X.H.IsMemOp e) {l : Loc} (hl : X.H.In e l) (np : ∀ l', (sid S).byte l' = l → ¬Plain ⟨S, u.1⟩ l') :
    ∃ i0 b, X.H.ev e = .unit i0 b ∧ X.H.ev i0 = .own u (u, W.base u j + it.o) 0 (.issue c) ∧ p.Did (k := ⟨S, u.1⟩) u.2 (W.who u).base b := by
  obtain ⟨r, hr, R⟩ := U.record
  rcases U.step with ⟨k0, z, h⟩ | ⟨i0, b, z, h, h0⟩
  · exfalso
    obtain ⟨r', n, hr', hz⟩ := Run.own_pos h
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hz
    have h1 := List.mem_of_getElem? h1
    have h2 := List.mem_of_getElem? h2
    have acc : ∃ a, z = .acc a := by
      cases z with
      | acc a => exact ⟨a, rfl⟩
      | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at hm
    obtain ⟨a, rfl⟩ := acc
    unfold Exec.In at hl
    rw [Exec.fp_own h] at hl
    obtain ⟨l', hl', e'⟩ := List.mem_map.1 hl
    refine np l' e' ?_
    cases p <;> simp only [Place.issue, reduceCtorEq] at hc
    · obtain ⟨_, _, rfl⟩ := R; simp [tileRec] at h1; subst h1; simp at h2
    · obtain ⟨_, _, _, rfl⟩ := R; simp [storeRec] at h1; subst h1; simp at h2
    · obtain ⟨_, _, rfl⟩ := R; simp at h1; subst h1; simp at h2
    · obtain ⟨_, r0, -, hP, rfl⟩ := R
      rcases List.mem_cons.1 h1 with rfl | h1
      · simp at h2
      · exact hP _ l' (.inl ⟨st, h1, a, h2, hl', rfl⟩)
    · obtain ⟨_, _, r0, -, hP, rfl⟩ := R
      rcases List.mem_cons.1 h1 with rfl | h1
      · simp at h2
      · exact hP _ l' (.inl ⟨st, h1, a, h2, hl', rfl⟩)
  · exact ⟨i0, b, h, U.given hc h⟩

/-! ## Plain loads and stores -/

/-- A weak load, or a weak store of one register to the block's array. -/
def plainly : Instr Nat → Bool
  | .ld .weak .. | .st .weak (.sp .shared) _ _ [_] => true
  | _ => false
/-- What it makes. -/
def Plainly {R : Type} (st : Bool) (b : Op R .thread) : Prop := st = false ∧ (∃ v, b = .read .weak .ret v) ∨ st = true ∧ ∃ V, b = .write .weak V

theorem At.plainly {L : Type} [DecidableEq L] {e : Env Nat L} {s s' : State} {i : Instr Nat} {ns : List Nat} {r : StepOut L} (A : At e s i ns r s') (hi : plainly i = true) : r.unit = [] ∧ ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → Plainly (stores i) b.op := by
  obtain ⟨g, hc, hg⟩ := A.here
  have key : ∀ {s0 : State} {r0 : StepOut L} {z : State}, s0.pc = s.pc → Valid e s0 r0 z → r0.unit = [] ∧ ∀ st ∈ r0.own, ∀ b, Ev.acc b ∈ st → Plainly (stores i) b.op := by
    intro s0 r0 z hp hv
    unfold Valid at hv
    rw [hp, hc] at hv
    rcases post_of_step hv with ⟨-, told, pick, h1⟩ | ⟨-, rfl, -⟩
    · cases i with
      | ld sem w' n ds a =>
        simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨v, h2, ls, h3, rfl, -⟩ := h1
        refine ⟨rfl, fun st hst b hb => ?_⟩
        rw [List.mem_singleton] at hst; subst hst
        obtain ⟨⟨fp, j⟩, h6, h7⟩ := List.mem_map.1 hb
        cases h7
        unfold MegaMhc.plainly at hi
        split at hi <;> first | (cases hi; done) | (rename_i he; cases he; done) | (rename_i he; cases he; exact .inl ⟨rfl, _, rfl⟩)
      | st sem w' n a xs =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨v, h2, ls, h3, ys, -, rfl, -⟩ := h1
        refine ⟨rfl, fun st hst b hb => ?_⟩
        rw [List.mem_singleton] at hst; subst hst
        obtain ⟨⟨fp, j⟩, h6, h7⟩ := List.mem_map.1 hb
        cases h7
        unfold MegaMhc.plainly at hi
        split at hi <;> first | (cases hi; done) | (rename_i he; cases he; done) | (rename_i he; cases he; exact .inr ⟨rfl, _, rfl⟩)
      | _ => cases hi
    · exact ⟨rfl, nofun⟩
  rcases A.next with hv | hv
  · exact key rfl hv
  · cases hv with
    | error => exact ⟨rfl, fun st hst b hb => by simp [StepOut.fail] at hst; subst hst; simp at hb⟩
    | @unset _ _ _ _ full _ _ _ hf does _ =>
      obtain ⟨h1, h2⟩ := key (s0 := { s with regs := full }) rfl does
      refine ⟨h1, fun st hst b hb => ?_⟩
      rcases List.mem_append.1 hst with h | h
      · exact h2 st h b hb
      · rw [List.mem_singleton] at h; subst h; simp at hb

/-- A store's step makes one access. -/
theorem At.sole {L : Type} [DecidableEq L] {e : Env Nat L} {s s' : State} {i : Instr Nat} {ns : List Nat} {r : StepOut L} (A : At e s i ns r s') (hi : MegaMhc.plainly i = true) (hs : stores i = true) {n m n' m' : Nat} {b b' : Access L Empty .thread}
    (h : (r.own[n]?).bind (·[m]?) = some (.acc b)) (h' : (r.own[n']?).bind (·[m']?) = some (.acc b')) : n = n' ∧ m = m' := by
  obtain ⟨g, hc, hg⟩ := A.here
  have key : ∀ {s0 : State} {r0 : StepOut L} {z : State}, s0.pc = s.pc → Valid e s0 r0 z → r0.own = [] ∨ ∃ l : List (Ev L), r0.own = [l] ∧ l.length ≤ 1 := by
    intro s0 r0 z hp hv
    unfold Valid at hv
    rw [hp, hc] at hv
    rcases post_of_step hv with ⟨-, told, pick, h1⟩ | ⟨-, rfl, -⟩
    · cases i with
      | st sem w' n a xs =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨v, h2, ls, h3, ys, h4, rfl, -⟩ := h1
        refine .inr ⟨_, rfl, ?_⟩
        unfold MegaMhc.plainly at hi
        split at hi <;> first | (cases hi; done) | (rename_i he; cases he; done) | skip
        rename_i he; cases he
        simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h4
        obtain ⟨_, -, _, rfl, rfl⟩ := h4
        simp only [List.length_map, List.length_zip, List.length_cons, List.length_nil]; omega
      | _ => first | (cases hi; done) | (cases hs; done)
    · exact .inl rfl
  have fin : ∀ {o : List (List (Ev L))}, (∃ l, o = [l] ∧ l.length ≤ 1) → ∀ {n m : Nat} {b}, (o[n]?).bind (·[m]?) = some b → n = 0 ∧ m = 0 := by
    rintro o ⟨l, rfl, hl⟩ n m b h
    obtain ⟨l', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have h3 := (List.getElem?_eq_some_iff.1 h1).1
    simp at h3; subst h3
    simp at h1; subst h1
    have := (List.getElem?_eq_some_iff.1 h2).1
    omega
  have both : (∀ {n m : Nat} {b}, (r.own[n]?).bind (·[m]?) = some (.acc b) → n = 0 ∧ m = 0) → n = n' ∧ m = m' := fun f => ⟨(f h).1.trans (f h').1.symm, (f h).2.trans (f h').2.symm⟩
  refine both fun {n m b} h => ?_
  rcases A.next with hv | hv
  · rcases key rfl hv with h1 | h1
    · rw [h1] at h; simp at h
    · exact fin h1 h
  · cases hv with
    | error =>
      obtain ⟨l', h1, h2⟩ := Option.bind_eq_some_iff.1 h
      have := List.mem_of_getElem? h1; simp [StepOut.fail] at this; subst this
      have := List.mem_of_getElem? h2; simp at this
    | @unset _ _ _ r1 full _ _ _ hf does _ =>
      obtain ⟨l', h1, h2⟩ := Option.bind_eq_some_iff.1 h
      unfold StepOut.fail at h1
      dsimp only at h1
      rw [List.getElem?_append] at h1
      split at h1
      · rcases key (s0 := { s with regs := full }) rfl does with h3 | h3
        · rw [h3] at h1; simp at h1
        · exact fin h3 (Option.bind_eq_some_iff.2 ⟨_, h1, h2⟩)
      · have := List.mem_of_getElem? h1; simp at this; subst this
        have := List.mem_of_getElem? h2; simp at this

set_option maxRecDepth 100000 in
private theorem data_all : (Tag.all.all fun t => t.log.items.all fun it => match it.place with | some (.sm _ n o _) => Nat.beq n 8 || Nat.beq o 226588 || plainly (lines it.pc).2 && (stores (lines it.pc).2 == (match it.place with | some (.sm st ..) => st | _ => false)) | _ => true) = true := by decide +kernel

/-- **An access by a plain load or store** is the thread's own. -/
theorem Ways.Use.own_of {e : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr st : Bool} (U : W.Use e u j x it p wr) (hc : MegaMhc.plainly (lines it.pc).2 = true ∧ stores (lines it.pc).2 = st) (hm : X.H.IsMemOp e) :
    ∃ k fp op, X.H.ev e = .own u (u, W.base u j + it.o) k (.acc ⟨fp, op⟩) ∧ Plainly st op := by
  obtain ⟨i0, k0, z0, h0⟩ : ∃ i0 k0 z0, X.H.ev i0 = .own u (u, W.base u j + it.o) k0 z0 := by
    rcases U.step with ⟨k, z, h⟩ | ⟨i, _, z, -, h⟩
    exacts [⟨_, _, _, h⟩, ⟨_, _, _, h⟩]
  obtain ⟨r, -, hr, -⟩ := Run.own_pos h0
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have ho : it.on = none := by
    have hp := U.place
    unfold Item.place at hp; cases h : it.on with
    | none => rfl
    | some => simp [h] at hp
  have K := W.leg u U.tag (m := it.o) (by omega) (W.paid u _ hi.le (Run.here h0))
  have A := (K.item it U.item le_rfl hi).at_ (W.coded u) ((W.tape u).next hr) ho
  obtain ⟨hu, hw⟩ := At.plainly A hc.1
  rw [hc.2] at hw
  rcases U.step with ⟨k, z, h⟩ | ⟨i, b, z, h, h'⟩
  · obtain ⟨r', m, hr', hz⟩ := Run.own_pos h
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    obtain ⟨l, h1, h2⟩ := Option.bind_eq_some_iff.1 hz
    cases z with
    | acc a => exact ⟨k, a.fp, a.op, h, hw l (List.mem_of_getElem? h1) a (List.mem_of_getElem? h2)⟩
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at hm
  · obtain ⟨u', i', m, j', r', b0, z', name, h1, h2, h3, -⟩ := Run.unit_pos h
    rw [h'] at h3
    injection h3 with h3 h6
    subst h3; cases h6
    obtain rfl := Option.some.inj (hr.symm.trans h1)
    rw [hu] at h2; simp at h2

theorem Ways.Use.own {e : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {wr st : Bool} {n o : Nat} {ρ : Rel} (U : W.Use e u j x it (.sm st n o ρ) wr) (hn : n ≠ 8) (ho : o ≠ 226588) (hm : X.H.IsMemOp e) :
    ∃ k fp op, X.H.ev e = .own u (u, W.base u j + it.o) k (.acc ⟨fp, op⟩) ∧ Plainly st op := by
  have hc := List.all_eq_true.1 (List.all_eq_true.1 data_all x.1 (Tag.mem_all _ (W.tag_ok u U.tag))) it U.item
  rw [U.place] at hc
  simp only [Bool.or_eq_true, Nat.beq_eq, hn, ho, false_or, Bool.and_eq_true, beq_iff_eq] at hc
  exact U.own_of hc hm

/-- **A store's step has no other access.** -/
theorem Ways.Use.own_one_of {e e' : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {wr : Bool} {n o : Nat} {ρ : Rel} (U : W.Use e u j x it (.sm true n o ρ) wr) (hc : MegaMhc.plainly (lines it.pc).2 = true ∧ stores (lines it.pc).2 = true) {k k' : Nat} {b b' : Access Loc Empty .thread}
    (h : X.H.ev e = .own u (u, W.base u j + it.o) k (.acc b)) (h' : X.H.ev e' = .own u (u, W.base u j + it.o) k' (.acc b')) : e = e' := by
  obtain ⟨name, hinj, h2⟩ := X.named
  obtain ⟨i1, n1, h3, h5, h4⟩ := Prog.own_name h2 h
  obtain ⟨i2, n2, h3', h5', h4'⟩ := Prog.own_name h2 h'
  cases h3; cases h3'
  obtain ⟨r, hr, h6⟩ := Option.bind_eq_some_iff.1 h4
  obtain ⟨r', hr', h6'⟩ := Option.bind_eq_some_iff.1 h4'
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have ho : it.on = none := by
    have hp := U.place
    unfold Item.place at hp; cases h : it.on with
    | none => rfl
    | some => simp [h] at hp
  have K := W.leg u U.tag (m := it.o) (by omega) (W.paid u _ hi.le (Run.here h))
  have A := (K.item it U.item le_rfl hi).at_ (W.coded u) ((W.tape u).next hr) ho
  obtain ⟨rfl, rfl⟩ := At.sole A hc.1 hc.2 h6 h6'
  exact hinj (h5.trans h5'.symm)
theorem Ways.Use.own_one {e e' : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {wr : Bool} {n o : Nat} {ρ : Rel} (U : W.Use e u j x it (.sm true n o ρ) wr) (hn : n ≠ 8) (ho : o ≠ 226588) {k k' : Nat} {b b' : Access Loc Empty .thread}
    (h : X.H.ev e = .own u (u, W.base u j + it.o) k (.acc b)) (h' : X.H.ev e' = .own u (u, W.base u j + it.o) k' (.acc b')) : e = e' := by
  have hc := List.all_eq_true.1 (List.all_eq_true.1 data_all x.1 (Tag.mem_all _ (W.tag_ok u U.tag))) it U.item
  rw [U.place] at hc
  simp only [Bool.or_eq_true, Nat.beq_eq, hn, ho, false_or, Bool.and_eq_true, beq_iff_eq] at hc
  exact U.own_one_of hc h h'
end Lachesis.MegaMhc
