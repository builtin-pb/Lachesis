import Kernels.GatedDelta.JournalOfSteps
import Kernels.GatedDelta.BlockFair

/-! # A list of actions keeps to what is due -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- The waits and meetings of an action. -/
def Code.beats : Code → List Beat
  | .run .. => []
  | .op pc o => match o with
    | .wait x m _ => [.op (.wait x m)]
    | .bar x => [.bar x]
    | .regs => [.regs pc]
    | .alloc => [.take]
    | .relinquish => [.give]
    | .dealloc => [.free]
    | o => if o.meets = 0 then [] else [.meet]

/-- A beat of a role's loop: a plain meeting, a wait, or its own barrier `x`. -/
def Beat.inner (x : Option Bar) : Beat → Bool
  | .meet | .op _ | .back _ => true
  | .bar y => x == some y
  | _ => false

def Beat.inners (x : Option Bar) (bs : List Beat) : Prop := ∀ y ∈ bs, y.inner x = true

theorem Beat.inners.append {x : Option Bar} {as bs : List Beat} (h : inners x as) (h' : inners x bs) : inners x (as ++ bs) := fun y hy =>
  (List.mem_append.1 hy).elim (h y) (h' y)
theorem Beat.inners.cons {x : Option Bar} {b : Beat} {bs : List Beat} (h : b.inner x = true) (h' : inners x bs) : inners x (b :: bs) := fun y hy =>
  (List.mem_cons.1 hy).elim (· ▸ h) (h' y)
theorem Beat.inners.loop {x : Option Bar} {α : Type} {l : List α} {f : α → List Beat} (h : ∀ a ∈ l, inners x (f a)) : inners x (l.flatMap f) := fun y hy => by
  obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy; exact h a ha y hy
theorem Beat.inners.all {x : Option Bar} {bs : List Beat} (h : bs.all (inner x) = true) : inners x bs := List.all_eq_true.1 h

def Code.arrives : Code → Bool
  | .op _ (.arrive ..) => true
  | _ => false

/-- Has the warp met since its last wait? -/
def Code.met (b : Bool) : Code → Bool
  | .run .. => b
  | .op _ o => match o with
    | .wait .. => false
    | o => if o.meets = 0 then b else true

/-- An action of lane `l` that keeps off the mbarriers. Accesses to global memory are not among them. -/
noncomputable def Code.clear (l : Nat) (b : Bool) : Code → Bool
  | .run .. => true
  | .op pc o => match o with
    | .ld _ o _ | .st _ o _ => Nat.ble 1024 o
    | .gld .. | .gst .. | .fixed .. => false
    | .arrive x _ _ _ => (x.channel != .beta || x.back) && (x.channel != .value || !x.back || b)
    | .wait .. | .fence _ => true
    | .bar x => x != .start && Site.matrices pc == 0
    | .ldm _ o ds => Nat.ble ds.length (Site.matrices pc) && (Nat.ble (8 * Site.matrices pc) l || (o % 16 == 0 && Nat.ble 1024 o && Nat.ble (o + 16) smBytes))
    | .stm _ o ss => Nat.ble ss.length (Site.matrices pc) && (Nat.ble (8 * Site.matrices pc) l || (o % 16 == 0 && Nat.ble 1024 o && Nat.ble (o + 16) smBytes))
    | _ => Site.matrices pc == 0

noncomputable def Code.clears (l : Nat) : Bool → List Code → Bool
  | _, [] => true
  | b, a :: as => a.clear l b && clears l (a.met b) as

theorem Code.clears_more {l : Nat} : ∀ {as : List Code} {b : Bool}, clears l false as = true → clears l b as = true
  | [], _, _ => rfl
  | a :: as, false, h => h
  | a :: as, true, h => by
    simp only [clears, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ?_⟩
    · obtain ⟨h, -⟩ := h
      cases a with
      | run => rfl
      | op pc o => cases o <;> simp_all [clear]
    · have : ∃ b, a.met false = b ∧ (a.met true = b ∨ b = false) := by
        cases a with
        | run => exact ⟨_, rfl, .inr rfl⟩
        | op pc o => cases o <;> exact ⟨_, rfl, by simp [met, Op.meets]⟩
      obtain ⟨b, h1, h2⟩ := this
      rw [h1] at h
      rcases h2 with h2 | rfl
      · rw [h2]; exact h.2
      · exact clears_more h.2

theorem Code.clears_joined {l : Nat} : ∀ {as bs : List Code} {b : Bool}, clears l b as = true → clears l (as.foldl met b) bs = true → clears l b (as ++ bs) = true
  | [], _, _, _, h => h
  | a :: as, _, _, ha, h => by
    simp only [List.cons_append, clears, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, clears_joined ha.2 h⟩

theorem Code.clears_append {l : Nat} {as bs : List Code} {b : Bool} (ha : clears l b as = true) (h : clears l false bs = true) : clears l b (as ++ bs) = true :=
  clears_joined ha (clears_more h)

namespace Tree.Keeps
variable {s s' : Due} {q : Tree} {bs : List Beat} {b f : Bool} {pc : Nat}

theorem reads {ls : List (List Loc)} {check : Told → Pick → Prop} {next : Told → Pick → Tree} (h : ∀ fp ∈ ls, ∀ v, Aside t (.read .weak .ret v : _root_.Lachesis.Op Empty .thread) fp)
    (sub : ∀ u p, Keeps t s (next u p)) : Keeps t s (.ask (Tree.read ls check) next) := .quiet (Action.quiet_read h) sub

theorem records {g : Told → Rec} (h : ∀ u, (g u).unit = [] ∧ ∀ e ∈ (g u).own.flatten, Mild t e)
    (sub : Keeps t s q) : Keeps t s (Tree.record none g q) :=
  .quiet (Action.quiet_own fun _ u _ r hr => by rw [show r = _ from hr]; exact h u) fun _ _ => sub

theorem stores {w : Nat} {ls : List (List Loc)} {vs : List Nat} (h : ∀ fp ∈ ls, ∀ v, Aside t (.write .weak v : _root_.Lachesis.Op Empty .thread) fp) (sub : Keeps t s q) : Keeps t s (Tree.store w ls vs q) := by
  refine records (fun u => ⟨rfl, fun e he => ?_⟩) sub
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_map] at he
  obtain ⟨⟨a, v⟩, hm, rfl⟩ := he
  exact ⟨rfl, h a (List.of_mem_zip hm).1 _⟩

theorem calm_cells {b : Bool} {c w o n : Nat} (h : 1024 ≤ o) : ∀ l ∈ (cells c w o n).flatten, Calm b l := by
  intro l hl
  obtain ⟨x, hx, hl⟩ := List.mem_flatten.1 hl
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
  exact calm_sm (by omega)

theorem fenced {x : Fence} (sub : Keeps t s q) : Keeps t s (Tree.fence x q) := records (fun _ => by simp [Mild]) sub

theorem waits {x : MbWord} {m : Nat} (sub : Keeps t ⟨none, bs, false, f⟩ q) : Keeps t ⟨none, .op (.wait x m) :: bs, b, f⟩ (Tree.wait t.1 x m q) :=
  .ask .wait fun _ _ _ => sub

/-- An arrival of the thread itself. -/
theorem arrives {x : MbWord} {m p : Nat} (own : Protocol.signal (wp t) x p = none) (joined : Protocol.across (wp t) x.channel x.back p → b = true) (live : wp t < 8 → .bar .finish ∈ bs)
    (sub : Keeps t ⟨none, bs, b, f⟩ q) : Keeps t ⟨none, bs, b, f⟩ (Tree.arrive t.1 x m p q) :=
  .ask (.arrive ⟨rfl, rfl, fun ⟨_, e, _⟩ => by rw [own]; exact ⟨_, e⟩⟩ joined live (.inl rfl)) fun _ _ _ => sub

theorem calm_matrix (h : Setup k d) {w : Bool} {n : Nat} {tr : Bool} {ins : Offers} {ls : List (List Loc)} (hn : n ≤ Site.matrices pc)
    (site : ∀ q o, ins q = some o → o.site = pc) (rows : ∀ (q : Fin 32) o, ins q = some o → Rows q o)
    (hl : (env k d t).matrixCells 2 tr n ins = some ls) : ∀ l ∈ ls.flatten, Calm w l := by
  intro l hl'
  obtain ⟨fp, hf, hl'⟩ := List.mem_flatten.1 hl'
  rw [Env.matrixCells, Rename.flatMapM_eq] at hl
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hl
  obtain ⟨ys, hy, hf⟩ := List.mem_flatten.1 hf
  obtain ⟨m, hm, hy⟩ := mapM_mem hx _ hy
  obtain ⟨j, hj, hf⟩ := mapM_mem hy _ hf
  rw [List.mem_range] at hm hj
  have small := (env k d t).lane.isLt
  have coord : (matrixCoord (env k d t).lane 2 tr m j).1 < 8*n ∧ (matrixCoord (env k d t).lane 2 tr m j).2 < 16 ∧ (matrixCoord (env k d t).lane 2 tr m j).2 % 2 = 0 := by
    cases tr <;> simp only [matrixCoord, Bool.false_eq_true, ↓reduceIte] <;> omega
  revert coord hf
  generalize matrixCoord (env k d t).lane 2 tr m j = z
  obtain ⟨q, off⟩ := z
  intro hf coord
  dsimp only at hf coord
  split at hf
  · next lt =>
    obtain ⟨o, ho, hf⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨x, e, al, room, high⟩ := rows _ _ ho (by rw [site _ _ ho]; change q < _; omega)
    rw [e, adr_add, h.bytesOwn t (.inl rfl) (by omega) (by decide) (by omega) (by decide)] at hf
    cases hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl'
    exact calm_sm (by omega)
  · cases hf

/-- A load or store of matrix rows. -/
theorem matrix (h : Setup k d) {o n : Nat} {tr : Bool} {access : Told → List (List Loc) → List (Ev Loc)} {next : Told → Pick → Tree}
    {check : Told → Pick → Prop} (hn : n ≤ Site.matrices pc) (room : 8 * Site.matrices pc ≤ ln t ∨ (o % 16 = 0 ∧ 1024 ≤ o) ∧ o + 16 ≤ smBytes)
    (kind : ∀ u ls, ∀ e ∈ access u ls, ∃ a, e = .acc a ∧ (mild a.op = true ∧ (a.op.reads && a.op.writes) = false) ∧ ∀ l ∈ a.fp, l ∈ ls.flatten)
    (sub : ∀ u v, Keeps t ⟨none, bs, true, f⟩ (next u v)) :
    Keeps t ⟨none, .meet :: bs, b, f⟩ (.ask (Tree.matrix (env k d t) t pc (adr o) tr n access check) next) := by
  have quick : ∀ {u e}, e ∈ ([((env k d t).matrixCells 2 tr n u.ins).map (access u)].map Option.toList).flatten.flatten → ∃ a, e = .acc a ∧ (mild a.op = true ∧ (a.op.reads && a.op.writes) = false) ∧
      ∃ ls, (env k d t).matrixCells 2 tr n u.ins = some ls ∧ ∀ l ∈ a.fp, l ∈ ls.flatten := fun {u e} he => by
    cases hc : (env k d t).matrixCells 2 tr n u.ins with
    | none => simp [hc] at he
    | some ls =>
      simp only [hc, Option.map_some, List.map_cons, List.map_nil, Option.toList_some, List.flatten_cons, List.flatten_nil, List.append_nil] at he
      obtain ⟨a, e1, e2, e3⟩ := kind u ls e he
      exact ⟨a, e1, e2, ls, rfl, e3⟩
  refine .ask (.meet ⟨Action.gathers (b := .meet) (fun lt => ?_) (fun u p site e he => ?_) (fun u p x he hb => ?_), trivial⟩) fun u p _ => sub u p
  · obtain ⟨⟨h1, h2⟩, h3⟩ := room.resolve_left (by simpa using lt)
    exact ⟨o, rfl, h1, h3, h2⟩
  · obtain ⟨a, rfl, ht, ls, hc, hl⟩ := quick (by simpa using he)
    exact ⟨by simp, fun rows => .inr ⟨ht.1, .inl ⟨ht.2, fun l hl' => calm_matrix h hn site rows hc l (hl l hl')⟩⟩⟩
  · obtain ⟨a, e, ht, -⟩ := quick (by simpa using he)
    cases e
    rw [(mild_facts ht.1).1] at hb; cases hb

/-- Tensor Memory. -/
theorem transfers {a : Nat} {op : AsyncOp} {accesses : Told → List (Access Loc Nat .unit)} {check : Told → Pick → Prop} {next : Told → Pick → Tree}
    (hm : Site.matrices pc = 0) (h : ∀ u, ∀ x ∈ accesses u, GatedDelta.Quiet t x) (sub : ∀ u v, Keeps t ⟨none, bs, true, f⟩ (next u v)) :
    Keeps t ⟨none, .meet :: bs, b, f⟩ (.ask (Tree.transfer t pc a op accesses check) next) := by
  have M : (Tree.meeting t pc a false (ArgOk a) (fun _ _ => []) (fun _ _ => true) (fun _ _ => True)).Gathers t .meet :=
    Action.gathers (Action.rows_plain hm) (by simp) (by simp)
  have D {m u r} (h : (Tree.transfer t pc a op accesses check).Does m u r) : ∃ r', r = ⟨[.issue op] :: r'.own, [accesses u]⟩ ∧ r'.fails = r.fails ∧
      (Tree.meeting t pc a false (ArgOk a) (fun _ _ => []) (fun _ _ => true) (fun _ _ => True)).Does m u r' := by
    obtain ⟨p, e, h⟩ := h
    refine ⟨_, e, by rw [show r = _ from e]; simp [StepOut.fails], p, rfl, ?_⟩
    rw [show r = _ from e] at h
    exact h.imp (fun h => ⟨by simpa [StepOut.fails] using h.1, trivial⟩) fun ⟨x, h1, h2⟩ => ⟨x, by simpa using h1, h2⟩
  refine .ask (.meet (x := .meet) ⟨⟨rfl, rfl, fun h he => ?_, fun {m n j u r e} h he => ?_, fun h' => ?_, fun h ok => ?_⟩, trivial⟩) fun u v _ => sub u v
  · obtain ⟨r', rfl, -, h⟩ := D h
    exact M.offer h (by simpa using he)
  · obtain ⟨r', rfl, -, h⟩ := D h
    cases n with
    | zero =>
      cases j <;> simp at he
      subst he
      exact .inl (.inr trivial)
    | succ n =>
      rcases M.clean h (by simpa using he) with c | ⟨⟨i, lt, s, v, h1⟩, ⟨i', o, h2⟩, c⟩
      · exact .inl c
      · exact .inr ⟨⟨i+1, by omega, s, v, by simpa using h1⟩, ⟨i'+1, o, by simpa using h2⟩, c⟩
  · obtain ⟨r', rfl, -, -⟩ := D h'
    simpa using h _
  · obtain ⟨r', rfl, e, h⟩ := D h
    obtain ⟨_, e', -⟩ := h
    rw [show r' = _ from e', Tree.meetRecord] at ok e ⊢
    split at ok
    · rename_i hs
      simp only [hs, ite_true]
      refine ⟨1, le_rfl, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, fun {n j x} he hb => ?_⟩
      rcases n with _ | _ | _ | n <;> rcases j with _ | _ | j <;> simp [Tree.met] at he <;> subst he
      · simp [_root_.Lachesis.Op.blocks] at hb
      · exact .inl ⟨rfl, rfl⟩
    · rename_i hs
      rw [ite_eq_right hs] at e
      rcases ok with ok | ⟨x, hx, -⟩
      · rw [ok] at e; simp [StepOut.fails] at e
      · simp at hx

/-- A meeting of the kind `y`, whose tail touches none of the mbarriers. -/
theorem special {y : Beat} {arg : Nat} {ok : Offers → Bool} {check : Told → Pick → Prop} {next : Told → Pick → Tree} (ne : y ≠ .meet) (op : y.meets = true) (hm : Site.matrices pc = 0)
    {effect : Nat → Told → Pick → Rec → Prop} (is : ∀ {m u v r}, effect m u v r → y.chosen t u v ∧ r = Tree.meetRecord t m pc arg false (ok u.ins) (y.tail t m u v) true u)
    (after : ∀ m u p, ∀ e ∈ (y.tail t m u p).flatten, (∀ l o ins, e ≠ .meet l o ins) ∧ ∀ l ∈ e.fp, Clean l) (sub : ∀ u v, Keeps t ⟨none, bs, true, f⟩ (next u v)) :
    Keeps t ⟨none, y :: bs, b, f⟩ (.ask { effect := effect, check := check, meets := 1 } next) := by
  have M (m : Nat) : (Tree.meeting t pc arg false ok (fun u v => y.tail t m u v) (fun _ _ => true) (fun _ _ => True)).Gathers t y :=
    Action.gathers (Action.rows_plain hm) (fun u p _ e he => ⟨(after m u p e he).1, fun _ => by cases y <;> first | exact absurd rfl ne | exact (after m u p e he).2⟩) fun _ _ _ _ _ => ne
  have D {m u r} (h : Action.Does { effect := effect, check := check, meets := 1 } m u r) :
      (Tree.meeting t pc arg false ok (fun u v => y.tail t m u v) (fun _ _ => true) (fun _ _ => True)).Does m u r := by
    obtain ⟨p, e, h⟩ := h
    exact ⟨p, (is e).2, h.imp_left fun h => ⟨h.1, trivial⟩⟩
  refine .ask (.meet ⟨⟨rfl, rfl, fun h => (M _).offer (D h), fun h => (M _).clean (D h), fun h => (M _).unit (D h), fun h => (M _).comes (D h)⟩, ?_⟩) fun u v _ => sub u v
  have : ∃ (pc arg : Nat) (ok : Offers → Bool), ∀ {m u r}, Action.Does { effect := effect, check := check, meets := 1 } m u r → ∃ v, y.chosen t u v ∧
      r = Tree.meetRecord t m pc arg false (ok u.ins) (y.tail t m u v) true u := ⟨pc, arg, ok, fun ⟨v, e, _⟩ => ⟨v, is e⟩⟩
  cases y <;> first | exact trivial | exact this | exact absurd op Bool.false_ne_true

theorem grants (hm : Site.matrices pc = 0) (sub : Keeps t ⟨none, bs, true, f⟩ q) : Keeps t ⟨none, .take :: bs, b, f⟩ (Tree.alloc t pc q) := by
  refine special (arg := Nat.pair 512 (adr 560)) (ok := ArgOk (Nat.pair 512 (adr 560))) (by simp) rfl hm (fun h => ⟨h.2, h.1⟩) (fun m u p e he => ?_) fun _ _ => sub
  have cs : ∀ l ∈ rectangle t.1 0 128 512, Clean l := fun l hl => by
    obtain ⟨_, _, _, _, rfl⟩ := mem_rectangle.1 hl; trivial
  simp only [Beat.tail, Tree.allocTail] at he
  rw [List.flatten_append, List.mem_append] at he
  rcases he with he | he
  · split at he
    · simp at he
      rcases he with rfl | rfl | rfl | rfl
      · simp [Ev.fp, Clean]
      · exact ⟨by simp, by simp only [Ev.fp]; exact cs⟩
      · refine ⟨by simp, fun l hl => ?_⟩
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 (show l ∈ handle t.1 from hl)
        exact clean_sm (Nat.le_add_right ..)
      · simp [Ev.fp, Clean]
    · simp at he
  · simp at he
    subst he
    simp [Ev.fp, Clean]

theorem returns (hm : Site.matrices pc = 0) (sub : Keeps t ⟨none, bs, true, f⟩ q) : Keeps t ⟨none, .give :: bs, b, f⟩ (Tree.relinquish t pc q) :=
  special (arg := 0) (ok := ArgOk 0) (by simp) rfl hm (fun h => ⟨trivial, h⟩) (fun m u p e he => by
    simp only [Beat.tail] at he
    split at he <;> simp at he
    subst he
    simp [Ev.fp, Clean]) fun _ _ => sub

theorem deallocs (hm : Site.matrices pc = 0) (sub : Keeps t ⟨none, bs, true, f⟩ q) : Keeps t ⟨none, .free :: bs, b, f⟩ (Tree.dealloc t pc q) :=
  special (arg := Nat.pair 512 0) (ok := ArgOk (Nat.pair 512 0)) (by simp) rfl hm (fun h => ⟨trivial, h⟩) (fun m u p e he => by
    simp only [Beat.tail] at he
    split at he <;> simp at he
    rcases he with rfl | rfl
    · simp [Ev.fp, Clean]
    · refine ⟨by simp, fun l hl => ?_⟩
      simp only [Ev.fp] at hl
      obtain ⟨_, _, _, _, rfl⟩ := mem_rectangle.1 hl
      trivial) fun _ _ => sub

theorem bar {x : Bar} (ne : x ≠ .start) (hm : Site.matrices pc = 0) (sub : Keeps t ⟨none, bs, true, f⟩ q) :
    Keeps t ⟨none, .bar x :: bs, b, f⟩ (Tree.bar t pc x q) := by
  refine special (arg := x.id.val) (ok := ArgOk x.id.val) (by simp) rfl hm (fun h => ⟨trivial, h⟩) (fun m u p e he => ?_) fun _ _ => sub
  have ne : x.id ≠ Bar.start.id := fun e => ne (by cases x <;> first | rfl | exact absurd e (by decide))
  simp [Beat.tail, barEvs] at he
  rcases he with rfl | rfl <;> exact ⟨by simp, fun l hl => by obtain rfl : l = _ := by simpa [Ev.fp] using hl
                                                              exact ne⟩

theorem barWarp (hm : Site.matrices pc = 0) (sub : Keeps t ⟨none, bs, true, f⟩ q) : Keeps t ⟨none, .meet :: bs, b, f⟩ (Tree.barWarp t pc q) :=
  meet hm (by simp) fun _ _ => sub

theorem acts (h : Setup k d) (hw : wp t < 8) : ∀ {as : List Code} {b : Bool} {F : Nat → Nat} {K : (Nat → Nat) → Tree},
    Code.clears (ln t) b as = true → (.bar .finish ∈ bs ∨ as.any Code.arrives = false) → (∀ F, Keeps t ⟨none, bs, false, f⟩ (K F)) →
      Keeps t ⟨none, as.flatMap Code.beats ++ bs, b, f⟩ (Tree.acts (env k d t) t as F K)
  | [], b, F, _, _, _, sub => (sub F).more (by simp) id
  | .run ps drop :: as, b, F, K, hs, live, sub => by
    simp only [Code.clears, Code.clear, Bool.true_and, Code.met] at hs
    exact .quiet (Action.quiet_own fun _ _ _ r hr => by rw [hr.1]; simp) fun _ _ => acts h hw hs (live.imp_right fun e => by simpa [Code.arrives] using e) sub
  | .op pc o :: as, b, F, K, hs, live, sub => by
    simp only [Code.clears, Bool.and_eq_true] at hs
    obtain ⟨h1, h2⟩ := hs
    have sub := fun F => acts h hw (as := as) (F := F) h2 (live.imp_right fun e => by simp only [List.any_cons, Bool.or_eq_false_iff] at e; exact e.2) sub
    cases o <;> simp only [Code.clear, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', Nat.ble_eq, Bool.false_eq_true] at h1 <;>
      simp only [Tree.acts, Tree.op, List.flatMap_cons, Code.beats, Op.meets, Nat.one_ne_zero, ite_true, ite_false, List.nil_append, List.singleton_append, Code.met,
        List.cons_append] at sub ⊢
    case ld => exact reads (fun fp m _ => .near (calm_cells h1) rfl fp m) fun _ _ => sub _
    case st => exact stores (fun fp m _ => .near (calm_cells h1) rfl fp m) (sub _)
    case wait => exact waits (sub _)
    case arrive x _ p _ =>
      refine arrives ?_ (fun ac => ?_) (fun _ => List.mem_append_right _ (live.resolve_right (by simp [Code.arrives]))) (sub _)
      · simp only [Protocol.signal]
        rw [ite_eq_right (fun c => by rcases c with c | c | c; exacts [by omega, by omega, h1.1.elim (· c.1) fun e => by rw [c.2] at e; cases e]), ite_eq_right (by omega)]
      · rcases ac with c | c | c | c
        · omega
        · omega
        · omega
        · rcases h1.2 with (c' | c') | c'
          · exact (c' c.1).elim
          · rw [c.2] at c'; cases c'
          · exact c'
    case fence => exact fenced (sub _)
    case bar x => exact bar h1.1 h1.2 (sub _)
    case barWarp => exact barWarp h1 (sub _)
    case tcWait => exact meet h1 (by simp [Mild]) fun _ _ => sub _
    case regs => exact regs h1 (sub _)
    case alloc => exact grants h1 (sub _)
    case relinquish => exact returns h1 (sub _)
    case dealloc => exact deallocs h1 (sub _)
    case dot => exact meet h1 (by simp) fun _ _ => sub _
    case shfl => exact meet h1 (by simp) fun _ _ => sub _
    case tcLd =>
      refine transfers h1 (fun u x hx => ?_) fun _ _ => sub _
      obtain ⟨⟨a, j⟩, hm, rfl⟩ := List.mem_map.1 hx
      refine ⟨rfl, .inl ⟨rfl, fun l hl => ?_⟩⟩
      obtain rfl := List.mem_singleton.1 hl
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hm)
      trivial
    case tcSt =>
      refine transfers h1 (fun u x hx => ?_) fun _ _ => sub _
      obtain ⟨⟨a, v⟩, hm, rfl⟩ := List.mem_map.1 hx
      refine ⟨rfl, .inl ⟨rfl, fun l hl => ?_⟩⟩
      obtain rfl := List.mem_singleton.1 hl
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.of_mem_zip hm).1
      trivial
    case ldm =>
      refine matrix h h1.1 h1.2 (fun u ls e he => ?_) fun _ _ => sub _
      obtain ⟨⟨a, j⟩, hm, rfl⟩ := List.mem_map.1 he
      exact ⟨_, rfl, ⟨rfl, rfl⟩, fun l hl => List.mem_flatten.2 ⟨a, List.fst_mem_of_mem_zipIdx hm, hl⟩⟩
    case stm =>
      refine matrix h h1.1 h1.2 (fun u ls e he => ?_) fun _ _ => sub _
      obtain ⟨⟨a, v⟩, hm, rfl⟩ := List.mem_map.1 he
      exact ⟨_, rfl, ⟨rfl, rfl⟩, fun l hl => List.mem_flatten.2 ⟨a, (List.of_mem_zip hm).1, hl⟩⟩

theorem loop {N : Nat} {body : Nat → Tree → Tree} {beats : Nat → List Beat}
    (step : ∀ i < N, ∀ {q bs'}, (∀ y ∈ bs, y ∈ bs') → Keeps t ⟨none, bs', false, f⟩ q → Keeps t ⟨none, beats i ++ bs', false, f⟩ (body i q)) (sub : Keeps t ⟨none, bs, false, f⟩ q) :
    Keeps t ⟨none, (List.range N).flatMap beats ++ bs, b, f⟩ ((List.range N).foldr body q) := by
  have go : ∀ {l : List Nat}, (∀ i ∈ l, i < N) → Keeps t ⟨none, l.flatMap beats ++ bs, false, f⟩ (l.foldr body q) := by
    intro l
    induction l with
    | nil => exact fun _ => sub
    | cons i l ih =>
      intro h
      rw [List.flatMap_cons, List.append_assoc]
      exact step i (h i (.head _)) (fun y hy => List.mem_append_right _ hy) (ih fun j hj => h j (.tail _ hj))
  exact (go fun i hi => List.mem_range.1 hi).more (by simp) id

theorem fixed {w : Nat} {ls : List (List Loc)} {xs : Nat → Nat} (h : ∀ fp ∈ ls, ∀ v, Aside t (.read .weak .ret v : _root_.Lachesis.Op Empty .thread) fp) (sub : Keeps t s q) : Keeps t s (Tree.fixed w ls xs q) :=
  reads h fun _ _ => sub

/-- Loads and stores of global memory. -/
theorem globals {e : Env Nat Loc} : ∀ {as : List Code} {F : Nat → Nat} {K : (Nat → Nat) → Tree},
    (∀ c ∈ as, ∃ pc w ls rs, c = .op pc (.gld w ls rs) ∧ (∀ fp ∈ ls, ∀ v, Host t (.read .weak .ret v : _root_.Lachesis.Op Empty .thread) fp) ∨
      c = .op pc (.gst w ls rs) ∧ ∀ fp ∈ ls, ∀ v, Host t (.write .weak v : _root_.Lachesis.Op Empty .thread) fp) → (∀ F, Keeps t s (K F)) →
      Keeps t s (Tree.acts e t as F K)
  | [], F, _, _, sub => sub F
  | c :: as, F, K, h, sub => by
    obtain ⟨pc, w, ls, rs, ⟨rfl, host⟩ | ⟨rfl, host⟩⟩ := h c (.head _)
    · exact reads (fun fp m v => .inr (host fp m v)) fun _ _ => globals (fun c hc => h c (.tail _ hc)) sub
    · exact stores (fun fp m v => .inr (host fp m v)) (globals (fun c hc => h c (.tail _ hc)) sub)

theorem handle (who : wp t ≤ 8 ∨ wp t = 10) (past : .bar .alloc ∉ bs) (sub : Keeps t ⟨none, bs, b, f⟩ q) : Keeps t ⟨none, bs, b, f⟩ (Tree.handleRead t.1 q) :=
  .ask (.handle who past rfl) fun _ _ _ => sub

theorem _root_.Lachesis.GatedDelta.Host.given {R : Type} {p : Perf} {op : _root_.Lachesis.Op R p} (x : Arr) {a n : Nat} (r : op.writes = false) (hx : x ∉ [Arr.out, .pool, .work]) (h1 : x.addr k ≤ a) (h2 : a + n ≤ x.addr k + x.size k) :
    Host t op (gl k a n) := .input r hx fun l hl => by
  obtain ⟨j, hj, h⟩ := mem_gl hl
  exact ⟨a + j - x.addr k, by omega, by rwa [show x.addr k + (a + j - x.addr k) = a + j by omega]⟩

/-- A read of one of the inputs. -/
theorem global {w a n : Nat} {xs : Nat → Nat} (x : Arr) (hx : x ∉ [Arr.out, .pool, .work]) (h1 : x.addr k ≤ a) (h2 : a + n ≤ x.addr k + x.size k) (sub : Keeps t s q) : Keeps t s (Tree.fixed w [gl k a n] xs q) :=
  fixed (fun fp m _ => by obtain rfl := List.mem_singleton.1 m; exact .inr (.given x rfl hx h1 h2)) sub

theorem bounds {i : Nat} (hi : i < B k) (sub : Keeps t s q) : Keeps t s (Tree.bounds k i q) :=
  global .cu (by decide) (by omega) (by simp only [Arr.size]; omega) (global .cu (by decide) (by omega) (by simp only [Arr.size]; omega) sub)

theorem quit (e : s.beats = []) : Keeps t s Tree.quit := records (fun _ => by simp [Mild]) (.done e)

theorem shfl {a y : Nat} (hm : Site.matrices pc = 0) (sub : Keeps t ⟨none, bs, true, f⟩ q) : Keeps t ⟨none, .meet :: bs, b, f⟩ (Tree.shfl t pc a y q) :=
  meet hm (by simp) fun _ _ => sub

theorem whenElected {yes no : Tree} (hm : Site.matrices pc = 0) (hy : Keeps t ⟨none, bs, true, f⟩ yes) (hn : Keeps t ⟨none, bs, true, f⟩ no) :
    Keeps t ⟨none, .meet :: bs, b, f⟩ (Tree.whenElected t pc yes no) :=
  meet hm (by simp) fun _ _ => by split <;> assumption

end Tree.Keeps
end Lachesis.GatedDelta
