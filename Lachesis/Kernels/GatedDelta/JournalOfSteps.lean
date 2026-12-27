import Kernels.GatedDelta.JournalOfPath

/-! # The actions that make up the paths, and the prologue -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

theorem clean_meet {c w m n : Nat} : Clean (.meet c w m n) := trivial
theorem clean_sm {c o : Nat} (h : 560 ≤ o) : Clean (sm c o) := fun _ => h
theorem calm_sm {w : Bool} {c o : Nat} (h : 1024 ≤ o) : Calm w (sm c o) := ⟨rfl, h⟩

theorem Host.heap {R : Type} {p : Perf} {op : _root_.Lachesis.Op R p} {fp : List Loc} (h : Host t op fp) {l : Loc} (hl : l ∈ fp) : ∃ n o, l = .heap n o := by
  have of {a : Nat} {l : Loc} (h : k.allocLoc 1 a = some l) : ∃ n o, l = .heap n o := by
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h; exact ⟨_, _, rfl⟩
  have gl {a n : Nat} {l : Loc} (h : l ∈ gl k a n) := let ⟨_, _, h⟩ := mem_gl h; of h
  cases h with
  | input _ _ h => obtain ⟨_, _, h⟩ := h l hl; exact of h
  | state _ _ _ _ _ hf | box _ _ hf => exact gl (hf ▸ hl)
  | edit _ _ h => exact gl (h l hl)
  | tile _ _ _ _ _ h => obtain ⟨_, h⟩ := h l hl; exact of h

theorem Aside.calm {R : Type} {p : Perf} {op : _root_.Lachesis.Op R p} {fp : List Loc} (h : Aside t op fp) {l : Loc} (hl : l ∈ fp) (no : ∀ n o, l ≠ .heap n o) : Calm op.writes l :=
  h.elim (·.2 l hl) fun h => by obtain ⟨_, _, e⟩ := h.heap hl; exact (no _ _ e).elim

/-- What an access is depends on whether it reads and writes, and on the map that it reads. -/
theorem Aside.congr {R S : Type} {p : Perf} {op : _root_.Lachesis.Op R p} {op' : _root_.Lachesis.Op S p} {fp : List Loc} (h : Aside t op fp) (hw : op.writes = op'.writes) (hr : op.reads = op'.reads) (hb : boxed op = boxed op') : Aside t op' fp := by
  unfold Aside at h ⊢
  rw [← hw,← hr]
  exact h.imp_right fun h => by
    cases h with
    | input h hx hl => exact .input (hw ▸ h) hx hl
    | state h0 h1 h2 h3 h4 h5 => exact .state h0 h1 h2 h3 (hw ▸ h4) h5
    | edit h h1 h2 => exact .edit (hw ▸ h) h1 h2
    | box h h1 h2 => exact .box (hb ▸ h) h1 h2
    | tile h h1 h2 h3 h4 h5 => exact .tile (hw ▸ hr ▸ h) h1 h2 h3 h4 h5

theorem Aside.near {R : Type} {p : Perf} {op : _root_.Lachesis.Op R p} {ls : List (List Loc)} (h : ∀ l ∈ ls.flatten, Calm op.writes l) (one : (op.reads && op.writes) = false := by rfl) : ∀ fp ∈ ls, Aside t op fp :=
  fun fp m => .inl ⟨one, fun l hl => h l (List.mem_flatten.2 ⟨fp, m, hl⟩)⟩

theorem Calm.clean {w : Bool} {l : Loc} (h : Calm w l) : Clean l := by
  cases l with
  | byte v p o =>
    rcases p with _ | ⟨c, _ | _⟩
    · trivial
    · exact fun _ => by have := h.2; omega
    · trivial
  | bar => exact h.elim
  | _ => trivial

theorem Aside.clean {R : Type} {p : Perf} {op : _root_.Lachesis.Op R p} {fp : List Loc} (h : Aside t op fp) : ∀ l ∈ fp, Clean l := fun l hl =>
  h.elim (fun h => (h.2 l hl).clean) fun h => by obtain ⟨_, _, rfl⟩ := h.heap hl; trivial

theorem Mild.clean {e : Ev Loc} (h : Mild t e) : ∀ l ∈ e.fp, Clean l := by
  cases e with
  | acc a => exact h.2.clean
  | meet => exact h.elim
  | _ => simp [Ev.fp]

theorem mild_facts {R : Type} {p : Perf} {op : _root_.Lachesis.Op R p} (h : mild op = true) : op.blocks = false ∧ op.obj = false ∧ op.scope? = none := by
  cases op with
  | read s u v => cases s <;> cases u <;> first | exact ⟨rfl, rfl, rfl⟩ | cases h
  | write s n => cases s <;> first | exact ⟨rfl, rfl, rfl⟩ | cases h
  | fresh => cases h
  | rmw s u b v =>
    cases s <;> cases b <;> try cases h
    have h : swaps u = true := h
    unfold swaps at h
    split at h
    · simp [_root_.Lachesis.Op.blocks, _root_.Lachesis.Op.obj, _root_.Lachesis.Op.scope?, Upd.obj]
    · cases h
  | _ => exact ⟨rfl, rfl, rfl⟩

theorem Mild.quick {a : Access Loc Empty .thread} (h : Mild t (.acc a)) : a.op.blocks = false := (mild_facts h.1).1

theorem Quiet.clean {b : Access Loc Nat .unit} (h : GatedDelta.Quiet t b) : ∀ l ∈ b.fp, Clean l := h.2.clean

theorem Beat.Own.clean {e : Ev Loc} (h : Beat.Own t e) : ∀ l ∈ e.fp, Clean l := by
  obtain ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := h <;> simp [Ev.fp, clean_meet]

theorem Beat.Grade.clean {b : Beat} {e : Ev Loc} (h : b.Grade t e) : ∀ l ∈ e.fp, Clean l := by
  cases b with
  | meet => exact h.elim Own.clean Mild.clean
  | _ => exact h

theorem Beat.Own.grade {b : Beat} {e : Ev Loc} (h : Beat.Own t e) : b.Grade t e := by
  cases b with
  | meet => exact .inl h
  | _ => exact h.clean

namespace Action
variable {tick : Option MbOp} {f : Told → Rec} {check : Told → Pick → Prop}

/-- A record of the thread's own accesses. -/
theorem quiet_own {effect : Nat → Told → Pick → Rec → Prop} {check : Told → Pick → Prop}
    (h : ∀ m u p r, effect m u p r → r.unit = [] ∧ ∀ e ∈ r.own.flatten, Mild t e) :
    Quiet t { effect := effect, check := check } :=
  ⟨rfl, rfl, fun ⟨p, hr, _⟩ => ⟨(h _ _ _ _ hr).2, by rw [(h _ _ _ _ hr).1]; simp⟩⟩

theorem quiet_read {ls : List (List Loc)} (h : ∀ fp ∈ ls, ∀ v, Aside t (.read .weak .ret v : _root_.Lachesis.Op Empty .thread) fp) : (Tree.read ls check).Quiet t := by
  refine quiet_own fun m u p r hr => ?_
  rw [show r = _ from hr]
  refine ⟨rfl, fun e he => ?_⟩
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_map] at he
  obtain ⟨⟨a, j⟩, hm, rfl⟩ := he
  exact ⟨rfl, h a (List.fst_mem_of_mem_zipIdx hm) _⟩

/-- A meeting, whose lane offers a row where matrices are moved, and what follows the wait. -/
theorem gathers {b : Beat} {pc arg : Nat} {ord : Bool} {ok : Offers → Bool} {tail : Told → Pick → List (List (Ev Loc))}
    {present : Told → Pick → Bool} (rows : Rows (ln t) ⟨pc, arg⟩)
    (after : ∀ u p, (∀ q o, u.ins q = some o → o.site = pc) → ∀ e ∈ (tail u p).flatten, (∀ l o ins, e ≠ .meet l o ins) ∧ ((∀ q o, u.ins q = some o → Rows q o) → b.Grade t e))
    (still : ∀ u p x, Ev.acc x ∈ (tail u p).flatten → x.op.blocks = true → b ≠ .meet) :
    (Tree.meeting t pc arg ord ok tail present check).Gathers t b := by
  have full : ∀ {m u r}, (Tree.meeting t pc arg ord ok tail present check).Does m u r →
      r = ⟨[[.meet (.meet t.1 (wp t) full m) ⟨pc, arg⟩ u.ins], [.fail]], []⟩ ∨
        ∃ xs, r = ⟨Tree.met t m pc arg ord u ++ xs, []⟩ ∧ ∀ e ∈ xs.flatten, (∀ l o ins, e ≠ .meet l o ins) ∧
          ((∀ q o, u.ins q = some o → Rows q o) → b.Grade t e) ∧ ∀ x, e = .acc x → x.op.blocks = true → b ≠ .meet := by
    rintro m u r ⟨p, hr, -⟩
    rw [show r = _ from hr, Tree.meetRecord]
    split
    · next hs =>
      have after := after u p fun q o hq => by
        have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hs).1 q (List.mem_finRange q)
        simpa [hq] using this
      refine .inr ?_
      split
      · exact ⟨_, rfl, fun e he => ⟨(after e he).1, (after e he).2, fun x ex => still u p x (ex ▸ he)⟩⟩
      · refine ⟨tail u p ++ [[.fail]], congrArg (StepOut.mk · []) (List.append_assoc _ _ _), fun e he => ?_⟩
        rw [List.flatten_append, List.mem_append] at he
        rcases he with he | he
        · exact ⟨(after e he).1, (after e he).2, fun x ex => still u p x (ex ▸ he)⟩
        · obtain rfl : e = .fail := by simpa using he
          exact ⟨by simp, fun _ => by cases b <;> first | exact .inr trivial | simp [Beat.Grade, Ev.fp], by simp⟩
    · exact .inl rfl
  refine ⟨rfl, rfl, fun {m u r l o ins} h he => ?_, fun {m n j u r e} h he => ?_, fun {m u r} h => ?_, fun {m u r} h ok => ?_⟩
  · rcases full h with rfl | ⟨xs, rfl, hx⟩
    · simp at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨rfl, rfl, rows⟩
    · rw [List.flatten_append, List.mem_append] at he
      rcases he with he | he
      · simp [Tree.met] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨rfl, rfl, rows⟩
      · exact ((hx _ he).1 _ _ _ rfl).elim
  · obtain ⟨st, hs, hj⟩ := Option.bind_eq_some_iff.1 he
    have hm := List.mem_flatten.2 ⟨st, List.mem_of_getElem? hs, List.mem_of_getElem? hj⟩
    rcases full h with rfl | ⟨xs, rfl, hx⟩
    · simp at hm
      rcases hm with rfl | rfl
      · exact .inl (Beat.Own.grade ⟨m, .inl ⟨_, _, rfl⟩⟩)
      · exact .inl (by cases b <;> first | exact .inr trivial | simp [Beat.Grade, Ev.fp])
    · by_cases lt : n < 2
      · left
        rw [List.getElem?_append_left (by simpa [Tree.met] using lt)] at hs
        have hm := List.mem_flatten.2 ⟨st, List.mem_of_getElem? hs, List.mem_of_getElem? hj⟩
        simp [Tree.met] at hm
        rcases hm with rfl | rfl | rfl
        exacts [Beat.Own.grade ⟨m, .inl ⟨_, _, rfl⟩⟩, Beat.Own.grade ⟨m, .inr (.inl ⟨_, _, rfl⟩)⟩, Beat.Own.grade ⟨m, .inr (.inr ⟨_, _, rfl⟩)⟩]
      · rw [List.getElem?_append_right (Nat.not_lt.1 lt)] at hs
        exact .inr ⟨⟨1, by omega, _, _, rfl⟩, ⟨0, _, rfl⟩, (hx _ (List.mem_flatten.2 ⟨st, List.mem_of_getElem? hs, List.mem_of_getElem? hj⟩)).2.1⟩
  · rcases full h with rfl | ⟨xs, rfl, hx⟩ <;> simp
  · rcases full h with rfl | ⟨xs, rfl, hx⟩
    · simp [StepOut.fails] at ok
    · refine ⟨0, by omega, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, fun {n j x} he hb => ?_⟩
      obtain ⟨st, hs, hj⟩ := Option.bind_eq_some_iff.1 he
      by_cases lt : n < 2
      · rw [List.getElem?_append_left (by simpa [Tree.met] using lt)] at hs
        rcases n with _ | _ | n
        · obtain rfl := Option.some.inj hs
          rcases j with _ | _ | j <;> simp at hj
          subst hj; simp [_root_.Lachesis.Op.blocks] at hb
        · obtain rfl := Option.some.inj hs
          rcases j with _ | j <;> simp at hj
          exact .inl ⟨rfl, rfl⟩
        · omega
      · rw [List.getElem?_append_right (Nat.not_lt.1 lt)] at hs
        exact .inr ⟨by omega, (hx _ (List.mem_flatten.2 ⟨st, List.mem_of_getElem? hs, List.mem_of_getElem? hj⟩)).2.2 x rfl hb⟩

theorem rows_plain {pc arg q : Nat} (h : Site.matrices pc = 0) : Rows q ⟨pc, arg⟩ := fun lt => by
  simp only [h] at lt; omega

end Action

namespace Tree.Keeps
variable {s s' : Due} {q : Tree}

theorem quiet {a : Action} {next : Told → Pick → Tree} (h : a.Quiet t) (sub : ∀ u p, Keeps t s (next u p)) : Keeps t s (.ask a next) :=
  .ask (.quiet h) fun _ _ _ => sub _ _

theorem parameter {i o w n : Nat} (sub : Keeps t s q) (hi : i < 31 := by decide) : Keeps t s (Tree.parameter k i o w n q) := by
  refine quiet (Action.quiet_read fun fp hf _ => .inl ⟨rfl, fun l hl => ?_⟩) fun _ _ => sub
  simp only [parVec, parFp, List.mem_map] at hf
  obtain ⟨_, _, rfl⟩ := hf
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl
  exact ⟨rfl, i, hi, rfl⟩

/-- A meeting that is followed by nothing of the synchronization. -/
theorem meet {ws : Option (List MbWord)} {bs : List Beat} {b f : Bool} {pc arg : Nat} {ord : Bool} {ok : Offers → Bool}
    {tail : Told → Pick → List (List (Ev Loc))} {present : Told → Pick → Bool} {check : Told → Pick → Prop} {next : Told → Pick → Tree}
    (hm : Site.matrices pc = 0)
    (after : ∀ u p, ∀ e ∈ (tail u p).flatten, Mild t e)
    (sub : ∀ u p, Keeps t ⟨ws, bs, true, f⟩ (next u p)) :
    Keeps t ⟨ws, .meet :: bs, b, f⟩ (.ask (meeting t pc arg ord ok tail present check) next) :=
  .ask (.meet ⟨Action.gathers (b := .meet) (Action.rows_plain hm) (fun u p _ e he => ⟨fun l o ins eq => (show Mild t (.meet l o ins) from eq ▸ after u p e he), fun _ => .inr (after u p e he)⟩)
    (fun u p x hx hb => absurd hb (by rw [(after u p _ hx).quick]; exact Bool.false_ne_true)), trivial⟩) fun _ _ _ => sub _ _

theorem more {bs : List Beat} {q : Tree} {ws : Option (List MbWord)} {b b' f f' : Bool} (hb : b = true → b' = true) (hf : f = true → f' = true)
    (h : Keeps t ⟨ws, bs, b, f⟩ q) : Keeps t ⟨ws, bs, b', f'⟩ q := by
  generalize e : (⟨ws, bs, b, f⟩ : Due) = s at h
  induction h generalizing ws bs b b' f f' with
  | done h => subst e; exact .done h
  | ask h _ ih =>
    subst e
    cases h with
    | quiet h => exact .ask (.quiet h) fun u p c => ih u p c hb hf rfl
    | fence => exact .ask .fence fun u p c => ih u p c hb id rfl
    | meet h => exact .ask (.meet h) fun u p c => ih u p c id hf rfl
    | init h => exact .ask (.init h) fun u p c => ih u p c hb hf rfl
    | start => exact .ask .start fun u p c => ih u p c id id rfl
    | wait => exact .ask .wait fun u p c => ih u p c id hf rfl
    | handle who past start => exact .ask (.handle who past start) fun u p c => ih u p c hb hf rfl
    | arrive h j live last =>
      refine .ask (.arrive ⟨h.1, h.2.1, fun D => ?_⟩ (fun a => hb (j a)) live last) fun u p c => ih u p c hb hf rfl
      have := h.2.2 D
      split at this
      · exact this
      · obtain ⟨op, v, h1, h2, h3⟩ := this
        exact ⟨op, v, h1, fun a => hf (h2 a), h3⟩

/-- The initialization by the lane that warp 0 elects, and the elections of the others. -/
theorem initialized {ws : List MbWord} {bs : List Beat} {b : Bool} (zero : wp t = 0) (sub : ∀ b, Keeps t ⟨some ws, bs, b, false⟩ q) :
    Keeps t ⟨some ((if elected t then seeds else []) ++ ws), List.replicate 32 .meet ++ bs, b, false⟩ (Tree.initialize t (decide (elected t)) q) := by
  have bank {x : Channel} {c : Bool} {pc : Nat} {ws : List MbWord} {bs : List Beat} {b : Bool} {q : Tree} (hp : Site.matrices pc = 0)
      (sub : ∀ b, Keeps t ⟨some ws, bs, b, false⟩ q) :
      Keeps t ⟨some ((if elected t then banks x c else []) ++ ws), .meet :: bs, b, false⟩ (Tree.bank t x c pc (decide (elected t)) q) := by
    refine meet hp (by simp) fun _ _ => ?_
    by_cases win : elected t
    · simp only [win, decide_true, ite_true]
      induction banks x c with
      | nil => exact sub _
      | cons w l ih => exact .ask (.init ⟨zero, win⟩) fun _ _ _ => ih
    · simp only [win, decide_false, ite_false]
      exact sub _
  have all : ∀ {l : List (Channel × Nat × Nat)} {b : Bool}, (∀ x ∈ l, Site.matrices x.2.1 = 0 ∧ Site.matrices x.2.2 = 0) →
      Keeps t ⟨some ((if elected t then l.flatMap fun (x, _, _) => banks x false ++ banks x true else []) ++ ws), List.replicate (2 * l.length) .meet ++ bs, b, false⟩
        (l.foldr (fun (x, a, b) q => Tree.bank t x false a (decide (elected t)) (Tree.bank t x true b (decide (elected t)) q)) q) := by
    intro l
    induction l with
    | nil => intro b _; simpa using sub b
    | cons x l ih =>
      intro b h
      obtain ⟨x, a, b'⟩ := x
      obtain ⟨h1, h2⟩ := h _ (List.mem_cons_self ..)
      have := bank (x := x) (c := false) (b := b) h1 fun b => bank (x := x) (c := true) (b := b) h2 fun b => ih (b := b) fun y hy => h y (List.mem_cons_of_mem _ hy)
      convert this using 2
      · by_cases win : elected t <;> simp [win]
      · simp [Nat.mul_add, List.replicate_succ]
      · rfl
  exact all (l := Site.initializers) (by decide +kernel)

end Tree.Keeps

/-- What lies ahead of a warp at the start, `bs` being what does in its own part of the text. -/
def ahead (bs : Nat → Nat → List Beat) (c w : Nat) : List Beat :=
  List.replicate 3 .meet ++ ((if w = 0 then List.replicate 32 .meet else []) ++ .bar .start :: ((if w < 8 then [] else [.regs 359]) ++ bs c w))

theorem Action.meets_regs {pc : Nat} (hm : Site.matrices pc = 0) : (Tree.meeting t pc 0 false (fun _ => true)
    (fun u _ => [[.acc ⟨[.wg t.1 (wp t / 4)], .rmw .weak (.wg pc (32 * (wp t % 4) + ln t) (2^128 - 1)) none (u.own 2)⟩]])
    (fun _ _ => true) (fun _ _ => True)).Meets t (.regs pc) := by
  exact ⟨Action.gathers (Action.rows_plain hm) (by simp [Beat.Grade, Ev.fp, Clean]) (by simp), pc, 0, fun _ => true, fun ⟨p, e, _⟩ => ⟨p, trivial, e⟩⟩

theorem Tree.Keeps.regs {ws : Option (List MbWord)} {bs : List Beat} {b f : Bool} {pc : Nat} {q : Tree} (hm : Site.matrices pc = 0)
    (sub : Keeps t ⟨ws, bs, true, f⟩ q) : Keeps t ⟨ws, .regs pc :: bs, b, f⟩ (Tree.regs t pc q) :=
  .ask (.meet (Action.meets_regs hm)) fun _ _ _ => sub

theorem Paths.Kept.root {P : Paths k d} {bs : Nat → Nat → List Beat} (kept : P.Kept bs) (t : Thread k) :
    (P.root t).Keeps t ⟨some (if wp t = 0 ∧ elected t then seeds else []), ahead bs t.1 (wp t), false, false⟩ := by
  have h := kept t
  unfold ahead
  have body : (Tree.dispatch t (P.body t)).Keeps t ⟨none, (if wp t < 8 then [] else [.regs 359]) ++ bs t.1 (wp t), false, false⟩ := by
    unfold Tree.dispatch
    split
    · exact h
    · exact .regs (by decide +kernel) (h.more (by simp) id)
  have last (b : Bool) : (Tree.fence (.restricted .mbarInit) (Tree.bar t 356 .start (Tree.dispatch t (P.body t)))).Keeps t
      ⟨some [], .bar .start :: ((if wp t < 8 then [] else [.regs 359]) ++ bs t.1 (wp t)), b, false⟩ :=
    .quiet (Action.quiet_own fun _ _ _ r hr => by rw [show r = _ from hr]; simp [Mild]) fun _ _ => .ask .start fun _ _ _ => body
  have fields : ∀ {l : List (Nat × Nat × Nat × Nat)} {s : Due} {q : Tree}, (∀ x ∈ l, x.1 < 31) → q.Keeps t s → (l.foldr (fun (i, o, w, n) q => Tree.parameter k i o w n q) q).Keeps t s := by
    intro l s q low hq
    induction l with
    | nil => exact hq
    | cons x l ih => exact .parameter (ih fun y hy => low y (.tail _ hy)) (low x (.head _))
  unfold Paths.root Tree.prologue Tree.arguments Tree.fields Tree.identify Tree.publish
  refine fields (by decide) (.meet (by decide +kernel) (by simp) fun _ _ => .meet (by decide +kernel) (by simp) fun _ _ => .meet (by decide +kernel) (by simp) fun _ _ => ?_)
  dsimp only
  by_cases zero : wp t = 0
  · rw [ite_eq_left zero, ite_eq_left zero]
    have := Tree.Keeps.initialized (b := true) zero last
    simpa [zero] using this
  · rw [ite_eq_right zero, ite_eq_right zero, ite_eq_right (fun h => zero h.1)]
    exact last _

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Paths.Kept.root
