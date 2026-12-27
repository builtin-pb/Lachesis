import Kernels.GatedDelta.TruthNode
import Kernels.GatedDelta.TruthInputs

/-! # Every assumption of a fair path holds, given what the loads return

By the count of meetings: a warp whose lanes have gone right so far comes to its next meeting at one line, with one operand. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History

/-- The lanes of the thread's warp have had no failed meeting when they have made as many meetings as it has. -/
def Tidy (H : History k d) (t : Thread k) (i : Nat) : Prop :=
  ∀ u : Thread k, u.1 = t.1 → wp u = wp t → ∀ n ≤ (H.runs u).length, H.Past u n → (H.st u n).meets ≤ (H.st t i).meets →
    ∀ j < n, ∀ r, (H.runs u)[j]? = some r → (∃ l o ins, MeetR r l o ins) → r.fails = false

/-- What the loads return on which the lanes of a warp must agree, and the maps that the copies read. -/
structure Reads (H : History k d) : Prop where
  info : ∀ {t t' : Thread k}, t'.1 = t.1 → wp t' = wp t → ∀ {i i'}, i < (H.runs t).length → i' < (H.runs t').length → H.Past t (i + 1) → H.Past t' (i' + 1) →
    Tog (H.st t) (H.st t') i i' → (H.st t i).pc = (H.st t' i').pc → infoLoads.contains (H.st t i).pc = true → H.Well t i → H.Well t' i' →
      ∀ x ∈ Instr.dsts (line (H.st t i).pc).2, shared x = true → (H.st t (i + 1)).regs x = (H.st t' (i' + 1)).regs x
  counts : ∀ {t t' : Thread k}, t'.1 = t.1 → wp t' = wp t → ∀ {i i'}, i < (H.runs t).length → i' < (H.runs t').length → H.Past t i → H.Past t' i' →
    Tog (H.st t) (H.st t') i i' → (H.st t i).pc = (H.st t' i').pc → countLines.contains (H.st t i).pc = true →
      ∀ x ∈ agreedRegs (line (H.st t i).pc).2, (H.st t i).regs x = (H.st t' i').regs x
  handle : ∀ {e : H.E} {t : Thread k} {i p : Nat} {v : Val}, H.X.ev e = .own t (t, i) p (.acc ⟨handle t.1, .read .weak .ret v⟩) →
    (∀ j < i, ∀ r, (H.runs t)[j]? = some r → (∃ l o ins, MeetR r l o ins) → r.fails = false) → ∀ n, v.loaded 4 n = 0
  boxes : ∀ {t : Thread k} {i : Nat} {r : Rec} {j : Fin 4} {x : Told} {o : AsyncOp}, (H.runs t)[i]? = some r → H.Here t i → H.Tidy t i → (o = .bulkMb ∨ o = .bulkGroup) →
    Walk.starts (work k t.1 j) (gl k (work k t.1 j) 128) x o r → ∀ g, H.turns t i = g + 1 → Walk.readsView k j (rowEnd k t.1 g) x

variable {P : FairPaths k d} {H : History k d} {t u : Thread k} {i j m n : Nat} {r s : Rec}

variable (P H) in
/-- Every node that a path can be at with record `i` is good. -/
def Good (t : Thread k) (i : Nat) : Prop := ∀ r tags a next (x : Tree.Item), (H.runs t)[i]? = some r →
  (Tree.plan (env k d t)).Path 0 (P.toPaths.root t) ((H.runs t).take i) tags (H.st t i).meets (.ask a next) → x.AtNode (H.st t i).meets a r → x.Good

theorem fails_acc {l : List (Ev Loc)} {u : List (List (Access Loc Nat .unit))} (h : ∀ e ∈ l, ∃ a, e = .acc a) : (⟨[l], u⟩ : Rec).fails = false := by
  by_contra hf
  obtain ⟨st, h1, h2⟩ := StepOut.fails_iff.mp (by simpa using hf)
  obtain rfl := List.mem_singleton.1 h1
  obtain ⟨a, e⟩ := h _ h2
  cases e

theorem transferred_ok {a : Nat} {lm ls ld lf : List Loc} {lb : Option (List Loc)} {len : Nat} {x : Told} : (Walk.transferred a lm ls ld lf lb len x).fails = false := rfl

theorem path_cut {e : Env Nat Loc} : ∀ {pre rest : List Rec} {m m' : Nat} {q q' : Tree} {tags}, (Tree.plan e).Path m q (pre ++ rest) tags m' q' →
    ∃ ts₁ ts₂ m₁ q₁, (Tree.plan e).Path m q pre ts₁ m₁ q₁ ∧ (Tree.plan e).Path m₁ q₁ rest ts₂ m' q' := by
  intro pre
  induction pre with
  | nil => intro rest m m' q q' tags p; exact ⟨_, _, _, _, .nil, p⟩
  | cons r pre ih =>
    intro rest m m' q q' tags p
    cases p with
    | skip h _ => exact h.elim
    | does h p =>
      obtain ⟨_, _, _, _, p1, p2⟩ := ih p
      exact ⟨_, _, _, _, .does h p1, p2⟩

/-- Only a node that asks nothing takes a meeting's record without counting it. -/
theorem step_node {i' : Nat} {m : Nat} {a : Action} {next : Told → Pick → Tree} {x : Tree.Item} (hf : Tree.Fair t i' (.ask a next)) (hx : x.AtNode m a r) (h0 : a.meets = 0)
    (hm : ∃ l o ins, MeetR r l o ins) : x.Good := by
  obtain ⟨l, o, ins, hy⟩ := hm
  obtain ⟨xm, xa, xu, xp, xr⟩ := x
  obtain ⟨rfl, rfl, rfl, he⟩ := hx
  simp only at he
  have no0 : ∀ {l : List (Ev Loc)} {un}, xr = ⟨[l], un⟩ → (∀ e ∈ l, ∃ a, e = .acc a) → False := by
    rintro l un rfl h
    obtain ⟨st, h1, h2⟩ := hy.mem
    obtain rfl := List.mem_singleton.1 h1
    obtain ⟨_, h3⟩ := h _ h2
    cases h3
  have nob : ∀ {a lm u o}, Walk.starts a lm u o xr → False := by
    rintro a lm u o ⟨-, rest, h1, h2⟩
    obtain ⟨st, h3, h4⟩ := hy.mem
    rw [h1] at h3
    rcases List.mem_cons.1 h3 with rfl | h3
    · simp at h4
    · rw [h2 _ h3] at h4; simp at h4
  cases hf with
  | step alone calm sub => obtain ⟨h1, h2, -⟩ := calm _ _ _ _ he; exact ⟨h1, h2⟩
  | arg hv room sub => exact (no0 he fun e h => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; exact ⟨_, rfl⟩).elim
  | given ha hy sub => exact (no0 he fun e h => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; exact ⟨_, rfl⟩).elim
  | handle sub => exact (no0 he fun e h => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; exact ⟨_, rfl⟩).elim
  | meet own agree ready safe sub => cases h0
  | transfer site ready sub => cases h0
  | grant site sub => cases h0
  | seed part sub => exact (no0 he fun e h => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; exact ⟨_, rfl⟩).elim
  | edit task field sub => exact (no0 he.1 fun e h => by rw [List.mem_singleton] at h; exact ⟨_, h⟩).elim
  | load lt task sub => exact (nob he.1).elim
  | send task sub => exact (nob he.1).elim

/-- **A lane whose earlier nodes are good** has a path to its record, and a node there. -/
theorem arrive (past : H.Past t n) (hr : (H.runs t)[n]? = some r) (good : ∀ i < n, Good P H t i) :
    ∃ tags q, (Tree.plan (env k d t)).Path 0 (P.toPaths.root t) ((H.runs t).take n) tags (H.st t n).meets q ∧ q.Fair t (H.turns t n) ∧
      (r = ⟨[], []⟩ ∨ ∃ a next, ∃ x : Tree.Item, q = .ask a next ∧ x.AtNode (H.st t n).meets a r ∧ ((∃ l o ins, MeetR r l o ins) → a.meets ≠ 0)) := by
  obtain ⟨z, hz⟩ := H.issued.1 t
  obtain ⟨pre, post, tags, m, q, eq, len, p, count, fin⟩ := counted (P.toPaths.walk H.setup t) hz
  rw [show (env k d t).start.meets = 0 from rfl, Nat.zero_add] at count
  have hn := (List.getElem?_eq_some_iff.1 hr).1
  have key : ∀ {tail : List Rec}, (H.runs t).take n ++ tail = pre → ∃ ts₁ ts₂ q₁, (Tree.plan (env k d t)).Path 0 (P.toPaths.root t) ((H.runs t).take n) ts₁ (H.st t n).meets q₁ ∧
      (Tree.plan (env k d t)).Path (H.st t n).meets q₁ tail ts₂ m q ∧ q₁.Fair t (H.turns t n) ∧ m = (H.st t n).meets + meetIndex tail := by
    intro tail ht
    rw [← ht] at p count
    obtain ⟨ts1, ts2, m1, q1, p1, p2⟩ := path_cut p
    have ln : ((H.runs t).take n).length = n := by simp; omega
    have hd : (H.runs t).drop n = tail ++ post := by
      have : (H.runs t).take n ++ (H.runs t).drop n = (H.runs t).take n ++ (tail ++ post) := by rw [List.take_append_drop, ← List.append_assoc, ht, ← eq]
      exact List.append_cancel_left this
    obtain ⟨a1, z, a2, a3, a4⟩ := fair_path (H := H) (t := t) (n := 0) (rest := (H.runs t).drop n) (by simp) p1 (P.fair t) (Nat.zero_le _)
    rw [Nat.zero_add, ln] at a2 a4
    obtain ⟨b1, -⟩ := fair_path (H := H) (t := t) (n := n) hd p2 a3 a2
    rw [meetIndex_append] at count
    have z0 : (env k d t).start.meets = 0 := rfl
    have e : m1 = (H.st t n).meets := by rw [H.count_st hn.le]; omega
    subst e
    exact ⟨_, _, _, p1, p2, a4 (by rw [H.count_st hn.le]; omega) rfl ▸ a3, by rw [H.count_st hn.le]; omega⟩
  rcases Nat.lt_or_ge n pre.length with h | h
  · have hrn : pre[n] = r := by
      rw [eq, List.getElem?_append_left h, List.getElem?_eq_getElem h] at hr; exact Option.some.inj hr
    obtain ⟨ts1, ts2, q1, p1, p2, hf, hc⟩ := key (tail := r :: pre.drop (n + 1)) (by rw [eq, List.take_append_of_le_length h.le, ← hrn, ← List.drop_eq_getElem_cons h, List.take_append_drop])
    refine ⟨ts1, q1, p1, hf, ?_⟩
    cases p2 with
    | skip h _ => exact h.elim
    | @does _ _ _ tg _ _ _ _ _ _ h p3 =>
      cases tg with
      | none => exact .inl h.1
      | some x =>
        obtain ⟨a, next, rfl, hx, -, rfl, rfl⟩ := h
        refine .inr ⟨a, next, x, rfl, hx, fun hm h0 => ?_⟩
        have hd : (H.runs t).drop (n + 1) = pre.drop (n + 1) ++ post := by conv_lhs => rw [eq, List.drop_append_of_le_length (by omega)]
        have sub : ∀ u v, ∃ i' ≤ H.turns t (n + 1), Tree.Fair t i' (next u v) := by
          rcases node hf hx with ⟨-, h⟩ | ⟨h, -⟩
          · exact fun u v => ⟨_, by rw [turns]; omega, h u v⟩
          · omega
        obtain ⟨i', h1, h2⟩ := sub x.told x.pick
        have := (fair_path (H := H) (t := t) (n := n + 1) hd p3 h2 h1).1
        rw [meetIndex_cons, ite_eq_left hm] at hc
        omega
  · rcases fin with ⟨rfl, -⟩ | ⟨-, r', tail, tg, rfl, a, next, x, rfl, rfl, hx, bad⟩
    · rw [eq] at hn; simp at hn; omega
    · have hr' : (H.runs t)[pre.length]? = some r' := by rw [eq]; simp
      have htk : (H.runs t).take pre.length = pre := by rw [eq]; simp
      have hm : m = (H.st t pre.length).meets := by rw [H.count_st (by rw [eq]; simp), htk, count]
      rcases h.lt_or_eq with h | h
      · exact (bad (good _ h _ _ _ _ _ hr' (by rw [htk, ← hm]; exact p) (hm ▸ hx))).elim
      · subst h
        obtain ⟨ts1, ts2, q1, p1, p2, hf, -⟩ := key (tail := []) (by rw [htk, List.append_nil])
        obtain rfl : r' = r := Option.some.inj (hr'.symm.trans hr)
        cases p2 with
        | skip h _ => exact h.elim
        | nil => exact ⟨ts1, _, p1, hf, .inr ⟨a, next, x, rfl, hm ▸ hx, fun h h0 => bad (step_node hf hx h0 h)⟩⟩

theorem well_arrive (past : H.Past t n) (hn : n ≤ (H.runs t).length) (good : ∀ i < n, Good P H t i) : H.Well t n := by
  intro i hi r hr _
  obtain ⟨tags, q, p, -, hx⟩ := arrive (P := P) (past.mono hi.le) hr fun j hj => good j (by omega)
  rcases hx with rfl | ⟨a, next, x, rfl, hx, -⟩
  · rfl
  · have := (good i hi _ _ _ _ _ hr p hx).1
    rwa [hx.2.2.1] at this

/-- A record without a meeting has a good node once the warp has gone right so far. -/
theorem flat (R : H.Reads) (hr : (H.runs t)[n]? = some r) (here : H.Here t n) (tidy : H.Tidy t n) (no : ¬∃ l o ins, MeetR r l o ins) : Good P H t n := by
  intro r' tags a next x hr' p hx
  obtain rfl : r' = r := Option.some.inj (hr'.symm.trans hr)
  have hn := (List.getElem?_eq_some_iff.1 hr).1
  have ln : ((H.runs t).take n).length = n := by simp; omega
  obtain ⟨-, z, -, hf, a4⟩ := fair_path (H := H) (t := t) (n := 0) (rest := (H.runs t).drop n) (by simp) p (P.fair t) (Nat.zero_le _)
  rw [show 0 + ((H.runs t).take n).length = n by omega] at a4
  have z0 : (env k d t).start.meets = 0 := rfl
  obtain rfl := a4 (by rw [H.count_st hn.le]; omega) rfl
  rcases node hf hx with ⟨-, -⟩ | ⟨-, pc, arg, hm, -⟩
  swap
  · exact (no ⟨_, _, _, hm⟩).elim
  have ev : ∀ {p q z}, (r'.own[p]?).bind (·[q]?) = some z → ∃ e, H.X.ev e = .own t (t, n) p z := fun h => here n le_rfl (by rw [own_at hr]; exact h)
  obtain ⟨xm, xa, xu, xp, xr⟩ := x
  obtain ⟨rfl, rfl, rfl, he⟩ := hx
  simp only at he
  generalize hT : H.turns t n = T at hf
  cases hf with
  | step alone calm sub => obtain ⟨h1, h2, -⟩ := calm _ _ _ _ he; exact ⟨h1, h2⟩
  | @arg _ i o w n' v q hv room sub =>
    obtain rfl := he
    refine ⟨fails_acc fun e h => ?_, fun j hj => ?_⟩
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; exact ⟨_, rfl⟩
    · have hj' : j < n' := by simpa [parVec] using hj
      obtain ⟨e, he⟩ := ev (p := 0) (q := j) (z := .acc ⟨parFp i (o + j * w) w, .read .weak .ret (xu.own j)⟩) (by simp [parVec, List.getElem?_zipIdx, hj'])
      exact H.param hv he _
  | @given _ a y q ha hy sub =>
    obtain rfl := he
    refine ⟨rfl, fun j hj => ?_⟩
    obtain rfl : j = 0 := by simpa using hj
    obtain ⟨e, he⟩ := ev (p := 0) (q := 0) rfl
    obtain ⟨x, h1, h2, h3⟩ := ha
    exact (H.given he h1 h2 h3 _).trans hy.symm
  | handle sub =>
    obtain rfl := he
    refine ⟨rfl, fun j hj => ?_⟩
    obtain rfl : j = 0 := by simpa using hj
    obtain ⟨e, he⟩ := ev (p := 0) (q := 0) rfl
    exact R.handle he (fun i' hi' r' hr' hm' => tidy t rfl rfl _ (List.getElem?_eq_some_iff.1 hr).1.le (fun m hm => here.mono hm.le) le_rfl i' hi' r' hr' hm') _
  | meet own agree ready safe sub => exact (no ⟨_, _, _, by rw [show xr = _ from he]; exact meetR_record (pre := [])⟩).elim
  | transfer site ready sub => exact (no ⟨_, _, _, by rw [show xr = _ from he]; exact meetR_record (pre := [_])⟩).elim
  | grant site sub => exact (no ⟨_, _, _, by rw [show xr = _ from he.1]; exact meetR_record (pre := [])⟩).elim
  | seed part sub =>
    obtain rfl := he
    exact ⟨fails_acc fun e h => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; exact ⟨_, rfl⟩, trivial⟩
  | edit task field sub =>
    obtain rfl := he.1
    exact ⟨rfl, trivial⟩
  | @load i h y u o phase j w q lt task sub =>
    have h0 : Walk.starts (work k t.1 j) (gl k (work k t.1 j) 128) xu .bulkMb xr := he.1
    have h1 := R.boxes hr here tidy (.inl rfl) h0 _ hT
    have h2 := he.2 _ (H.setup.start_le (H.setup.seq_lt t.1.isLt task)) h1
    exact ⟨by rw [h2]; exact transferred_ok, h1⟩
  | @send i h y u o q task sub =>
    have h0 : Walk.starts (work k t.1 (3 : Fin 4).val) (gl k (work k t.1 (3 : Fin 4).val) 128) xu .bulkGroup xr := he.1
    have h1 := R.boxes hr here tidy (.inr rfl) h0 _ hT
    have h2 := he.2 _ (H.setup.start_le (H.setup.seq_lt t.1.isLt task)) h1
    exact ⟨by rw [h2]; exact transferred_ok, h1⟩

/-- Its mates have all come to the meeting along good paths. -/
def Mates (P : FairPaths k d) (H : History k d) (t : Thread k) (n : Nat) : Prop :=
  ∀ u : Thread k, u.1 = t.1 → wp u = wp t → ∀ {j s}, (H.runs u)[j]? = some s → (∃ l o ins, MeetR s l o ins) → H.Past u j → (H.st u j).meets = (H.st t n).meets → ∀ i < j, Good P H u i

/-- **What a mate offers** at a lane's meeting. -/
theorem hears (R : H.Reads) (hr : (H.runs t)[n]? = some r) (past : H.Past t n) (mates : Mates P H t n) {pc arg : Nat} {l ins} (hx : MeetR r l ⟨pc, arg⟩ ins)
    (hc : u.1 = t.1) (hw : wp u = wp t) (hs : (H.runs u)[j]? = some s) {l' o ins'} (hy : MeetR s l' o ins') (hq : (H.st u j).meets = (H.st t n).meets) (past' : H.Past u j) :
    Heard pc arg (env k d u).lane o := by
  have hn := (List.getElem?_eq_some_iff.1 hr).1
  have hj := (List.getElem?_eq_some_iff.1 hs).1
  obtain ⟨-, x1, x2, x3⟩ := H.offer hr hx
  obtain ⟨hl', y1, y2, y3⟩ := H.offer hs hy
  have w := well_arrive past hn.le (mates t rfl rfl hr ⟨_, _, _, hx⟩ past rfl)
  have w' := well_arrive past' hj.le (mates u hc hw hs ⟨_, _, _, hy⟩ past' hq)
  obtain ⟨⟨g, hp⟩, -⟩ := agree H.setup (H.st_tape t) (H.st_tape u) hc hw hn hj (by rw [x2]; rfl) (by rw [y2]; rfl) hq.symm
    (fun {i r} hi hr hm => H.fine_of hr hm (w i hi r hr hm)) (fun {i r} hi hr hm => H.fine_of hr hm (w' i hi r hr hm))
    (H.told2 hc hw hn.le hj.le past past' w w' fun {i i'} hi hi' g hp hin => R.info hc hw (by omega) (by omega) (past.mono (by omega)) (past'.mono (by omega)) g hp hin (fun j hj => w j (by omega)) fun j hj => w' j (by omega))
  simp only at x1
  have hpc : o.site = pc := by rw [y1, x1, hp]
  refine ⟨hpc, fun ha => ?_, ?_⟩
  · rw [x1] at ha
    obtain ⟨h1, h2⟩ := agreed_form ha
    have h3 := h2 H.setup t u (H.st t n) (H.st u j) hw (fun x hx => by
      by_cases hct : countLines.contains (H.st t n).pc = true
      · exact R.counts hc hw hn hj past past' g hp hct x hx
      · have := List.all_eq_true.1 args_shared _ (List.mem_range.2 ((H.st_tape t).lt H.setup hr))
        rw [Bool.or_eq_true, List.all_eq_true] at this
        exact g.same x (this.resolve_left hct x hx))
    rw [x3 h1, hp, y3 (hp ▸ h1)] at h3
    exact (Option.some.inj h3).symm
  · obtain ⟨tags, q, p, hf, hn⟩ := arrive (P := P) past' hs (mates u hc hw hs ⟨_, _, _, hy⟩ past' hq)
    rcases hn with rfl | ⟨a, next, x, rfl, hx', hm⟩
    · obtain ⟨_, _, h⟩ := hy; simp at h
    have one : ∀ {pc' arg' ins''}, MeetR s (.meet u.1 (wp u) full (H.st u j).meets) ⟨pc', arg'⟩ ins'' → o = ⟨pc', arg'⟩ := fun {pc' arg' ins''} h => by
      subst hl'
      obtain ⟨p1, q1, h1⟩ := H.sent hs hy
      obtain ⟨p2, q2, h2⟩ := H.sent hs h
      have e1 := (H.issued.2.1 _ _ _ _ _ _ _ h1 _ _).mpr ⟨u, _, _, _, _, h1, rfl⟩
      have e2 := (H.issued.2.1 _ _ _ _ _ _ _ h1 _ _).mpr ⟨u, _, _, _, _, h2, rfl⟩
      exact Option.some.inj (e1.symm.trans e2)
    have silent : ∀ {pc'}, Site.agreed pc' = true → ∀ q y, Promise pc' q y := by
      intro pc' h q y hq
      have : Site.matrices pc' = 0 := by
        unfold Site.agreed at h; unfold Site.matrices
        generalize (line pc').2 = i at h ⊢
        cases i <;> first | rfl | cases h
      rw [this] at hq; omega
    have h1 := hm ⟨_, _, _, hy⟩
    obtain ⟨xm, xa, xu, xp, xr⟩ := x
    obtain ⟨rfl, rfl, rfl, he⟩ := hx'
    simp only at he
    generalize H.turns u j = T at hf
    cases hf with
    | step alone calm sub => exact (h1 alone).elim
    | arg hv room sub => exact (h1 rfl).elim
    | given ha hy sub => exact (h1 rfl).elim
    | handle sub => exact (h1 rfl).elim
    | meet own agree ready safe sub =>
      have := one (by rw [show xr = _ from he]; exact meetR_record (pre := []))
      subst this
      obtain rfl := hpc
      exact own
    | transfer site ready sub =>
      have := one (by rw [show xr = _ from he]; exact meetR_record (pre := [_]))
      subst this
      obtain rfl := hpc
      exact silent site _ _
    | grant site sub =>
      have := one (by rw [show xr = _ from he.1]; exact meetR_record (pre := []))
      subst this
      obtain rfl := hpc
      exact silent site _ _
    | seed part sub => exact (h1 rfl).elim
    | edit task field sub => exact (h1 rfl).elim
    | load lt task sub => exact (h1 rfl).elim
    | send task sub => exact (h1 rfl).elim

/-- **A meeting has a good node** where the warp has gone right up to it. -/
theorem meeting (R : H.Reads) (hr : (H.runs t)[n]? = some r) (here : H.Here t n) (mates : Mates P H t n) (hm : ∃ l o ins, MeetR r l o ins) : Good P H t n := by
  intro r' tags a next x hr' p hx
  obtain rfl : r' = r := Option.some.inj (hr'.symm.trans hr)
  obtain ⟨-, z, -, hf, -⟩ := fair_path (H := H) (t := t) (n := 0) (rest := (H.runs t).drop n) (by simp) p (P.fair t) (Nat.zero_le _)
  by_cases h0 : a.meets = 0
  · exact step_node hf hx h0 hm
  obtain ⟨xm, xa, xu, xp, xr⟩ := x
  obtain ⟨rfl, rfl, rfl, he⟩ := hx
  simp only at he hm hr h0 hr'
  have past : H.Past t n := fun j hj => here.mono hj.le
  have said : ∀ {pc arg ins l}, MeetR xr l ⟨pc, arg⟩ ins → ∀ {u : Thread k} {j s l' o ins'}, u.1 = t.1 → wp u = wp t → (H.runs u)[j]? = some s → MeetR s l' o ins' →
      (H.st u j).meets = (H.st t n).meets → H.Past u j → Heard pc arg (env k d u).lane o := fun hx _ _ _ _ _ _ hc hw hs hy hq past' => hears R hr past mates hx hc hw hs hy hq past'
  have offers : ∀ {pc arg ins l}, MeetR xr l ⟨pc, arg⟩ ins → (∀ (u : Thread k) m, H.Past u m) → H.OffersAt t (H.st t n).meets (Heard pc arg) := by
    intro pc arg ins l hx all u j p1 q1 o ins' ho
    obtain ⟨s, hs, hy⟩ := H.got ho
    have := (H.offer hs hy).1
    obtain ⟨h1, h2, -, h4⟩ := Loc.meet.inj this
    exact said hx (Fin.ext h1.symm) h2.symm hs hy h4.symm (all u j)
  have answers : ∀ {pc arg ins l}, MeetR xr l ⟨pc, arg⟩ ins → ∀ {p1 : Nat} {sem : Strength Rd} {v : Val}, (xr.own[p1]?).bind (fun l : List (Ev Loc) => l[0]?) = some (Ev.acc ⟨[Loc.meet t.1 (wp t) full (H.st t n).meets], .read sem (.wait (.reached 32)) v⟩) →
      ∀ q, ∃ o, ins q = some o ∧ Heard pc arg q o := by
    intro pc arg ins l hx p1 sem v hw q
    obtain ⟨e, he⟩ := here n le_rfl (p := p1) (q := 0) (by rw [own_at hr]; exact hw)
    have h1 := H.wp_lt t
    have h2 := H.setup.nthreads
    have hu : ∃ u : Thread k, u.1 = t.1 ∧ wp u = wp t ∧ (env k d u).lane = q := by
      have hb : 32 * wp t + q.val < k.nthreads := by omega
      refine ⟨(t.1, ⟨_, hb⟩), rfl, ?_, Fin.ext ?_⟩
      · change (32 * wp t + q.val) / 32 = wp t; omega
      · change (32 * wp t + q.val) % 32 = q.val; omega
    obtain ⟨u, hc, hw', rfl⟩ := hu
    obtain ⟨j, s, hs, ⟨o, ins', hy⟩, hq, past', -⟩ := H.mate he hc hw'
    obtain ⟨p2, q2, h3⟩ := H.sent hr hx
    obtain ⟨p3, q3, h4⟩ := H.sent hs hy
    rw [(H.offer hr hx).1] at h3
    exact ⟨o, (H.issued.2.1 _ _ _ _ _ _ _ h3 _ _).mpr ⟨u, _, _, _, _, h4, rfl⟩, said hx hc hw' hs hy hq past'⟩
  rcases H.whole with all | clean
  · have pa : ∀ (u : Thread k) m, H.Past u m := fun u m _ _ _ _ _ _ _ hz => all hz
    have reach : H.Reaches t n (H.st t n).meets := fun h => all h
    cases hf with
    | @meet _ pc arg ord ok tail present check next own agree ready safe sub =>
      have hx : H.OffersAt t (H.st t n).meets (Heard pc arg) := offers (pc := pc) (arg := arg) (ins := xu.ins) (l := .meet t.1 (wp t) full (H.st t n).meets) (by rw [show xr = _ from he]; exact meetR_record (pre := [])) pa
      obtain ⟨-, h1, h2, -⟩ := H.meeting_good hr he reach hx (fun _ _ h => h.1) (agree _) (ready _ _) (safe _ _)
      exact ⟨h1, h2⟩
    | @transfer _ pc arg op accesses check next site ready sub =>
      have hx : H.OffersAt t (H.st t n).meets (Heard pc arg) := offers (pc := pc) (arg := arg) (ins := xu.ins) (l := .meet t.1 (wp t) full (H.st t n).meets) (by rw [show xr = _ from he]; exact meetR_record (pre := [_])) pa
      obtain ⟨-, h1, h2, -⟩ := H.transfer_good hr he reach hx (fun _ _ h => h.1) (fun _ _ h => h.2.1 site) (fun _ => ready _ _)
      exact ⟨h1, h2⟩
    | @grant _ pc q site sub =>
      have hx : H.OffersAt t (H.st t n).meets (Heard pc (Nat.pair 512 (adr 560))) := offers (pc := pc) (arg := Nat.pair 512 (adr 560)) (ins := xu.ins) (l := .meet t.1 (wp t) full (H.st t n).meets) (by rw [show xr = _ from he.1]; exact meetR_record (pre := [])) pa
      obtain ⟨-, h1, -⟩ := H.grant_good hr he reach hx (fun _ _ h => h.1) (fun _ _ h => h.2.1 site)
      exact ⟨h1, trivial⟩
    | step alone calm sub => exact (h0 alone).elim
    | _ => exact (h0 rfl).elim
  · have hok := H.clean_of clean hr here
    cases hf with
    | @meet _ pc arg ord ok tail present check next own agree ready safe sub =>
      have he' : xr = Tree.meetRecord t (H.st t n).meets pc arg ord (ok xu.ins) (tail xu xp) (present xu xp) xu := he
      have hx : MeetR xr (.meet t.1 (wp t) full (H.st t n).meets) ⟨pc, arg⟩ xu.ins := by rw [he']; exact meetR_record (pre := [])
      obtain ⟨h1, h2, h3, h4⟩ := Tree.meetRecord_ok (he' ▸ hok)
      exact ⟨hok, (ready _ _ (answers hx (p1 := 1) (by rw [he', h2, h3]; exact Tree.meetRecord_wait h1))).2⟩
    | transfer site ready sub => exact ⟨hok, ready _ _⟩
    | grant site sub => exact ⟨hok, trivial⟩
    | step alone calm sub => exact (h0 alone).elim
    | _ => exact (h0 rfl).elim

/-- **Every node is good**, by the count of meetings. -/
theorem good (R : H.Reads) : ∀ m (t : Thread k) n, n < (H.runs t).length → H.Here t n → (H.st t n).meets = m → Good P H t n := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have less : ∀ (u : Thread k) i j, i < j → j ≤ (H.runs u).length → (∃ l o ins, MeetR ((H.runs u).getD i ⟨[], []⟩) l o ins) → (H.st u i).meets < (H.st u j).meets := by
      intro u i j h1 h2 h3
      have hr := List.getElem?_eq_getElem (l := H.runs u) (i := i) (by omega)
      have h4 := (H.st_tape u).counts H.setup hr (by rwa [List.getD_eq_getElem?_getD, hr] at h3)
      have h5 := (H.st_tape u).mono H.setup (i := i + 1) (j := j) h1 h2
      omega
    have tidy : ∀ (t : Thread k) n, (H.st t n).meets ≤ m → H.Tidy t n := by
      intro t n hm u _ _ j hj past hle i hi r hr hk
      have h1 := less u i j hi hj (by rwa [List.getD_eq_getElem?_getD, hr])
      have g : ∀ i' ≤ i, Good P H u i' := fun i' hi' => by
        have h2 := (H.st_tape u).mono H.setup hi' (by omega)
        exact ih _ (by omega) u i' (by omega) (past.mono (m := i' + 1) (by omega)).here rfl
      obtain ⟨tags, q, p, -, hx⟩ := arrive (P := P) (past.mono hi.le) hr fun j hj => g j (by omega)
      rcases hx with rfl | ⟨a, next, x, rfl, hx, -⟩
      · rfl
      · have := (g i le_rfl _ _ _ _ _ hr p hx).1
        rwa [hx.2.2.1] at this
    have flats : ∀ (t : Thread k) n, n < (H.runs t).length → H.Here t n → (H.st t n).meets = m → (¬∃ l o ins, MeetR ((H.runs t).getD n ⟨[], []⟩) l o ins) → Good P H t n := by
      intro t n hn here hm no
      have hr := List.getElem?_eq_getElem (l := H.runs t) (i := n) hn
      exact flat R hr here (tidy t n hm.le) (by rwa [List.getD_eq_getElem?_getD, hr] at no)
    intro t n hn here hm
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := n) hn
    by_cases no : ∃ l o ins, MeetR ((H.runs t).getD n ⟨[], []⟩) l o ins
    · refine meeting R hr here (fun u hc hw j s hs hy past hq i hi => ?_) (by rwa [List.getD_eq_getElem?_getD, hr] at no)
      have hj := (List.getElem?_eq_some_iff.1 hs).1
      have h1 := (H.st_tape u).mono H.setup hi.le hj.le
      have here' : H.Here u i := (past.mono (m := i + 1) hi).here
      rcases (show (H.st u i).meets ≤ m by omega).lt_or_eq with h | h
      · exact ih _ h u i (by omega) here' rfl
      · exact flats u i (by omega) here' h fun h2 => by have := less u i j hi hj.le h2; omega
    · exact flats t n hn here hm no

end History

/-- **Every assumption of a fair path holds**, given what the loads return. -/
theorem FairPaths.checked_of (P : FairPaths k d) {H : History k d} (R : H.Reads) : P.toPaths.Checked H := by
  intro t pre post tags m a next x r eq here p count hx
  have hr : (H.runs t)[pre.length]? = some r := by rw [eq]; simp
  have hn := (List.getElem?_eq_some_iff.1 hr).1
  have htk : (H.runs t).take pre.length = pre := by rw [eq]; simp
  have hm : m = (H.st t pre.length).meets := by rw [H.count_st hn.le, htk, count]
  subst hm
  exact History.good R _ t _ hn here rfl _ _ _ _ _ hr (by rw [htk]; exact p) hx

end Lachesis.GatedDelta
