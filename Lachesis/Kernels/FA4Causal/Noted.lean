import Kernels.FA4Causal.RulesMeet

/-! # The trace again, with the words

`script` says which records a thread makes; here a second plan over the same entries keeps note of the words: what a load of Tensor Memory or of shared memory gave the thread, and what a store took from it. `Post` says of the notes still to come that all of them together are as they should be; a walk on this plan ends with the notes that satisfy it.
-/

namespace Lachesis.FA4Causal
open Front Flow

namespace V

/-- The entry's place, and its words. -/
structure Note where
  t : Nat
  j : Nat
  s : Nat
  ws : List Nat

/-- `w` is the word of what a read returned, if that is a number. -/
def Gave (v : Val) (w : Nat) : Prop := ∀ n, v = .num n → w = n % 2 ^ 32

/-- The entries that are noted. -/
def worded : Act → Bool | .tcld .. | .tcst .. | .vote .. | .ld .. | .st .. | .stv .. | .stl .. => true | _ => false

/-- **The words of a noted record**: those that its reads gave, or those that it writes (their lower 32 bits); of a vote, what the lane offers. -/
inductive Fits (k : KLaunch) (q : Call) (c w l m : Nat) : Act → Rec → List Nat → Prop
  | tcld {site a n told} {vs : List Val} {ws : List Nat} (hv : vs.length = n) (hn : ws.length = n) (h : ∀ (i : Nat) (v : Val), vs[i]? = some v → ∃ u, ws[i]? = some u ∧ Gave v u) :
      Fits k q c w l m (.tcld site a n) ⟨[.issue .tcLd] :: met c w m site (Act.tcAdr w a) false told, [((rowCells c w l a n).zip vs).map fun (x, v) => ⟨[x], .read .weak (.feed .tmem) v⟩]⟩ ws
  | tcst {site a n told} {ws : List Nat} (hn : ws.length = n) :
      Fits k q c w l m (.tcst site a n) ⟨[.issue .tcSt] :: met c w m site (Act.tcAdr w a) false told, [((rowCells c w l a n).zip (ws.map (· % 2 ^ 32))).map fun (x, v) => ⟨[x], .write .weak v⟩]⟩ ws
  | vote {site hot arg told} : Fits k q c w l m (.vote site hot) ⟨met c w m site arg false told, []⟩ [arg]
  | ld {o v u} (h : Gave v u) : Fits k q c w l m (.ld o) ⟨[[.acc ⟨by_ c (o l) 4, .read .weak .ret v⟩]], []⟩ [u]
  | st {o} {v : Nat} : Fits k q c w l m (.st o) ⟨[[.acc ⟨by_ c (o l) 4, .write .weak (v % 2 ^ 32)⟩]], []⟩ [v]
  | stv {o} {ws : List Nat} (hn : ws.length = 4) : Fits k q c w l m (.stv o) ⟨[((List.range 4).zip (ws.map (· % 2 ^ 32))).map fun (i, v) => .acc ⟨by_ c (o l + 4 * i) 4, .write .weak v⟩], []⟩ ws
  | stl {h b r} {v : Nat} {g : Fp} (hg : g.length = 4 ∧ ∀ (j : Nat) l, g[j]? = some l → k.allocLoc 1 (q.lse + 4 * ((b * q.heads + h) * q.queries + r) + j) = some l) :
      Fits k q c w l m (.stl h b r) ⟨[[.acc ⟨g, .write .weak (v % 2 ^ 32)⟩]], []⟩ [v]

abbrev Post := List Note → Prop


/-- What is asked of the notes behind a record. -/
def Then (k : KLaunch) (d : KDecoded) (q : Call) (t : Thread k) (x : Item) (r : Rec) (ws : List Nat) (p p' : Post) : Prop :=
  if worded x.act then Fits k q t.1 (wp t) (ln t) x.m x.act r ws ∧ p' = fun ns => p (⟨x.t, x.j, x.s, ws⟩ :: ns) else p' = p

def script (k : KLaunch) (d : KDecoded) (q : Call) (t : Thread k) : Plan Loc (List Entry × Post) (Option (Item × List Nat)) where
  does m Q r tg m' Q' := match tg with
    | none => Quiet r ∧ Heard k d r ∧ m' = m ∧ Q' = Q
    | some (x, ws) => (Q.1 = x.toEntry :: Q'.1 ∧ x.m = m ∧ Is k q t x r ∧ Ok k t x r ∧ m' = m + x.act.meets) ∧ Then k d q t x r ws Q.2 Q'.2
  ends Q s := Q.1 = [] ∧ Exited (env k d t) s ∧ Q.2 []
  stops m Q r tg := (FA4Causal.script k d q t).stops m Q.1 r (tg.map (·.1))
  idle := none
  idles m F := ⟨⟨rfl, .inl rfl⟩, fun _ h => (by cases h), rfl, rfl⟩

abbrev Sim (k : KLaunch) (d : KDecoded) (q : Call) (t : Thread k) (n : Nat) (s : State) (Q : List Entry × Post) : Prop := Flow.Sim (env k d t) (fun _ _ => True) (script k d q t) n s Q
abbrev Go (p : Post) (k : KLaunch) (d : KDecoded) (q : Call) (t : Thread k) (n pc m : Nat) (b : Regs) (F : List Entry) : Prop := Flow.Go (env k d t) (fun _ _ => True) (script k d q t) Rest n pc m b (F, p)

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k}

/-- The words of the noted records of a run, in its notes. -/
def Kept (k : KLaunch) (q : Call) (t : Thread k) (rs : List Rec) (ts : List (Option Item)) (ns : List Note) : Prop :=
  ∀ (i : Nat) (r : Rec) (x : Item), rs[i]? = some r → ts[i]? = some (some x) → worded x.act = true → ∃ ws, Fits k q t.1 (wp t) (ln t) x.m x.act r ws ∧ ⟨x.t, x.j, x.s, ws⟩ ∈ ns

/-- A path of this plan is one of `script`, and its notes are what `Post` asked. -/
theorem path {m m' : Nat} {Q G : List Entry × Post} {rs : List Rec} {ts : List (Option (Item × List Nat))} (p : (script k d q t).Path m Q rs ts m' G) :
    Path k d q t (items m Q.1) rs (ts.map (·.map (·.1))) (items m' G.1) ∧ ∃ ns, Kept k q t rs (ts.map (·.map (·.1))) ns ∧ ∀ ns', G.2 ns' → Q.2 (ns ++ ns') := by
  induction p with
  | nil => exact ⟨⟨⟨rfl, rfl⟩, by simp⟩, [], fun i r x hr => by simp at hr, fun _ h => h⟩
  | skip h => exact h.elim
  | @does m Q r tg m' Q' rs ts m'' G h p ih =>
    obtain ⟨ih, ns, hn, hp⟩ := ih
    cases tg with
    | none =>
      obtain ⟨h1, h2, rfl, rfl⟩ := h
      refine ⟨ih.quiet h1 h2, ns, fun i r' x hr ht => ?_, hp⟩
      cases i with
      | zero => cases ht
      | succ i => exact hn i r' x hr ht
    | some a =>
      obtain ⟨x, ws⟩ := a
      obtain ⟨⟨h0, rfl, h1, h2, rfl⟩, h3⟩ := h
      rw [h0]
      refine ⟨ih.did h1 h2, ?_⟩
      unfold Then at h3
      split at h3
      · obtain ⟨hf, h3⟩ := h3
        refine ⟨⟨x.t, x.j, x.s, ws⟩ :: ns, fun i r' x' hr ht hx => ?_, fun ns' h' => ?_⟩
        · cases i with
          | zero => cases hr; cases ht; exact ⟨ws, hf, .head _⟩
          | succ i => obtain ⟨ws', h1, h2⟩ := hn i r' x' hr ht hx; exact ⟨ws', h1, .tail _ h2⟩
        · have := hp ns' h'; rw [h3] at this; exact this
      · rename_i hf
        refine ⟨ns, fun i r' x' hr ht hx => ?_, fun ns' h' => h3 ▸ hp ns' h'⟩
        cases i with
        | zero => cases ht; exact absurd hx hf
        | succ i => exact hn i r' x' hr ht hx

/-- **A run as it should be leaves notes as they should be.** -/
theorem follow {n : Nat} {rs : List Rec} {s z : State} {F : List Entry} {p : Post} (h : Sim k d q t n s (F, p)) (hr : Run (env k d t) s rs z) :
    ∃ pre post ts F', rs = pre ++ post ∧ pre.length ≤ n ∧ Path k d q t (items s.meets F) pre ts F' ∧ Ends k d q t z post F' ∧
      (post = [] → Exited (env k d t) z → ∃ ns, Kept k q t pre ts ns ∧ p ns) := by
  obtain ⟨pre, post, ts, m, G, h1, h2, hp, h3⟩ := h.follow (runP_of (fun _ _ => trivial) hr)
  obtain ⟨hpath, ns, hk, hn⟩ := path hp
  refine ⟨pre, post, _, _, h1, h2, hpath, ?_, ?_⟩
  · rcases h3 with ⟨rfl, hv | ⟨h4, hx, -⟩⟩ | ⟨-, r, post, tg, rfl, h3⟩
    · exact .live hv
    · rw [h4]; exact .over hx
    · obtain _ | ⟨x, ws⟩ := tg
      · exact .untold h3.1 h3.2
      · obtain ⟨⟨F1, h4⟩, rfl, h5, h6, h7⟩ := h3; rw [h4]; exact .wrong h5 h6 h7
  · rintro rfl hx
    rcases h3 with ⟨-, ⟨r, y, hv⟩ | ⟨-, -, h4⟩⟩ | ⟨-, r, post, tg, h5, -⟩
    · exact (Flow.Exited.stuck hx r y hv).elim
    · exact ⟨ns, hk, by simpa using hn [] h4⟩
    · cases h5
end V
end Lachesis.FA4Causal
