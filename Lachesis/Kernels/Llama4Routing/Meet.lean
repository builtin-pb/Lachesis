import Kernels.Llama4Routing.Sites
import Kernels.Llama4Routing.Bar
import Kernels.Llama4Routing.Walk10
import Proofs.Kit.Warp.Participants
import Proofs.Kit.Warp.Answer
import Proofs.Kit.Warp.Idle
import Proofs.Kit.Warp.Sites

/-! # The lanes of a warp meet

One argument for an admitted execution, for the done part of a stall and for the runs before a failure: a lane's records whose earlier waits are done follow its tree, and the lanes of a warp come to the same lines.
-/

namespace Lachesis.Llama4Routing
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {pre runs : Thread k → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop}

/-! ## The meetings of a record -/

section
variable {e : Env Reg Loc} {m : Nat} {a : Act} {ans : List Nat} {r : Rec} {k' j : Nat} {l : Loc} {o : Offer} {ins : Offers}

/-- What a done meeting's record says. -/
theorem Did.meet (h : Did e m a ans r) (hm : (r.own[k']?).bind (·[j]?) = some (.meet l o ins)) :
    k' = 0 ∧ j = 0 ∧ l = e.meet full m ∧ (∃ b, a.site = some (o.site, b) ∧ (b = true → o.arg = 0)) ∧
      (∀ s arg src, a = .shfl s arg src → o.arg = arg ∧ ∃ o', ins src = some o' ∧ ans = [o'.arg]) ∧
      ∃ v, (r.own[1]?).bind (·[0]?) = some (.acc ⟨[e.meet full m], .read .weak (.wait (.reached (e.peers full))) v⟩) := by
  cases h with
  | ld hl hc =>
    rcases k' with _ | k' <;> simp at hm
  | st => rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hm
  | atom hx => rcases k' with _ | k' <;> rcases j with _ | j <;> simp at hm
  | shfl ho =>
    rcases k' with _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨rfl, rfl, rfl, ⟨false, rfl, by simp⟩, by rintro _ _ _ ⟨⟩; exact ⟨rfl, _, ho, rfl⟩, _, rfl⟩
  | elect =>
    rcases k' with _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨rfl, rfl, rfl, ⟨false, rfl, by simp⟩, by simp, _, rfl⟩
  | bar =>
    rcases k' with _ | _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [barRec] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨rfl, rfl, rfl, ⟨true, rfl, by simp⟩, by simp, _, rfl⟩

/-- A meeting that was done has a record of a meeting. -/
theorem Did.is_meet (h : Did e m a ans r) (hm : a.site.isSome) : ∃ o ins, (r.own[0]?).bind (·[0]?) = some (.meet (e.meet full m) o ins) := by
  cases h <;> simp [Act.site] at hm
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem Failed.meet (h : Failed e m a r) (hm : (r.own[k']?).bind (·[j]?) = some (.meet l o ins)) :
    k' = 0 ∧ j = 0 ∧ l = e.meet full m ∧ (∀ s arg src, a = .shfl s arg src → o.arg = arg) ∧ ∃ b, a.site = some (o.site, b) ∧ (b = true → o.arg = 0) ∧
      ((∃ q o', ins q = some o' ∧ (o'.site ≠ o.site ∨ (b = true ∧ o'.arg ≠ 0))) ∨
        ∃ src v, ins src = none ∧ (r.own[1]?).bind (·[0]?) = some (.acc ⟨[e.meet full m], .read .weak (.wait (.reached (e.peers full))) v⟩)) := by
  cases h with
  | off hs hq ho ha =>
    rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨rfl, rfl, rfl, ha.1, _, hs, ha.2, .inl ⟨_, _, hq, ho⟩⟩
  | lone h =>
    rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec, StepOut.fail] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨rfl, rfl, rfl, by rintro _ _ _ ⟨⟩; rfl, false, rfl, by simp, .inr ⟨_, _, h, rfl⟩⟩

theorem Failed.is_meet (h : Failed e m a r) : ∃ o ins, (r.own[0]?).bind (·[0]?) = some (.meet (e.meet full m) o ins) := by
  cases h <;> exact ⟨_, _, rfl⟩

/-- A failed bar's or shuffle's own offer. -/
theorem Quiet.noMeet (h : Quiet r) : (r.own[k']?).bind (·[j]?) ≠ some (.meet l o ins) := by
  intro hm
  obtain ⟨-, h | ⟨xs, h, hx⟩⟩ := h
  · simp [h] at hm
  · rw [h] at hm
    rcases k' with _ | k'
    · exact hx _ (List.mem_of_getElem? hm)
    · simp at hm

theorem Stores.noMeet {R} (h : Stores R r) : (r.own[k']?).bind (·[j]?) ≠ some (.meet l o ins) := by
  intro hm
  obtain ⟨-, xs, h, hx⟩ := h
  rw [h] at hm
  rcases k' with _ | k'
  · obtain ⟨_, _, h, -⟩ := hx _ (List.mem_of_getElem? hm); cases h
  · simp at hm
end

/-! ## Live records -/

/-- Every wait of this thread before record `i` is done. -/
def Live (G : Exec (ids (Thread k) Nat Nat Loc) E) (D : E → Prop) (t : Thread k) (i : Nat) : Prop :=
  ∀ e j k' x, G.ev e = .own t (t, j) k' x → j < i → G.blocks e → D e

namespace Live
variable {i j k' : Nat} {r : StepOut Loc} {e : E} {x : Ev Loc}

theorem mono (h : Live G D t i) {i' : Nat} (hi : i' ≤ i) : Live G D t i' := fun e j k' x he hj => h e j k' x he (by omega)

/-- A missing event of a live prefix, or of the record after it, is held up by a wait in that record. -/
theorem pending (he : (k.prog d).Executes runs G) (hh : G.HangAt D) (hl : Live G D t i) (hev : G.ev e = .own t (t, j) k' x) (hj : j ≤ i) (hd : ¬D e) :
    j = i ∧ ∃ b k'' y, G.WaitsAt D b ∧ G.ev b = .own t (t, i) k'' y ∧ (b = e ∨ k'' < k') := by
  obtain ⟨b, hb, hpo⟩ := hh.held e ⟨_, _, _, _, hev⟩ hd
  have hge {l k y} (hy : G.ev b = .own t (t, l) k y) : i ≤ l :=
    Nat.le_of_not_gt fun h => hb.1 (hl b l k y hy h hb.2.1)
  rcases hpo with rfl | hpo
  · obtain rfl := Nat.le_antisymm hj (hge hev)
    exact ⟨rfl, _, _, _, hb, hev, .inl rfl⟩
  obtain ⟨t', r', k', y, hy⟩ := hb.thread
  obtain ⟨l, _, _, rfl, -⟩ := he.upTo.own_at hy
  obtain ⟨rfl, hle⟩ := he.upTo.po_at hpo hy hev
  have := hge hy
  obtain rfl : j = i := by omega
  obtain rfl : l = j := by omega
  exact ⟨rfl, _, _, _, hb, hy, .inr (by omega)⟩

theorem isDone (he : (k.prog d).Executes runs G) (hh : G.HangAt D) (hl : Live G D t i) (hev : G.ev e = .own t (t, j) k' x)
    (hj : j < i ∨ j = i ∧ k' = 0 ∧ ¬G.blocks e) : D e := by
  by_contra hd
  obtain ⟨h, _, _, _, hb, _, hpos⟩ := pending he hh hl hev (by omega) hd
  obtain ⟨-, hk, hnb⟩ := hj.resolve_left (by omega)
  rcases hpos with rfl | hlt
  · exact hnb hb.2.1
  · omega
end Live

/-- The threads' runs `pre`, stopped anywhere, with what they may have issued past a failure (`runs`), in an execution admitted whole or as far as it is done. A run goes on past no failure that is done. -/
structure Ctx (k : KLaunch) (d : KDecoded) (pre runs : Thread k → List (StepOut Loc)) (G : Exec (ids (Thread k) Nat Nat Loc) E) (D : E → Prop) : Prop where
  set : Setup k d
  run : ∀ t, ∃ s, Run (env k d t) (env k d t).start (pre t) s
  issued : ∀ t, pre t <+: runs t
  later : ∀ t, Prog.Later (env k d t) (env k d t).start (runs t)
  met : (k.prog d).Met runs
  he : (k.prog d).Executes runs G
  done : (G.Admitted ∧ ∀ e, D e) ∨ G.HangAt D
  pass : ∀ t (i : Nat) r, (pre t)[i]? = some r → i + 1 < (pre t).length → Live G D t (i + 1) → r.fails = false

namespace Ctx
variable (a : Ctx k d pre runs G D) {i j k' m c w : Nat} {r : StepOut Loc} {o : Offer} {ins : Offers} {s : TState Reg}
include a

theorem get (hi : (pre t)[i]? = some r) : (runs t)[i]? = some r := by
  obtain ⟨tl, htl⟩ := a.issued t
  rw [← htl, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1, hi]

theorem visible (hl : Live G D t i) :
    ∃ (F : Type) (H : Exec (ids (Thread k) Nat Nat Loc) F), (k.prog d).ExecutesUpTo runs H ∧ H.Admitted ∧
      ∀ j x, ownAt runs t i 0 j = some x → (∃ fp sem v, x = .acc ⟨fp, .read sem .ret v⟩) → ∃ e, H.ev e = .own t (t, i) 0 x := by
  classical
  rcases a.done with ⟨ha, _⟩ | hh
  · exact ⟨_, G, a.he.upTo, ha, fun _ _ h _ => a.he.own_event h⟩
  obtain ⟨H, hp, ha, _⟩ := hh.2.2.2.2
  refine ⟨_, H, a.he.performs (a.he.before hh) hp, ha, ?_⟩
  rintro j x h ⟨_, _, _, rfl⟩
  obtain ⟨e, he⟩ := a.he.own_event h
  exact ⟨⟨e, Live.isDone a.he hh hl he (.inr ⟨rfl, rfl, by simp [Exec.blocks, Exec.acc?, he, Op.blocks]⟩)⟩, hp.own he⟩

/-- A live load of a parameter returns the launch's. -/
theorem param {s0 s1 : TState Reg} (hl : Live G D t i) (hi : (pre t)[i]? = some r) (hv : Valid (env k d t) s0 r s1) : Ok k d t s0 r := by
  obtain ⟨_, _, he, ha, cover⟩ := a.visible hl
  exact Warp.param_step a.set.dec.paired a.set.admits a.set.names a.set.noParam a.later he ha (a.get hi) hv fun _ _ _ _ _ _ _ _ _ _ h => cover _ _ h ⟨_, _, _, rfl⟩

end Ctx

/-- A thread's live records against its tree. -/
structure Lane (k : KLaunch) (d : KDecoded) (pre : Thread k → List (StepOut Loc)) (G : Exec (ids (Thread k) Nat Nat Loc) E) (D : E → Prop) (t : Thread k)
    (A : Nat → List Nat) (ts : List Tag) (F' : List Entry) (n : Nat) (s : TState Reg) : Prop where
  le : n ≤ (pre t).length
  live : ∀ i < n, Live G D t i
  most : n < (pre t).length → ¬Live G D t n
  path : Path (env k d t) ((thread k t.1.val t.2.val).run A 0 0) ((pre t).take n) ts F'
  run : Run (env k d t) (env k d t).start ((pre t).take n) s
  stop : ((∀ σ, .failed σ ∉ ts) ∧ ((∃ r y, Valid (env k d t) s r y) ∨ (Exited (env k d t) s ∧ F' = []))) ∨ ∃ σ ts', ts = ts' ++ [.failed σ]
  bound : n ≤ steps k

theorem runP_of {env : Env Reg Loc} {P : TState Reg → StepOut Loc → Prop} : ∀ {rs : List (StepOut Loc)} {s z : TState Reg}, Run env s rs z →
    (∀ (i : Nat) r s0 s1, rs[i]? = some r → Valid env s0 r s1 → P s0 r) → Warp.RunP env P s rs z
  | [], _, _, h, _ => h
  | r :: rs, s, z, ⟨y, hv, h⟩, hp => ⟨y, hv, hp 0 r s y rfl hv, runP_of h fun i r' s0 s1 hi => hp (i + 1) r' s0 s1 hi⟩

theorem run_take {env : Env Reg Loc} : ∀ {rs : List (StepOut Loc)} {s z : TState Reg} (n : Nat), Run env s rs z → ∃ y, Run env s (rs.take n) y
  | _, s, _, 0, _ => ⟨s, by simp [Run, RunBy]⟩
  | [], s, _, n + 1, _ => ⟨s, by simp [Run, RunBy]⟩
  | r :: rs, s, z, n + 1, ⟨y, hv, h⟩ => by
    obtain ⟨x, hx⟩ := run_take n h
    exact ⟨x, y, hv, hx⟩

theorem Ctx.lane (a : Ctx k d pre runs G D) (t : Thread k) {z : TState Reg} (hz : Run (env k d t) (env k d t).start (pre t) z) :
    ∃ A ts F' n s, Lane k d pre G D t A ts F' n s ∧ (n = (pre t).length → s = z) := by
  classical
  let P (n : Nat) := n ≤ (pre t).length ∧ ∀ i < n, Live G D t i
  let n := Nat.findGreatest P (pre t).length
  have hn : P n := Nat.findGreatest_spec (P := P) (Nat.zero_le _) ⟨Nat.zero_le _, by simp⟩
  have hmost : n < (pre t).length → ¬Live G D t n := by
    intro hlt hl
    have := Nat.le_findGreatest (P := P) (show n + 1 ≤ (pre t).length from hlt) ⟨hlt, fun i hi => hl.mono (by omega)⟩
    omega
  obtain ⟨s, hs, hsz⟩ : ∃ s, Run (env k d t) (env k d t).start ((pre t).take n) s ∧ (n = (pre t).length → s = z) := by
    by_cases hl : n = (pre t).length
    · exact ⟨z, by rw [hl, List.take_length]; exact hz, fun _ => rfl⟩
    · obtain ⟨s, hs⟩ := run_take n hz
      exact ⟨s, hs, fun h => (hl h).elim⟩
  have hp := runP_of (P := Ok k d t) hs fun i r s0 s1 hi hv => by
    have hi' : i < n := (List.getElem?_eq_some_iff.1 hi).1.trans_le (by simp)
    rw [List.getElem?_take_of_lt hi'] at hi
    exact a.param (hn.2 i hi') hi hv
  obtain ⟨hl, A, ts, F', hpath, hstop⟩ := follow (ph := 0) (follows a.set t) thread_asc hp fun r hr => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    have hlt : i + 1 < n := by have := (List.getElem?_eq_some_iff.1 hi).1; simp at this; omega
    rw [List.getElem?_dropLast, ite_eq_left (by simp; omega), List.getElem?_take_of_lt (by omega)] at hi
    exact a.pass t i r hi (hlt.trans_le hn.1) (hn.2 _ hlt)
  refine ⟨A, ts, F', n, s, ⟨hn.1, hn.2, hmost, hpath, hs, hstop, ?_⟩, hsz⟩
  rwa [List.length_take, Nat.min_eq_left hn.1] at hl

/-- The trace of a thread for the answers `A`. -/
abbrev trace (k : KLaunch) (t : Thread k) (A : Nat → List Nat) : List Entry := (thread k t.1.val t.2.val).run A 0 0

theorem trace_up {A} : Up (trace k t A) := thread_asc.up
theorem trace_counts {A} : Counts 0 0 (trace k t A) := (thread k t.1.val t.2.val).run_counts 0 0

namespace Lane
variable {A : Nat → List Nat} {ts : List Tag} {F' : List Entry} {n i j k' : Nat} {s : TState Reg} {r : Rec} {l : Loc} {o : Offer} {ins : Offers} {σ τ : Nat} {tg : Tag}
variable (L : Lane k d pre G D t A ts F' n s)
include L

theorem length : ts.length = n := by rw [L.path.length, List.length_take, Nat.min_eq_left L.le]

/-- What a live record is. -/
theorem tells (h : ts[i]? = some tg) : ∃ r, (pre t)[i]? = some r ∧ i < n ∧ Says (env k d t) (trace k t A) (rnd (pre t) i) r (i + 1 = n) tg := by
  obtain ⟨r, hr, hs⟩ := L.path.at (congrFun (Warp.env_bar t) 0) trace_counts h
  have hi : i < n := by rw [← L.length]; exact (List.getElem?_eq_some_iff.1 h).1
  rw [List.getElem?_take_of_lt hi] at hr
  have hrd : rnd ((pre t).take n) i = rnd (pre t) i := by simp only [rnd, List.take_take, Nat.min_eq_left hi.le]
  rw [Nat.zero_add, hrd, List.length_take, Nat.min_eq_left L.le] at hs
  exact ⟨r, hr, hi, hs⟩

theorem tag (hi : i < n) : ∃ tg, ts[i]? = some tg := ⟨_, List.getElem?_eq_getElem (by rw [L.length]; exact hi)⟩

/-- A live record's meeting, in its trace. -/
theorem meet (hi : i < n) (hr : (pre t)[i]? = some r) (hm : (r.own[k']?).bind (·[j]?) = some (.meet l o ins)) :
    ∃ x ∈ trace k t A, ∃ a ans, x.item = .act a ans ∧ (∃ b, a.site = some (o.site, b)) ∧ l = .meet t.1 (t.2.val / 32) full x.mt ∧ k' = 0 ∧ j = 0 ∧
      ((ts[i]? = some (.did x.label) ∧ Did (env k d t) x.mt a ans r) ∨ (ts[i]? = some (.failed x.label) ∧ Failed (env k d t) x.mt a r ∧ i + 1 = n)) := by
  obtain ⟨tg, htg⟩ := L.tag hi
  obtain ⟨r', hr', -, hs⟩ := L.tells htg
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  cases tg with
  | quiet => exact (hs.noMeet hm).elim
  | free σ => obtain ⟨_, _, _, _, _, _, _, hs⟩ := hs; exact (hs.noMeet hm).elim
  | did σ =>
    obtain ⟨x, hx, a, ans, rfl, he, -, hd⟩ := hs
    obtain ⟨h1, h2, h3, ⟨b, h4, -⟩, -⟩ := hd.meet hm
    exact ⟨x, hx, a, ans, he, ⟨b, h4⟩, by rw [h3, Warp.env_meet], h1, h2, .inl ⟨htg, hd⟩⟩
  | failed σ =>
    obtain ⟨x, hx, a, ans, rfl, he, -, hd, hl⟩ := hs
    obtain ⟨h1, h2, h3, -, b, h4, -⟩ := hd.meet hm
    exact ⟨x, hx, a, ans, he, ⟨b, h4⟩, by rw [h3, Warp.env_meet], h1, h2, .inr ⟨htg, hd, hl⟩⟩
end Lane

/-- The first entry of a trace. -/
theorem trace_first {A} {x : Entry} (hx : x ∈ trace k t A) (hm : x.mt = 0) {a ans} (ha : x.item = .act a ans) (hs : a.site.isSome) :
    x.label = 0 ∧ a = .shfl PC.warp (t.2.val / 32) 0 ∧ ans = A 0 := by
  have h0 : (⟨0, 0, 0, .act (.shfl PC.warp (t.2.val / 32) 0) (A 0)⟩ : Entry) ∈ trace k t A := List.mem_cons_self
  rcases Nat.eq_zero_or_pos x.label with h | h
  · obtain rfl := trace_up.eq hx h0 h
    cases ha; exact ⟨rfl, rfl, rfl⟩
  · have := (trace_counts.lt trace_up h0 hx h).2
    simp [Item.meets, Act.meets] at this; omega

/-! ## Suppliers -/

namespace Ctx
variable (a : Ctx k d pre runs G D) {i i' j k' m c w : Nat} {r : StepOut Loc} {o : Offer} {ins : Offers} {s : TState Reg}
include a

/-- **Every lane's offer** at a meeting whose wait returned, from a live record. -/
theorem supply (hl : Live G D t (i + 1)) (ho : ownAt runs t i 0 0 = some (.meet (.meet c w full m) o ins)) {v : Val}
    (hw : ownAt runs t i 1 0 = some (.acc ⟨[.meet c w full m], .read .weak (.wait (.reached 32)) v⟩)) (q : Fin 32) :
    ∃ o' u i' k' j' ins', ins q = some o' ∧ (env k d u).lane = q ∧ Live G D u i' ∧ ownAt runs u i' k' j' = some (.meet (.meet c w full m) o' ins') := by
  classical
  have hpd := a.set.dec.paired
  have hq : (env k d t).lanes.testBit q := a.set.lanes t ▸ full_names q
  rw [← a.set.peers t] at hw
  obtain ⟨b, hb⟩ := a.he.own_event hw
  rcases a.done with ⟨ha, hD⟩ | hh
  · obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 (Warp.instance_full (.unpaired hpd) a.later a.met a.he.upTo (Warp.covered a.he) ha ho hb q hq (full_names q))
    obtain ⟨u, i', k', j', ins', hu, hq⟩ := (a.met _ _ _ _ _ _ _ ho _ _).1 ho'
    exact ⟨o', u, i', k', j', ins', ho', hq, fun e _ _ _ _ _ _ => hD e, hu⟩
  obtain ⟨H, hp, ha, -⟩ := hh.2.2.2.2
  have hDb : D b := hl b i 1 _ hb (Nat.lt_succ_self _) (by simp [Exec.blocks, Exec.acc?, hb, Op.blocks])
  have hb' : H.ev ⟨b, hDb⟩ = .own t (t, i) 1 (.acc ⟨[.meet c w full m], .read .weak (.wait (.reached ((env k d t).peers full))) v⟩) := hp.own hb
  obtain ⟨_, _, _, u, hlu, x, ⟨l, k'', _, _, hev, j', o', ins', h'⟩, _⟩ :=
    Warp.lane_joined (.unpaired hpd) a.later (a.he.performs (a.he.before hh) hp) (Warp.covered_restrict a.he (a.he.before hh) hp) ha hb' hq (full_names q)
  refine ⟨o', u, l, k'', j', ins', (a.met _ _ _ _ _ _ _ ho _ _).2 ⟨u, l, k'', j', ins', h', hlu⟩, hlu, ?_, h'⟩
  intro e j k' x' he' hj _
  exact a.he.before hh e x.1 x.2 ((Prog.po_own (by obtain ⟨_, _, _, _, hro, _⟩ := id a.he; exact hro) he' (hp.own_iff.1 hev) (.inl hj)))

end Ctx

/-- All that meet at these instances are in the runs before a failure. -/
def Closed (pre runs : Thread k → List (StepOut Loc)) (c w m : Nat) : Prop :=
  ∀ (u : Thread k) i k' j o ins, ownAt runs u i k' j = some (.meet (.meet c w full m) o ins) → i < (pre u).length

section
variable (a : Ctx k d pre runs G D) {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {F' : Thread k → List Entry} {n : Thread k → Nat} {s : Thread k → TState Reg}
  (L : ∀ t, Lane k d pre G D t (A t) (ts t) (F' t) (n t) (s t)) {i j k' m c w : Nat} {o : Offer} {ins : Offers} {r : Rec}
include a L

theorem reached {u : Thread k} (hl : Live G D u i) (hi : i < (pre u).length) : i < n u := by
  by_contra hn
  exact (L u).most (by omega) (hl.mono (by omega))

theorem at_runs (hr : (pre t)[i]? = some r) {x : Ev Loc} : ownAt runs t i k' j = some x ↔ (r.own[k']?).bind (·[j]?) = some x := by
  simp [ownAt, a.get hr]

/-- An offer at an instance, in its lane's trace. -/
theorem offered {u : Thread k} (hl : Live G D u i) (hi : i < (pre u).length) (ho : ownAt runs u i k' j = some (.meet (.meet c w full m) o ins)) :
    i < n u ∧ u.1.val = c ∧ u.2.val / 32 = w ∧ k' = 0 ∧ j = 0 ∧ ∃ x ∈ trace k u (A u), ∃ a ans, x.item = .act a ans ∧ x.mt = m ∧
      (∃ b, a.site = some (o.site, b) ∧ (b = true → o.arg = 0)) ∧ (∀ s arg src, a = .shfl s arg src → o.arg = arg) ∧
      ((ts u)[i]? = some (.did x.label) ∨ (ts u)[i]? = some (.failed x.label)) := by
  have hn := reached a L hl hi
  obtain ⟨r, hr⟩ : ∃ r, (pre u)[i]? = some r := ⟨_, List.getElem?_eq_getElem hi⟩
  have hm := (at_runs a L hr).1 ho
  obtain ⟨x, hx, b, ans, he, -, h2, h3, h4, h5⟩ := (L u).meet hn hr hm
  simp only [Loc.meet.injEq] at h2
  refine ⟨hn, h2.1.symm, h2.2.1.symm, h3, h4, x, hx, b, ans, he, h2.2.2.2.symm, ?_⟩
  rcases h5 with ⟨h5, hd⟩ | ⟨h5, hd, -⟩
  · obtain ⟨-, -, -, hb, hs, -⟩ := hd.meet hm
    exact ⟨hb, fun s arg src h => (hs s arg src h).1, .inl h5⟩
  · obtain ⟨-, -, -, hs, b, hb, hb', -⟩ := hd.meet hm
    exact ⟨⟨b, hb, hb'⟩, hs, .inr h5⟩

/-- **The first meeting tells a lane its warp's number.** -/
theorem told_warp (hi : (ts t)[i]? = some (.did 0)) (hl : Live G D t (i + 1)) (hc : Closed pre runs t.1 (t.2.val / 32) 0) : A t 0 = [t.2.val / 32] := by
  obtain ⟨r, hr, hn, x, hx, b, ans, h0, he, -, hd⟩ := (L t).tells hi
  have hx0 : (⟨0, 0, 0, .act (.shfl PC.warp (t.2.val / 32) 0) (A t 0)⟩ : Entry) ∈ trace k t (A t) := List.mem_cons_self
  obtain rfl := trace_up.eq hx hx0 h0
  cases he
  obtain ⟨o, ins, hm⟩ := hd.is_meet rfl
  obtain ⟨-, -, -, -, hs, v, hw⟩ := hd.meet hm
  obtain ⟨-, o', ho', hans⟩ := hs _ _ _ rfl
  rw [Warp.env_meet] at hm hw
  rw [a.set.peers] at hw
  obtain ⟨o'', u, i', k', j', ins', hq, -, hlu, hu⟩ := a.supply hl ((at_runs a L hr).2 hm) ((at_runs a L hr).2 hw) 0
  obtain rfl := Option.some.inj (ho'.symm.trans hq)
  obtain ⟨-, -, hw', -, -, y, hy, b, ans, hey, hmt, hsite, harg, -⟩ := offered a L hlu (hc _ _ _ _ _ _ hu) hu
  obtain ⟨-, rfl, -⟩ := trace_first hy hmt hey (by obtain ⟨_, h, -⟩ := hsite; simp [h])
  rw [hans, harg _ _ _ rfl, hw']

/-- What a lane has been told by the time it comes to an entry. -/
theorem told_at {u : Thread k} {x : Entry} {tg : Tag} (hx : x ∈ trace k u (A u)) (hi : (ts u)[i]? = some tg) (hlb : tg.label? = some x.label) (hl : Live G D u i)
    (hc : Closed pre runs u.1 (u.2.val / 32) 0) : x.label = 0 ∨ A u 0 = [u.2.val / 32] := by
  rcases Nat.eq_zero_or_pos x.label with h | h
  · exact .inl h
  · have hx0 : (⟨0, 0, 0, .act (.shfl PC.warp (u.2.val / 32) 0) (A u 0)⟩ : Entry) ∈ trace k u (A u) := List.mem_cons_self
    obtain ⟨i0, hi0, h0'⟩ := (L u).path.past trace_up hi hlb hx0 rfl h
    exact .inr (told_warp a L h0' (hl.mono (by omega)) hc)

omit a L in
/-- An entry's line, from its warp's plan. -/
theorem line_of {A : Nat → List Nat} {u : Thread k} {x : Entry} (hx : x ∈ trace k u A) {z : Nat × Bool} (hs : x.item.site = some z) (h : x.label = 0 ∨ A 0 = [u.2.val / 32]) :
    (plan k u.1 (u.2.val / 32))[x.mt]? = some z := by
  rcases h with h | h
  · have hx0 : (⟨0, 0, 0, .act (.shfl PC.warp (u.2.val / 32) 0) (A 0)⟩ : Entry) ∈ trace k u A := List.mem_cons_self
    obtain rfl := trace_up.eq hx hx0 h
    cases hs; rfl
  · obtain ⟨q, hq, hp⟩ := trace_counts.site hx hs
    rw [thread_meets, h] at hp
    rw [Nat.zero_add] at hq
    rw [hq]; exact hp

/-- **No meeting fails** in an execution admitted whole, where all that meet with the lane are in the runs before a failure. -/
theorem no_fail (hD : ∀ e, D e) (hG : G.Admitted) {σ : Nat} (hi : (ts t)[i]? = some (.failed σ))
    (hc : ∀ i0 k' j q o ins, i0 ≤ i → ownAt runs t i0 k' j = some (.meet (.meet t.1 (t.2.val / 32) full q) o ins) → Closed pre runs t.1 (t.2.val / 32) q) : False := by
  have live (u : Thread k) (i : Nat) : Live G D u i := fun e _ _ _ _ _ _ => hD e
  obtain ⟨r, hr, hn, x, hx, b, ans, rfl, he, -, hd, -⟩ := (L t).tells hi
  obtain ⟨o, ins, hm⟩ := hd.is_meet
  obtain ⟨-, -, -, -, y, hy, -, hbad⟩ := hd.meet hm
  rw [Warp.env_meet] at hm
  have hown := (at_runs a L hr).2 hm
  have hcm := hc _ _ _ _ _ _ le_rfl hown
  have hc0 : Closed pre runs t.1 (t.2.val / 32) 0 := by
    have hx0 : (⟨0, 0, 0, .act (.shfl PC.warp (t.2.val / 32) 0) (A t 0)⟩ : Entry) ∈ trace k t (A t) := List.mem_cons_self
    rcases Nat.eq_zero_or_pos x.label with h | h
    · obtain rfl := trace_up.eq hx hx0 h; exact hcm
    · obtain ⟨i0, hi0, h0'⟩ := (L t).path.past trace_up hi rfl hx0 rfl h
      obtain ⟨r0, hr0, -, x', hx', b', ans', hl', he', -, hd'⟩ := (L t).tells h0'
      obtain rfl := trace_up.eq hx' hx0 hl'
      cases he'
      obtain ⟨o0, ins0, hm0⟩ := hd'.is_meet rfl
      rw [Warp.env_meet] at hm0
      exact hc _ _ _ _ _ _ hi0.le ((at_runs a L hr0).2 hm0)
  have line := line_of hx (z := (o.site, y)) (by rw [he]; exact hy) (told_at a L hx hi rfl (live t i) hc0)
  rcases hbad with ⟨q, o', hq, hne⟩ | ⟨src, v, hsrc, hw⟩
  · obtain ⟨u, i', k', j', ins', hu, -⟩ := (a.met _ _ _ _ _ _ _ hown _ _).1 hq
    have hlt := hcm _ _ _ _ _ _ hu
    obtain ⟨-, hc', hw', -, -, x', hx', b', ans', he', hmt, ⟨y', hy', harg⟩, -, htag⟩ := offered a L (live u i') hlt hu
    have : (plan k u.1 (u.2.val / 32))[x'.mt]? = some (o'.site, y') := by
      refine line_of hx' (by rw [he']; exact hy') ?_
      have hcu : Closed pre runs u.1 (u.2.val / 32) 0 := by rw [hc', hw']; exact hc0
      rcases htag with h | h
      · exact told_at a L hx' h rfl (live u i') hcu
      · exact told_at a L hx' h rfl (live u i') hcu
    rw [hc', hw', hmt, line] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    rcases hne with h | ⟨h, h'⟩
    · exact h this.1.symm
    · exact h' (harg (this.2 ▸ h))
  · rw [Warp.env_meet, a.set.peers] at hw
    obtain ⟨o', _, _, _, _, _, ho', -⟩ := a.supply (live t (i + 1)) hown ((at_runs a L hr).2 hw) src
    rw [hsrc] at ho'; cases ho'
end

end Lachesis.Llama4Routing
