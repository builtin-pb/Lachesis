import Kernels.Llama4RoutingNext.Sites
import Kernels.Llama4RoutingNext.Bar
import Kernels.Llama4RoutingNext.Walk10
import Proofs.Kit.Warp.Participants
import Proofs.Kit.Warp.Answer
import Proofs.Kit.Warp.Idle
import Proofs.Kit.Warp.Sites

/-! # The lanes of a warp meet

One argument for an admitted execution, for the done part of a stall and for the runs before a failure: a lane's records whose earlier waits are done follow its tree, and the lanes of a warp come to the same lines.
-/

namespace Lachesis.Llama4RoutingNext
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
theorem Quiet.noMeet (h : Quiet k r) : (r.own[k']?).bind (·[j]?) ≠ some (.meet l o ins) := by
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
theorem param {s0 s1 : TState Reg} (hl : Live G D t i) (hi : (pre t)[i]? = some r) (hv : Valid (env k d t) s0 r s1) : Warp.ParamOk (Warp.paramVal d k) (env k d t) s0 r := by
  obtain ⟨_, _, he, ha, cover⟩ := a.visible hl
  exact Warp.param_step a.set.dec.paired a.set.admits a.set.names a.set.noParam a.later he ha (a.get hi) hv fun _ _ _ _ _ _ _ _ _ _ h => cover _ _ h ⟨_, _, _, rfl⟩

end Ctx

/-- A thread's live records against its tree. -/
structure Lane (k : KLaunch) (d : KDecoded) (pre : Thread k → List (StepOut Loc)) (G : Exec (ids (Thread k) Nat Nat Loc) E) (D : E → Prop) (t : Thread k) (ac : Nat)
    (A : Nat → List Nat) (ts : List Tag) (F' : List Entry) (n : Nat) (s : TState Reg) : Prop where
  le : n ≤ (pre t).length
  live : ∀ i < n, Live G D t i
  most : n < (pre t).length → ¬Live G D t n
  path : Path k (env k d t) ((thread k ac t.1.val t.2.val).run A 0 0) ((pre t).take n) ts F'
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

/-- The number in register 15 on line 15 is `cw`. -/
def At15 (cw : Nat) (s : TState Reg) (_ : Rec) : Prop := s.pc = 15 → ∀ v, s.regs 15 = some v → v = cw

theorem Setup.next (h : Setup k d) {s z : TState Reg} {r : Rec} (hv : Valid (env k d t) s r z) (hr : r.fails = false) : z.pc ∈ Warp.succs s.pc (line s.pc).1 (line s.pc).2 ∨ z.pc = 2746 := by
  obtain ⟨g, i, hc, hF⟩ := Warp.stepFacts hv
  have hp : s.pc < 2746 := by rw [← h.length t]; exact (List.getElem?_eq_some_iff.1 hc).1
  have e := (h.code t (i := s.pc) (Nat.ble_eq_true_of_le hp)).symm.trans hc
  have e := Option.some.inj e
  rw [e, ← h.length t]
  exact Warp.nextPc_mem (hF.pc hr)

theorem lines_after : (List.range 2746).all (fun i => Nat.blt i 15 || (Warp.succs i (line i).1 (line i).2).all (Nat.ble 16 ·)) = true := by decide +kernel
theorem lines_before : (List.range 14).all (fun i => (Warp.succs i (line i).1 (line i).2).all (fun j => Nat.ble j 14 || Nat.ble 16 j)) = true := by decide +kernel

theorem Setup.after (h : Setup k d) {s z : TState Reg} {r : Rec} (hv : Valid (env k d t) s r z) (hr : r.fails = false) (hs : 15 ≤ s.pc) : 16 ≤ z.pc := by
  obtain ⟨g, i, hc, -⟩ := Warp.stepFacts hv
  have hp : s.pc < 2746 := by rw [← h.length t]; exact (List.getElem?_eq_some_iff.1 hc).1
  have := List.all_eq_true.1 lines_after s.pc (List.mem_range.2 hp)
  rw [Bool.or_eq_true] at this
  rcases h.next hv hr with hn | hn
  · rcases this with this | this
    · have := Nat.le_of_ble_eq_true this; omega
    · exact Nat.le_of_ble_eq_true (List.all_eq_true.1 this _ hn)
  · omega
theorem Setup.before (h : Setup k d) {s z : TState Reg} {r : Rec} (hv : Valid (env k d t) s r z) (hr : r.fails = false) (hs : s.pc < 14) : z.pc ≤ 14 ∨ 16 ≤ z.pc := by
  have := List.all_eq_true.1 lines_before s.pc (List.mem_range.2 hs)
  rcases h.next hv hr with hn | hn
  · have := List.all_eq_true.1 this _ hn
    rw [Bool.or_eq_true] at this
    exact this.imp Nat.le_of_ble_eq_true Nat.le_of_ble_eq_true
  · omega

/-- Past line 15 no thread comes back to it. -/
theorem past15 (h : Setup k d) (cw : Nat) : ∀ {rs : List Rec} {s z : TState Reg}, Run (env k d t) s rs z → (∀ r ∈ rs.dropLast, r.fails = false) → 16 ≤ s.pc → Warp.RunP (env k d t) (At15 cw) s rs z
  | [], _, _, hr, _, _ => hr
  | r :: rs, s, z, ⟨y, hv, hr⟩, hq, hs => by
    refine ⟨y, hv, fun h => by omega, ?_⟩
    cases rs with
    | nil => exact hr
    | cons r' rs => exact past15 h cw hr (fun r'' hr'' => hq _ (.tail _ hr'')) (h.after hv (hq r (.head _)) (by omega))

/-- **A thread loads the count of active tokens once**, or has not come to use it. -/
theorem count15 (h : Setup k d) : ∀ {rs : List Rec} {s z : TState Reg}, Run (env k d t) s rs z → (∀ r ∈ rs.dropLast, r.fails = false) → s.pc ≤ 14 →
    (∀ cw, Warp.RunP (env k d t) (At15 cw) s rs z) ∨ ∃ cw, Warp.RunP (env k d t) (At15 cw) s rs z ∧ ∃ (j : Nat) (fp : Fp) (v : Val), rs[j]? = some ⟨[[.acc ⟨fp, .nc v⟩]], []⟩ ∧ j + 1 < rs.length ∧ Loaded 4 v cw
  | [], _, _, hr, _, _ => .inl fun _ => hr
  | r :: rs, s, z, ⟨y, hv, hr⟩, hq, hs => by
    have here (cw) : At15 cw s r := fun h => by omega
    cases rs with
    | nil => exact .inl fun cw => ⟨y, hv, here cw, hr⟩
    | cons r' rs =>
      have hr0 := hq r (.head _)
      have hq' : ∀ r'' ∈ (r' :: rs).dropLast, r''.fails = false := fun r'' hr'' => hq _ (.tail _ hr'')
      rcases Nat.lt_or_eq_of_le hs with hs | hs
      · rcases h.before hv hr0 hs with hy | hy
        · rcases count15 h hr hq' hy with ih | ⟨cw, ih, j, fp, v, h1, h2, h3⟩
          · exact .inl fun cw => ⟨y, hv, here cw, ih cw⟩
          · exact .inr ⟨cw, ⟨y, hv, here cw, ih⟩, j + 1, fp, v, h1, by simp at h2 ⊢; omega, h3⟩
        · exact .inl fun cw => ⟨y, hv, here cw, past15 h cw hr hq' hy⟩
      · right
        have hf := h.code t (i := 14) rfl
        rw [← hs] at hf
        obtain ⟨ls, cs, hls, hcs, hload, rfl, rfl⟩ := valid_ldNc (hf.trans (by rw [hs]; rfl)) hv
        rw [List.length_singleton, Env.elems_one] at hls
        obtain ⟨fp, -, rfl⟩ := Option.map_eq_some_iff.1 hls
        rcases cs with _ | ⟨⟨u, v⟩, _ | _⟩ <;> simp at hcs
        have hp : (TState.adv ((([15].zip [(u, v)]).foldl (fun (t : TState Reg) (x : Nat × Val × Nat) => t.set x.1 x.2.2) s))).pc = 15 := by simp [TState.adv, TState.set, hs]
        obtain ⟨y', hv', hr'⟩ := hr
        refine ⟨v, ⟨_, hv, here v, y', hv', fun _ w hw => ?_, ?_⟩, 0, fp, u, rfl, by simp, hload _ (.head _)⟩
        · simp [TState.adv, TState.set] at hw; exact hw.symm
        · cases rs with
          | nil => exact hr'
          | cons r'' rs => exact past15 h v hr' (fun r'' hr'' => hq' _ (.tail _ hr'')) (h.after hv' (hq' r' (.head _)) (le_of_eq hp.symm))

theorem runP_and {env : Env Reg Loc} {P Q : TState Reg → StepOut Loc → Prop} : ∀ {rs : List (StepOut Loc)} {s z : TState Reg}, Warp.RunP env P s rs z →
    (∀ (i : Nat) r s0 s1, rs[i]? = some r → Valid env s0 r s1 → Q s0 r) → Warp.RunP env (fun s r => Q s r ∧ P s r) s rs z
  | [], _, _, h, _ => h
  | r :: rs, s, z, ⟨y, hv, hP, h⟩, hp => ⟨y, hv, ⟨hp 0 r s y rfl hv, hP⟩, runP_and h fun i r' s0 s1 hi => hp (i + 1) r' s0 s1 hi⟩

/-- **A thread follows the tree of the count that it loaded**; of any count, if it has not come to use it. -/
theorem Ctx.lane0 (a : Ctx k d pre runs G D) (t : Thread k) {z : TState Reg} (hz : Run (env k d t) (env k d t).start (pre t) z) :
    ∃ n s, (n = (pre t).length → s = z) ∧ ((∀ cw, ∃ A ts F', Lane k d pre G D t (countOf k cw) A ts F' n s) ∨ ∃ cw, (∃ A ts F', Lane k d pre G D t (countOf k cw) A ts F' n s) ∧
      ∃ (j : Nat) (fp : Fp) (v : Val), (pre t)[j]? = some ⟨[[.acc ⟨fp, .nc v⟩]], []⟩ ∧ j + 1 < n ∧ Loaded 4 v cw) := by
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
  have hq : ∀ r ∈ ((pre t).take n).dropLast, r.fails = false := fun r hr => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    have hlt : i + 1 < n := by have := (List.getElem?_eq_some_iff.1 hi).1; simp at this; omega
    rw [List.getElem?_dropLast, ite_eq_left (by simp; omega), List.getElem?_take_of_lt (by omega)] at hi
    exact a.pass t i r hi (hlt.trans_le hn.1) (hn.2 _ hlt)
  have go (cw : Nat) (hc : Warp.RunP (env k d t) (At15 cw) (env k d t).start ((pre t).take n) s) : ∃ A ts F', Lane k d pre G D t (countOf k cw) A ts F' n s := by
    have hp : Warp.RunP (env k d t) (Ok k d t cw) (env k d t).start ((pre t).take n) s := runP_and hc fun i r s0 s1 hi hv => by
      have hi' : i < n := (List.getElem?_eq_some_iff.1 hi).1.trans_le (by simp)
      rw [List.getElem?_take_of_lt hi'] at hi
      exact a.param (hn.2 i hi') hi hv
    obtain ⟨hl, A, ts, F', hpath, hstop⟩ := (follows a.set t cw).follow (ph := 0) thread_asc hp hq
    refine ⟨A, ts, F', ⟨hn.1, hn.2, hmost, hpath, hs, hstop, ?_⟩⟩
    rwa [List.length_take, Nat.min_eq_left hn.1] at hl
  refine ⟨n, s, hsz, (count15 a.set hs hq (Nat.zero_le _)).imp (fun h cw => go cw (h cw)) ?_⟩
  rintro ⟨cw, hc, j, fp, v, h1, h2, h3⟩
  rw [List.length_take, Nat.min_eq_left hn.1] at h2
  exact ⟨cw, go cw hc, j, fp, v, by rwa [List.getElem?_take_of_lt (by omega)] at h1, h2, h3⟩

theorem Ctx.lane1 (a : Ctx k d pre runs G D) (t : Thread k) {z : TState Reg} (hz : Run (env k d t) (env k d t).start (pre t) z) :
    ∃ ac A ts F' n s, ac ≤ tokens k ∧ Lane k d pre G D t ac A ts F' n s ∧ (n = (pre t).length → s = z) := by
  obtain ⟨n, s, hn, h | ⟨cw, ⟨A, ts, F', h⟩, -⟩⟩ := a.lane0 t hz
  · obtain ⟨A, ts, F', h⟩ := h 0; exact ⟨_, A, ts, F', n, s, countOf_le _ _, h, hn⟩
  · exact ⟨_, A, ts, F', n, s, countOf_le _ _, h, hn⟩

/-- The trace of a thread for the answers `A`. -/
abbrev trace (k : KLaunch) (ac : Nat) (t : Thread k) (A : Nat → List Nat) : List Entry := (thread k ac t.1.val t.2.val).run A 0 0

theorem trace_up {A} : Up (trace k ac t A) := thread_asc.up
theorem trace_counts {A} : Counts 0 0 (trace k ac t A) := (thread k ac t.1.val t.2.val).run_counts 0 0

namespace Lane
variable {ac : Nat} {A : Nat → List Nat} {ts : List Tag} {F' : List Entry} {n i j k' : Nat} {s : TState Reg} {r : Rec} {l : Loc} {o : Offer} {ins : Offers} {σ τ : Nat} {tg : Tag}
variable (L : Lane k d pre G D t ac A ts F' n s)
include L

theorem length : ts.length = n := by rw [L.path.length, List.length_take, Nat.min_eq_left L.le]

/-- What a live record is. -/
theorem tells (h : ts[i]? = some tg) : ∃ r, (pre t)[i]? = some r ∧ i < n ∧ Says k (env k d t) (trace k ac t A) (rnd (pre t) i) r (i + 1 = n) tg := by
  obtain ⟨r, hr, hs⟩ := L.path.at (congrFun (Warp.env_bar t) 0) trace_counts h
  have hi : i < n := by rw [← L.length]; exact (List.getElem?_eq_some_iff.1 h).1
  rw [List.getElem?_take_of_lt hi] at hr
  have hrd : rnd ((pre t).take n) i = rnd (pre t) i := by simp only [rnd, List.take_take, Nat.min_eq_left hi.le]
  rw [Nat.zero_add, hrd, List.length_take, Nat.min_eq_left L.le] at hs
  exact ⟨r, hr, hi, hs⟩

theorem tag (hi : i < n) : ∃ tg, ts[i]? = some tg := ⟨_, List.getElem?_eq_getElem (by rw [L.length]; exact hi)⟩

/-- A live record's meeting, in its trace. -/
theorem meet (hi : i < n) (hr : (pre t)[i]? = some r) (hm : (r.own[k']?).bind (·[j]?) = some (.meet l o ins)) :
    ∃ x ∈ trace k ac t A, ∃ a ans, x.item = .act a ans ∧ (∃ b, a.site = some (o.site, b)) ∧ l = .meet t.1 (t.2.val / 32) full x.mt ∧ k' = 0 ∧ j = 0 ∧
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
theorem trace_first {A} {x : Entry} (hx : x ∈ trace k ac t A) (hm : x.mt = 0) {a ans} (ha : x.item = .act a ans) (hs : a.site.isSome) :
    x.label = 0 ∧ a = .shfl 3 (t.2.val / 32) 0 ∧ ans = A 0 := by
  have h0 : (⟨0, 0, 0, .act (.shfl 3 (t.2.val / 32) 0) (A 0)⟩ : Entry) ∈ trace k ac t A := List.mem_cons_self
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
variable (a : Ctx k d pre runs G D) {N : Thread k → Nat} {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {F' : Thread k → List Entry} {n : Thread k → Nat} {s : Thread k → TState Reg}
  (L : ∀ t, Lane k d pre G D t (N t) (A t) (ts t) (F' t) (n t) (s t)) {i j k' m c w : Nat} {o : Offer} {ins : Offers} {r : Rec}
include a L

theorem reached {u : Thread k} (hl : Live G D u i) (hi : i < (pre u).length) : i < n u := by
  by_contra hn
  exact (L u).most (by omega) (hl.mono (by omega))

theorem at_runs (hr : (pre t)[i]? = some r) {x : Ev Loc} : ownAt runs t i k' j = some x ↔ (r.own[k']?).bind (·[j]?) = some x := by
  simp [ownAt, a.get hr]

/-- An offer at an instance, in its lane's trace. -/
theorem offered {u : Thread k} (hl : Live G D u i) (hi : i < (pre u).length) (ho : ownAt runs u i k' j = some (.meet (.meet c w full m) o ins)) :
    i < n u ∧ u.1.val = c ∧ u.2.val / 32 = w ∧ k' = 0 ∧ j = 0 ∧ ∃ x ∈ trace k (N u) u (A u), ∃ a ans, x.item = .act a ans ∧ x.mt = m ∧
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
  have hx0 : (⟨0, 0, 0, .act (.shfl 3 (t.2.val / 32) 0) (A t 0)⟩ : Entry) ∈ trace k (N t) t (A t) := List.mem_cons_self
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
theorem told_at {u : Thread k} {x : Entry} {tg : Tag} (hx : x ∈ trace k (N u) u (A u)) (hi : (ts u)[i]? = some tg) (hlb : tg.label? = some x.label) (hl : Live G D u i)
    (hc : Closed pre runs u.1 (u.2.val / 32) 0) : x.label = 0 ∨ A u 0 = [u.2.val / 32] := by
  rcases Nat.eq_zero_or_pos x.label with h | h
  · exact .inl h
  · have hx0 : (⟨0, 0, 0, .act (.shfl 3 (u.2.val / 32) 0) (A u 0)⟩ : Entry) ∈ trace k (N u) u (A u) := List.mem_cons_self
    obtain ⟨i0, hi0, h0'⟩ := (L u).path.past trace_up hi hlb hx0 rfl h
    exact .inr (told_warp a L h0' (hl.mono (by omega)) hc)

omit a L in
/-- An entry's line, from its warp's plan. -/
theorem line_of {A : Nat → List Nat} {u : Thread k} {x : Entry} (hx : x ∈ trace k (N u) u A) {z : Nat × Bool} (hs : x.item.site = some z) (h : x.label = 0 ∨ A 0 = [u.2.val / 32]) :
    (plan k (N u) u.1 (u.2.val / 32))[x.mt]? = some z := by
  rcases h with h | h
  · have hx0 : (⟨0, 0, 0, .act (.shfl 3 (u.2.val / 32) 0) (A 0)⟩ : Entry) ∈ trace k (N u) u A := List.mem_cons_self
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
    have hx0 : (⟨0, 0, 0, .act (.shfl 3 (t.2.val / 32) 0) (A t 0)⟩ : Entry) ∈ trace k (N t) t (A t) := List.mem_cons_self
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
    have : (plan k (N u) u.1 (u.2.val / 32))[x'.mt]? = some (o'.site, y') := by
      refine line_of hx' (by rw [he']; exact hy') ?_
      have hcu : Closed pre runs u.1 (u.2.val / 32) 0 := by rw [hc', hw']; exact hc0
      rcases htag with h | h
      · exact told_at a L hx' h rfl (live u i') hcu
      · exact told_at a L hx' h rfl (live u i') hcu
    rw [hc', hw', hmt] at this
    have this := plan_one line this
    simp only [Prod.mk.injEq] at this
    rcases hne with h | ⟨h, h'⟩
    · exact h this.1.symm
    · exact h' (harg (this.2 ▸ h))
  · rw [Warp.env_meet, a.set.peers] at hw
    obtain ⟨o', _, _, _, _, _, ho', -⟩ := a.supply (live t (i + 1)) hown ((at_runs a L hr).2 hw) src
    rw [hsrc] at ho'; cases ho'
end

end Lachesis.Llama4RoutingNext
